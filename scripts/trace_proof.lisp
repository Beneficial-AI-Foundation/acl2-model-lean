;; Copyright (C) 2026 Beneficial AI Foundation
;; License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
;;
;; Writes the transformations of one ACL2 proof to trace.sexp, one expression per line:
;; the clauses before and after each of ACL2's clause processors, the rewriting of each
;; literal, the case splits, and every evaluation on constants, with or without a rune.
;; scripts/derive_proof.py rebuilds a derivation from this trace (D58).
;;
;; It only observes: each wrapper returns exactly what the wrapped function returned.
;; It wraps ACL2's own functions, so it is for ACL2 8.7 on SBCL, the version that wrote
;; the saved traces. Load it in raw Lisp just before the event, in the world where the
;; book has the event:
;;
;;   :q
;;   (load "scripts/trace_proof.lisp")
;;   (lp)
;;   (defthm ...)  ; the event, as it is in the book
;;
;; IMPORTS.md says how the saved trace of EVENS-OF-CDDR was made.

(in-package "ACL2")
(defvar *rec* (open "trace.sexp" :direction :output :if-exists :supersede))
(defun rec (x)
  (let ((*package* (find-package "KEYWORD")) (*print-pretty* nil) (*print-readably* nil)
        (*print-circle* nil) (*print-length* nil) (*print-level* nil))
    (prin1 x *rec*) (terpri *rec*) (force-output *rec*)))
(defun runes-of (ttree) (tagged-objects 'lemma ttree))
(defmacro watch (fn begin end)
  ; begin: form over ARGS; end: form over VALS (and ARGS).
  `(sb-int:encapsulate ',fn 'audit
     (lambda (f &rest args)
       (declare (ignorable args))
       (rec (list* :begin ',fn ,begin))
       (let ((vals (multiple-value-list (apply f args))))
         (declare (ignorable vals))
         (rec (list* :end ',fn ,end))
         (values-list vals)))))
; Clause processors: (cl hist pspv wrld state step-limit) -> (step-limit signal clauses ttree pspv)
(watch preprocess-clause (list (nth 0 args))
       (list (nth 1 vals) (nth 2 vals) :runes (runes-of (nth 3 vals))))
(watch simplify-clause (list (nth 0 args))
       (list (nth 1 vals) (nth 2 vals) :runes (runes-of (nth 3 vals))))
; Rewriting one literal: (atm not-flg ... current-clause ...) -> (step-limit atm' ttree ...)
(watch rewrite-atm (list (nth 0 args) :not (nth 1 args) :clause (nth 8 args))
       (list (nth 1 vals) :runes (runes-of (nth 2 vals))))
; Preprocessing of a term: (term alist ...) -> (step-limit term' ttree)
(watch expand-abbreviations (list (nth 0 args) :alist (nth 1 args))
       (list (nth 1 vals) :runes (runes-of (nth 2 vals))))
; Case splitting: (term assumptions ...) -> clauses
(watch clausify (list (nth 0 args) :assumptions (nth 1 args)) (list (nth 0 vals)))
; Evaluation with a rune: (fn args ...) -> (erp value)
(sb-int:encapsulate 'ev-fncall+ 'audit
  (lambda (f &rest args)
    (let ((vals (multiple-value-list (apply f args))))
      (rec (list :eval (nth 0 args) (nth 1 args) :erp (nth 0 vals) :value (nth 1 vals)))
      (values-list vals))))
; Evaluation inside term construction, with no rune.
(sb-int:encapsulate 'cons-term1 'audit
  (lambda (f &rest args)
    (let ((val (apply f args)))
      (when (quotep val)
        (rec (list :silent-eval (nth 0 args) (nth 1 args) :value val)))
      val)))
