/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import ACL2Model.Packages

--------------------------------------------------------------------------------

/-!
# Facts about the Built-in Packages

We prove the conditions V1–V3 of D27 for the 5 built-in packages,
once and for every environment,
and we reduce the validity of an environment
to a decidable check of its declared packages.

The hardest fact is that the 973 names imported into `ACL2` are distinct.
Comparing every pair of names in the kernel is far too slow,
so we sort a copy of the names, check that adjacent names are increasing,
and use the fact that sorting gives a permutation (D27).
The sort is a merge sort written by structural recursion,
because the kernel does not unfold `List.mergeSort`,
which is defined by well-founded recursion.
The sorted copy exists only in the proof:
`PKG-IMPORTS` keeps Kestrel's order.
-/

--------------------------------------------------------------------------------

namespace ACL2.Model

open ACL2.Logic (Symbol commonLispSymbolsFromMainLispPackage)

--------------------------------------------------------------------------------

/-!
## A Strict Order on Byte Lists
-/

namespace Bytes

/-- Strict lexicographic order on lists of bytes, comparing codes. -/
def lt : List UInt8 → List UInt8 → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a.toNat < b.toNat || (a.toNat == b.toNat && lt as bs)

theorem lt_irrefl : ∀ l : List UInt8, lt l l = false
  | [] => rfl
  | a :: as => by simp [lt, lt_irrefl as]

theorem lt_trans :
    ∀ l1 l2 l3 : List UInt8, lt l1 l2 = true → lt l2 l3 = true → lt l1 l3 = true
  | [], [], _, h, _ => by simp [lt] at h
  | [], _ :: _, [], _, h => by simp [lt] at h
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h, _ => by simp [lt] at h
  | _ :: _, _ :: _, [], _, h => by simp [lt] at h
  | a :: as, b :: bs, c :: cs, h1, h2 => by
    simp only [lt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
               beq_iff_eq] at h1 h2 ⊢
    rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, lt_trans as bs cs h1 h2⟩

/-- Adjacent elements of a list are strictly increasing. -/
def increasing : List (List UInt8) → Bool
  | a :: b :: rest => lt a b && increasing (b :: rest)
  | _ => true

/-- In an increasing list, every later element is greater than the first. -/
theorem lt_of_increasing :
    ∀ (a : List UInt8) (l : List (List UInt8)),
      increasing (a :: l) = true → ∀ x ∈ l, lt a x = true
  | _, [], _, _, hx => absurd hx List.not_mem_nil
  | a, b :: rest, h, x, hx => by
    simp only [increasing, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact lt_trans a b x h.1 (lt_of_increasing b rest h.2 x hx)

/-- An increasing list has no duplicates. -/
theorem nodup_of_increasing : ∀ l : List (List UInt8), increasing l = true → l.Nodup
  | [], _ => List.nodup_nil
  | a :: rest, h => by
    have hTail : increasing rest = true := by
      match rest, h with
      | [], _ => rfl
      | _ :: _, h => simp only [increasing, Bool.and_eq_true] at h; exact h.2
    refine List.nodup_cons.mpr ⟨fun hMem => ?_, nodup_of_increasing rest hTail⟩
    have := lt_of_increasing a rest h a hMem
    rw [lt_irrefl] at this
    exact Bool.false_ne_true this

/-!
## A Merge Sort by Structural Recursion

Each function takes a fuel argument, so that its recursion is structural
and the kernel can evaluate it.
With too little fuel the result is still a permutation, just not sorted;
the `decide` check below shows that the fuel used is enough.
-/

/-- Merge two lists, taking the smaller head first. -/
def merge : Nat → List (List UInt8) → List (List UInt8) → List (List UInt8)
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, x :: xs, [] => x :: xs
  | fuel + 1, x :: xs, y :: ys =>
    if lt y x then y :: merge fuel (x :: xs) ys else x :: merge fuel xs (y :: ys)

/-- Merge adjacent runs, halving their number. -/
def mergePass (fuel : Nat) : List (List (List UInt8)) → List (List (List UInt8))
  | xs :: ys :: rest => merge fuel xs ys :: mergePass fuel rest
  | runs => runs

/-- Merge runs repeatedly, then join what is left. -/
def mergeRuns (fuel : Nat) : Nat → List (List (List UInt8)) → List (List UInt8)
  | 0, runs => runs.flatten
  | _ + 1, [] => []
  | _ + 1, [run] => run
  | passes + 1, run1 :: run2 :: rest =>
    mergeRuns fuel passes (mergePass fuel (run1 :: run2 :: rest))

/-- Sort a list of names, starting from runs of one element. -/
def sort (fuel passes : Nat) (names : List (List UInt8)) : List (List UInt8) :=
  mergeRuns fuel passes (names.map ([·]))

theorem merge_perm :
    ∀ (fuel : Nat) (xs ys : List (List UInt8)), (merge fuel xs ys).Perm (xs ++ ys)
  | 0, _, _ => List.Perm.refl _
  | _ + 1, [], _ => List.Perm.refl _
  | _ + 1, _ :: _, [] => by simp [merge]
  | fuel + 1, x :: xs, y :: ys => by
    unfold merge
    split
    · -- `y` first: `y :: (x :: xs ++ ys)` is a permutation of `x :: xs ++ y :: ys`.
      refine ((merge_perm fuel (x :: xs) ys).cons y).trans ?_
      exact (List.perm_middle).symm
    · exact (merge_perm fuel xs (y :: ys)).cons x

theorem mergePass_perm (fuel : Nat) :
    ∀ runs : List (List (List UInt8)), (mergePass fuel runs).flatten.Perm runs.flatten
  | xs :: ys :: rest => by
    simp only [mergePass, List.flatten_cons, ← List.append_assoc]
    exact (merge_perm fuel xs ys).append (mergePass_perm fuel rest)
  | [] => List.Perm.refl _
  | [_] => List.Perm.refl _

theorem mergeRuns_perm (fuel : Nat) :
    ∀ (passes : Nat) (runs : List (List (List UInt8))),
      (mergeRuns fuel passes runs).Perm runs.flatten
  | 0, _ => List.Perm.refl _
  | _ + 1, [] => List.Perm.refl _
  | _ + 1, [_] => by simp [mergeRuns]
  | passes + 1, run1 :: run2 :: rest =>
    (mergeRuns_perm fuel passes _).trans (mergePass_perm fuel (run1 :: run2 :: rest))

theorem sort_perm (fuel passes : Nat) (names : List (List UInt8)) :
    (sort fuel passes names).Perm names := by
  refine (mergeRuns_perm fuel passes _).trans ?_
  have hJoin : ∀ l : List (List UInt8), (l.map ([·])).flatten = l := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => simp only [List.map_cons, List.flatten_cons, ih]; rfl
  rw [hJoin]

/-- A list of names whose sorted copy is increasing has no duplicates. -/
theorem nodup_of_sort_increasing (fuel passes : Nat) (names : List (List UInt8))
    (h : increasing (sort fuel passes names) = true) : names.Nodup :=
  (sort_perm fuel passes names).nodup_iff.mp (nodup_of_increasing _ h)

end Bytes

--------------------------------------------------------------------------------

/-!
## The Names Imported into `ACL2`
-/

/-- The names of the 973 symbols imported into the `ACL2` package. -/
theorem commonLispNames_nodup :
    (commonLispSymbolsFromMainLispPackage.map Symbol.name).Nodup :=
  -- 973 names: 10 passes suffice (2 ^ 10 ≥ 973), and each merge needs
  -- at most as many steps as there are names.
  Bytes.nodup_of_sort_increasing 1000 10 _ (by decide +kernel)

/-- Every symbol imported into `ACL2` is in the `COMMON-LISP` package. -/
theorem pack_of_mem_commonLispSymbols {sym : Symbol}
    (h : sym ∈ commonLispSymbolsFromMainLispPackage) :
    sym.pack = asciiBytes "COMMON-LISP" := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
  rfl

/-- No symbol imported into `ACL2` is named `ACL2-PKG-WITNESS`. -/
theorem witnessName_not_mem_commonLispNames :
    witnessName ∉ commonLispSymbolsFromMainLispPackage.map Symbol.name := by
  decide +kernel

--------------------------------------------------------------------------------

/-!
## The Built-in Packages
-/

/-- `COMMON-LISP` imports nothing, in every environment. -/
@[simp] theorem PackageEnv.imports_commonLisp (env : PackageEnv) :
    env.imports (asciiBytes "COMMON-LISP") = [] := by
  rfl

/-- `ACL2` imports the 973 `COMMON-LISP` symbols, in every environment. -/
theorem PackageEnv.imports_acl2 (env : PackageEnv) :
    env.imports (asciiBytes "ACL2") = commonLispSymbolsFromMainLispPackage := by
  rfl

/-- A symbol in the `COMMON-LISP` package is canonical, in every environment. -/
theorem PackageEnv.canonical_commonLisp (env : PackageEnv) (name : List UInt8) :
    env.Canonical ⟨asciiBytes "COMMON-LISP", name⟩ := by
  refine ⟨show asciiBytes "COMMON-LISP" ≠ [] by decide, ?_⟩
  simp [PackageEnv.importNames]

/-- The conditions V1–V3 hold for the built-in packages, in every environment. -/
theorem PackageEnv.importsOk_builtin (env : PackageEnv) :
    ∀ entry ∈ builtinPackages, env.ImportsOk entry.2 := by
  have hNil : env.ImportsOk [] := by simp [PackageEnv.ImportsOk]
  intro entry hEntry
  simp only [builtinPackages, List.mem_cons, List.not_mem_nil, or_false] at hEntry
  rcases hEntry with rfl | rfl | rfl | rfl | rfl
  · exact hNil
  · exact hNil
  · refine ⟨?_, commonLispNames_nodup, witnessName_not_mem_commonLispNames⟩
    intro sym hSym
    have hPack := pack_of_mem_commonLispSymbols hSym
    have := env.canonical_commonLisp sym.name
    rw [← hPack] at this
    exact this
  · exact hNil
  · exact hNil

--------------------------------------------------------------------------------

/-!
## Checking Validity

Only the built-in and declared packages import anything,
so an environment is valid when its declared packages pass a finite check.
-/

/--
The finite check of the declared packages:
V1–V3 for each declared package, and V4 for their names.
It is decidable, so a book's environment can be checked by `decide`.
-/
def PackageEnv.DeclaredOk (env : PackageEnv) : Prop :=
  (∀ entry ∈ env.declared, env.ImportsOk entry.2) ∧
  (∀ entry ∈ env.declared, entry.1 ≠ []) ∧
  (∀ entry ∈ env.declared, builtinPackages.lookup entry.1 = none) ∧
  (env.declared.map Prod.fst).Nodup

instance (env : PackageEnv) : Decidable env.DeclaredOk :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- A value found by `List.lookup` is the second component of an entry. -/
theorem exists_mem_of_lookup_eq_some {α β : Type} [BEq α] :
    ∀ {a : α} {l : List (α × β)} {b : β}, l.lookup a = some b → ∃ k, (k, b) ∈ l
  | _, [], _, h => by simp [List.lookup] at h
  | a, (k, c) :: rest, b, h => by
    simp only [List.lookup] at h
    split at h
    · cases h
      exact ⟨k, List.mem_cons_self⟩
    · obtain ⟨k', hk'⟩ := exists_mem_of_lookup_eq_some h
      exact ⟨k', List.mem_cons_of_mem _ hk'⟩

/-- An environment whose declared packages pass the check is valid. -/
theorem PackageEnv.valid_of_declaredOk (env : PackageEnv) (h : env.DeclaredOk) :
    env.Valid := by
  obtain ⟨hRows, hNonempty, hNotBuiltin, hDistinct⟩ := h
  refine ⟨?_, hNonempty, hNotBuiltin, hDistinct⟩
  intro pack
  unfold PackageEnv.imports
  split
  · rename_i syms hLookup
    obtain ⟨k, hMem⟩ := exists_mem_of_lookup_eq_some hLookup
    exact env.importsOk_builtin (k, syms) hMem
  · cases hDecl : env.declared.lookup pack with
    | none => simp [PackageEnv.ImportsOk]
    | some syms =>
      obtain ⟨k, hMem⟩ := exists_mem_of_lookup_eq_some hDecl
      exact hRows (k, syms) hMem

/-- The environment with no declared packages is valid. -/
theorem PackageEnv.empty_valid : PackageEnv.empty.Valid :=
  PackageEnv.empty.valid_of_declaredOk (by decide)

set_option maxRecDepth 4096 in
/--
A valid environment with one declared package, `DEMO`,
importing `ACL2::FOO`: the check works on a declared package.
The check needs a higher recursion limit than the default,
scoped to this declaration.
-/
theorem PackageEnv.demo_valid :
    (PackageEnv.mk [(asciiBytes "DEMO", [ACL2.Logic.acl2Sym "FOO"])]).Valid :=
  PackageEnv.valid_of_declaredOk _ (by decide)

--------------------------------------------------------------------------------

end ACL2.Model
