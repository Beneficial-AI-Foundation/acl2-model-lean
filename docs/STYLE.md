# How we write comments and docs

Comments are for a reader who knows some Lean, but not necessarily ACL2 or the details of
this project. They should help that reader understand the idea, not repeat the code.

`ACL2Books/ListsLight/MakeListAc/Corollaries.lean` is an example.

## Where each thing goes

| Where | What it says |
| --- | --- |
| **The top of a file** | the idea of the file, once, in plain words. If its theorems follow a method, the steps of the method |
| **The docstring of a theorem** | what the theorem says, in one sentence. For an imported theorem, also the ACL2 theorem it comes from |
| **Inside a proof** | only a step that is not obvious, and why it is needed |
| **`docs/`** | what concerns several files: decisions, what we trust, plans |

The first paragraph of a docstring should make sense on its own: `docs/THEOREMS.md` copies
it.

## What to leave out

- **What the code already says.** "Replace `LEN` by `List.length`" before a line that does
  exactly this does not help. If the steps of a proof need names, the names of the lemmas
  usually give them.
- **What is written somewhere else.** Say it in one place, and point to it: the ACL2 form
  of an imported theorem is in `IMPORTS.md`, the reasons for a decision are in
  `DECISIONS.md`.
- **The same explanation in several theorems.** Explain it once, at the top of the file.
- **The history of the code,** such as "this used to be…". That belongs in Git.

## How to write

- Short sentences and common words. Explain a technical word the first time it is used.
- One example says more than a general description.
- Say why, not only what: the reason for a choice is what a reader cannot get from the
  code.
- When something is not proved, or only argued on paper, say so plainly.
- No author names, and no lines that say who or what wrote the text.

## Names

The rules for the names of imported theorems are in D55 of `DECISIONS.md`.
