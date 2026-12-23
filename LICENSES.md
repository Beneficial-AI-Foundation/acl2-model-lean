# Licenses

Everything in this repository is under the BSD 3-Clause license.

Who holds the copyright on what:

| Files | Copyright | License text |
| --- | --- | --- |
| Everything in this repository, including the documentation, except for the other rows | Beneficial AI Foundation | `LICENSE` |
| `ACL2Model/ACL2Lean/Semantics.lean` and `ACL2Model/ACL2Lean/Rules.lean` | The ACL2Lean Authors | `ACL2Model/ACL2Lean/LICENSE` |
| The definitions of `zp`, `nfix`, `make-list-ac`, `eq`, `true-listp`, `endp`, `binary-append`, `nthcdr`, `evens`, `odds` and `intersection-equal`, quoted in `docs/PILOT.md`, in `ACL2Examples/Pilot.lean`, in `ACL2Books/ACL2Functions/` and in the book folders in `ACL2Books/ListsLight/` | Copyright (c) 2026, Regents of the University of Texas (from ACL2) | https://github.com/acl2/acl2/blob/master/LICENSE |
| The theorems from the book `kestrel/lists-light/make-list-ac`, quoted in `docs/` and in `ACL2Books/ListsLight/MakeListAc/` | Copyright (C) 2022-2023 Kestrel Institute | https://github.com/acl2/acl2/blob/master/books/3BSD-mod.txt |
| The definition of `finalcdr` and the theorems from the book `kestrel/lists-light/finalcdr`, quoted in `docs/` and in `ACL2Books/ListsLight/Finalcdr/` | Copyright (C) 2008-2011 Eric Smith and Stanford University; Copyright (C) 2013-2020 Kestrel Institute | https://github.com/acl2/acl2/blob/master/books/3BSD-mod.txt |
| The theorems from the book `kestrel/lists-light/evens-and-odds`, quoted in `docs/` and in `ACL2Books/ListsLight/EvensAndOdds/` | Copyright (C) 2023 Kestrel Institute | https://github.com/acl2/acl2/blob/master/books/3BSD-mod.txt |

Kestrel Institute's formalization of the ACL2 logic,
https://github.com/KestrelInstitute/acl2-in-lean, is a dependency of this
project (see `lakefile.toml`), not included in it. It is under its own BSD
3-Clause license.

ACL2Lean, https://github.com/OathTech/ACL2Lean, is also a dependency, for its
ACL2 interpreter (D59). It is under the same license as the two files of it that
are copied here (see the table).
