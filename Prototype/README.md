# Prototype: ACL2 values as a dependent type

An experiment, not part of the model. Today, `Value` also contains symbols that
do not exist in ACL2, such as `ACL2::CAR`, and theorems carry a hypothesis that
excludes them. In `DependentValues.lean` the type excludes them: `Value P` has
only the values that exist when the packages are `P`.

Check it, after `lake build`, with:

```bash
lake env lean Prototype/DependentValues.lean
```

## What it covers

- package tables that are valid by construction, symbols and values;
- the functions that make symbols or list a package's imports;
- evaluation and truth, with no condition on the variables;
- three axioms: `axiomCarCons`, and the two that contradict each other when
  `ACL2::CAR` is a value;
- `make-list-ac`, a recursive function that is not built in.

## What we learned

- **It works.** There is no `sorry`, and only Lean's standard axioms are used.
- **The conditions disappear.** The true axioms are stated without `env.Valid`
  and without well-formed variables. `make-list-ac` needs no proof that it
  preserves well-formedness.
- **The work moves into one function.** Interning a name now has to prove that
  its result exists. The other functions keep their definitions.
- **Writing `ACL2` symbols needs care.** Checking one name against the 973
  imported ones took about 9 seconds. Converting the names once brings 100
  symbols down to 2 to 3 seconds, after a setup of about 18 seconds.

## What it does not show

- The other 126 axioms, substitution, ordinals, quoted values, soundness and the
  connection to ACL2Lean have not been tried.
- Books that declare their own packages have not been tried.
