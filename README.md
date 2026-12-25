# DujellaProject

## Problem 1.7(d)

**Both unconditional proofs passed Lean verification on macOS.** They establish
that for every fixed nonsquare integer $n$, there are only finitely many
quadruples of positive integers $a < b < c < d$ for which all six pairwise
products plus $n$ are integer squares. Equivalently, $D_{4,n}(N)$ is bounded
independently of $N$ and eventually constant.

[Read the manuscript](Problem%201.7%28d%29%20/Finiteness_1_7d.pdf) · [Compare the two proofs](Problem%201.7%28d%29%20/README.md)

## macOS verification results

On **25 December 2026**, the command `bash verify.sh` completed successfully
on an Apple silicon MacBook Pro (`darwin_aarch64`) with Lean 4.19.0 and
mathlib v4.19.0. The run used the verification setup in
[commit 7fb28f0](https://github.com/JAgbanwa/DujellaProject/commit/7fb28f0e439b451faf5265c0ab35fe4b926b522a).

| Proof | Final theorem | Theorem entries checked | Result |
| --- | --- | ---: | :---: |
| [FirstProof.lean](Problem%201.7%28d%29%20/Lean%20formalization%20/FirstProof.lean) | `Dn.First.finiteness_explicit` | 2,706 | **PASS** |
| [SecondProof.lean](Problem%201.7%28d%29%20/Lean%20formalization%20/SecondProof.lean) | `Dn.Second.finiteness_explicit` | 3,110 | **PASS** |

[CheckFirst.lean](Problem%201.7%28d%29%20/Lean%20formalization%20/CheckFirst.lean) and [CheckSecond.lean](Problem%201.7%28d%29%20/Lean%20formalization%20/CheckSecond.lean)
each verified the same explicit statement, `Dujella.problem_1_7d`, in separate
Lean environments. Both checks reported only Lean’s standard axioms
`propext`, `Classical.choice` and `Quot.sound`. Neither proof depends on
`sorry`, `admit` or any additional axiom.

The build finished with **zero errors and zero warnings**. Selected
lines from the Terminal output confirm both checks.

```text
info: ././././CheckFirst.lean:14:0: PASS FirstProof (2706 theorem entries). Dn.First.finiteness_explicit uses [propext, Quot.sound, Classical.choice].
info: ././././CheckSecond.lean:14:0: PASS SecondProof (3110 theorem entries). Dn.Second.finiteness_explicit uses [propext, Quot.sound, Classical.choice].
Build completed successfully.
```

## Reproduce the verification

Follow the [macOS Terminal instructions](Problem%201.7%28d%29%20/Lean%20formalization%20/README.md#macos-terminal)
or the [Windows PowerShell instructions](Problem%201.7%28d%29%20/Lean%20formalization%20/README.md#windows-powershell).
Both guides extract the project into a new folder to avoid the trailing
spaces in the repository’s directory names.
