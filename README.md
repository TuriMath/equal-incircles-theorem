# Equal incircles theorem

Let O be a point and L a line in the Euclidean plane with O not on L, and let P₀, …, Pₙ be distinct points of L in order along L. If the triangles OPᵢPᵢ₊₁ formed by adjacent rays all have the same inradius, then for every k the triangles OPᵢPᵢ₊ₖ (every k-th ray) all have the same inradius, which may depend on k.

**Source:** Wikipedia, "Equal incircles theorem" (a Japanese sangaku); J. Tabov, *A note on the five-circle theorem*, Math. Mag. 63 (1989) 92–94.
**Status:** verified, Tier 3; proof in TuriMath/equal-incircles-theorem#3 (statements and equivalence in #2).

## What is checked

`Theorems/EqualIncirclesTheorem/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other. `Equiv.lean` proves they are equivalent. To judge whether the theorem is the right one, read `A.lean`.

## Proof

The theorem is proved for the coordinate statement B and transported to A by the equivalence. Let H be the distance from O to L and σ the signed position along L from the foot of the perpendicular, in units of H. With u = σ + √(1 + σ²), the inradius of OPₓPᵧ (x < y) is H·(1 − uₓ/uᵧ)/2. Equal adjacent inradii therefore make every ratio uᵢ/uᵢ₊₁ equal to a common ρ, so uᵢ/uᵢ₊ₖ = ρᵏ does not depend on i, and the inradii for gap k agree. Identifying Mathlib's inradius with |cross|/perimeter was the main work in the A–B stage.

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.
