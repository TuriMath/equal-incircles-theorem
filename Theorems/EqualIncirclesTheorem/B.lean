import Mathlib

/-!
# Equal incircles theorem: statement B (Gauss, Formalizer B)

Source (Wikipedia, "Equal incircles theorem", from a Japanese sangaku):

> a series of rays are drawn from a given point to a given line such that the inscribed circles
> of the triangles formed by adjacent rays and the base line are equal. […] The theorem states
> that the incircles of the triangles formed (starting from any given ray) by every other ray,
> every third ray, etc. and the base line are also equal.

This version is deliberately elementary. Points are coordinate pairs in `ℝ × ℝ`. The base line
is `{B + s • v}` with direction `v ≠ 0`. The rays meet it at `P i = B + t i • v` for
`i = 0, …, n`, with `t 0 < t 1 < ⋯ < t n` (distinct and listed in order along the line). The
inradius of a triangle is written out by the school formula `r = 2 · area / perimeter`, i.e.
`r = |(Q - O) × (R - O)| / (|OQ| + |OR| + |QR|)`, with `|·|` the Euclidean length
`√(x² + y²)` (not Mathlib's sup metric on `ℝ × ℝ`) and `×` the 2D cross product.

## Mapping, source quote → Lean (one line each)

* "a given point"                     → `O : ℝ × ℝ`.
* "a given line"                      → base point `B`, direction `v`, `v ≠ 0`; the line is `B + s • v`.
* (setting, issue notes)              → the point is not on the line: `cross v (O - B) ≠ 0`.
* "a series of rays … to [the] line"  → `n : ℕ`, `t : ℕ → ℝ`; ray `i` meets the line at
                                        `pt B v t i = B + t i • v`, `i ≤ n`.
* (rays listed in order, distinct)    → `∀ i < n, t i < t (i + 1)`.
* "triangles formed by adjacent rays and the base line" → triangle `O, P i, P (i+1)`, `i + 1 ≤ n`.
* "inscribed circles … are equal"     → `inradius O (P i) (P (i+1)) = inradius O (P j) (P (j+1))`.
* "every other ray, every third ray, etc." → step `k ≥ 1`: triangle `O, P i, P (i+k)`, `i + k ≤ n`.
* "(starting from any given ray)"     → any start `i` (and `j`) with `i + k ≤ n`, `j + k ≤ n`.
* "are also equal"                    → `inradius O (P i) (P (i+k)) = inradius O (P j) (P (j+k))`;
                                        the common value may depend on `k`.

Not part of the statement: the proof lemma `tan γₙ = sinh θₙ` from the Wikipedia proof section.
-/

namespace TuriMath.EqualIncirclesTheorem.B

/-- The 2D cross product `u × v = u₁ v₂ - u₂ v₁`. -/
def cross (u w : ℝ × ℝ) : ℝ := u.1 * w.2 - u.2 * w.1

/-- Euclidean length `√(x² + y²)` of a vector in the plane. -/
noncomputable def len (u : ℝ × ℝ) : ℝ := Real.sqrt (u.1 ^ 2 + u.2 ^ 2)

/-- Inradius of the triangle `O Q R`: twice the area over the perimeter. -/
noncomputable def inradius (O Q R : ℝ × ℝ) : ℝ :=
  |cross (Q - O) (R - O)| / (len (Q - O) + len (R - O) + len (R - Q))

/-- The point where ray `i` meets the base line `B + s • v`. -/
def pt (B v : ℝ × ℝ) (t : ℕ → ℝ) (i : ℕ) : ℝ × ℝ := B + t i • v

/-- **Equal incircles theorem**, elementary coordinate form. -/
def Statement : Prop :=
  ∀ (O B v : ℝ × ℝ) (n : ℕ) (t : ℕ → ℝ),
    v ≠ 0 →
    cross v (O - B) ≠ 0 →
    (∀ i, i < n → t i < t (i + 1)) →
    (∀ i j, i + 1 ≤ n → j + 1 ≤ n →
      inradius O (pt B v t i) (pt B v t (i + 1)) = inradius O (pt B v t j) (pt B v t (j + 1))) →
    ∀ k i j, 1 ≤ k → i + k ≤ n → j + k ≤ n →
      inradius O (pt B v t i) (pt B v t (i + k)) = inradius O (pt B v t j) (pt B v t (j + k))

/-! ## Sanity section

Concrete configuration: `O = (0, 4)`, base line the x-axis (`B = (0, 0)`, `v = (1, 0)`),
`n = 3`, meeting points at `x = -63/4, -3, 3, 63/4`.
Lengths: `|O P₀| = |O P₃| = 65/4`, `|O P₁| = |O P₂| = 5`.
Adjacent triangles: `O P₀ P₁` has |cross| = 51, perimeter 65/4 + 5 + 51/4 = 34, r = 3/2;
`O P₁ P₂` has |cross| = 24, perimeter 5 + 5 + 6 = 16, r = 3/2; `O P₂ P₃` is the mirror of
`O P₀ P₁`, r = 3/2. Every other ray: `O P₀ P₂` has |cross| = 75, perimeter
65/4 + 5 + 75/4 = 40, r = 15/8, and `O P₁ P₃` is its mirror image, r = 15/8.
-/

section Sanity

/-- The meeting parameters of the example. -/
noncomputable def tEx : ℕ → ℝ
  | 0 => -63/4
  | 1 => -3
  | 2 => 3
  | _ => 63/4

lemma sqrt_of_sq {x c : ℝ} (h : x = c ^ 2) (hc : 0 ≤ c) : Real.sqrt x = c := by
  rw [h, Real.sqrt_sq hc]

lemma s9 : Real.sqrt 9 = 3 := sqrt_of_sq (by norm_num) (by norm_num)
lemma s16 : Real.sqrt 16 = 4 := sqrt_of_sq (by norm_num) (by norm_num)
lemma s25 : Real.sqrt 25 = 5 := sqrt_of_sq (by norm_num) (by norm_num)
lemma s36 : Real.sqrt 36 = 6 := sqrt_of_sq (by norm_num) (by norm_num)
lemma s65 : Real.sqrt (4225 / 16) = 65 / 4 := sqrt_of_sq (by norm_num) (by norm_num)
lemma s51 : Real.sqrt (2601 / 16) = 51 / 4 := sqrt_of_sq (by norm_num) (by norm_num)
lemma s75 : Real.sqrt (5625 / 16) = 75 / 4 := sqrt_of_sq (by norm_num) (by norm_num)

lemma r01 : inradius (0, 4) (pt (0, 0) (1, 0) tEx 0) (pt (0, 0) (1, 0) tEx 1) = 3 / 2 := by
  simp only [inradius, pt, tEx, cross, len, Prod.smul_mk, Prod.mk_add_mk, Prod.mk_sub_mk,
    smul_eq_mul]
  norm_num [abs_of_nonneg, s9, s16, s25, s36, s65, s51, s75]

lemma r12 : inradius (0, 4) (pt (0, 0) (1, 0) tEx 1) (pt (0, 0) (1, 0) tEx 2) = 3 / 2 := by
  simp only [inradius, pt, tEx, cross, len, Prod.smul_mk, Prod.mk_add_mk, Prod.mk_sub_mk,
    smul_eq_mul]
  norm_num [abs_of_nonneg, s9, s16, s25, s36, s65, s51, s75]

lemma r23 : inradius (0, 4) (pt (0, 0) (1, 0) tEx 2) (pt (0, 0) (1, 0) tEx 3) = 3 / 2 := by
  simp only [inradius, pt, tEx, cross, len, Prod.smul_mk, Prod.mk_add_mk, Prod.mk_sub_mk,
    smul_eq_mul]
  norm_num [abs_of_nonneg, s9, s16, s25, s36, s65, s51, s75]

/-- All hypotheses of `Statement` hold at once (n = 3, adjacent inradii all 3/2). -/
example :
    ((1, 0) : ℝ × ℝ) ≠ 0 ∧
    cross (1, 0) (((0, 4) : ℝ × ℝ) - (0, 0)) ≠ 0 ∧
    (∀ i, i < 3 → tEx i < tEx (i + 1)) ∧
    (∀ i j, i + 1 ≤ 3 → j + 1 ≤ 3 →
      inradius (0, 4) (pt (0, 0) (1, 0) tEx i) (pt (0, 0) (1, 0) tEx (i + 1)) =
        inradius (0, 4) (pt (0, 0) (1, 0) tEx j) (pt (0, 0) (1, 0) tEx (j + 1))) := by
  have hr : ∀ i, i + 1 ≤ 3 →
      inradius (0, 4) (pt (0, 0) (1, 0) tEx i) (pt (0, 0) (1, 0) tEx (i + 1)) = 3 / 2 := by
    intro i hi
    have hi' : i < 3 := by omega
    interval_cases i
    · exact r01
    · exact r12
    · exact r23
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Prod.ext_iff]
  · simp [cross]
  · intro i hi
    interval_cases i <;> norm_num [tEx]
  · intro i j hi hj
    rw [hr i hi, hr j hj]

/-- Concrete check 1: the conclusion for k = 2 in the example, both inradii are 15/8. -/
example :
    inradius (0, 4) (pt (0, 0) (1, 0) tEx 0) (pt (0, 0) (1, 0) tEx 2) = 15 / 8 ∧
    inradius (0, 4) (pt (0, 0) (1, 0) tEx 1) (pt (0, 0) (1, 0) tEx 3) = 15 / 8 := by
  simp only [inradius, pt, tEx, cross, len, Prod.smul_mk, Prod.mk_add_mk, Prod.mk_sub_mk,
    smul_eq_mul]
  norm_num [abs_of_nonneg, s9, s16, s25, s36, s65, s51, s75]

/-- The inradius formula on the 3-4-5 right triangle gives 1 (area 6, perimeter 12). -/
lemma r345 : inradius (0, 4) (0, 0) (3, 0) = 1 := by
  simp only [inradius, cross, len, Prod.mk_sub_mk]
  norm_num [s9, s16, s25]

/-- Concrete check 2: the hypothesis is not automatic. With `O = (0, 4)` and meeting points
`x = 0, 3, 6`, the first triangle is 3-4-5 (r = 1), but the second has sides 5, 3, √52,
|cross| = 12 and perimeter 8 + √52 > 12 (as √52 > 4), so r < 1. -/
example : inradius (0, 4) (0, 0) (3, 0) ≠ inradius (0, 4) (3, 0) (6, 0) := by
  rw [r345]
  simp only [inradius, cross, len, Prod.mk_sub_mk]
  norm_num [s9, s25]
  have hs : 4 < Real.sqrt 52 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  intro h
  rw [eq_div_iff (by positivity)] at h
  linarith

end Sanity

end TuriMath.EqualIncirclesTheorem.B
