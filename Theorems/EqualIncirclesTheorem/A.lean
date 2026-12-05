import Mathlib

/-!
# Equal incircles theorem — statement A (Noether)

Source (issue TuriMath/equal-incircles-theorem#1, quoting Wikipedia, "Equal incircles theorem"):

> a series of rays are drawn from a given point to a given line such that the inscribed circles
> of the triangles formed by adjacent rays and the base line are equal. […] The theorem states
> that the incircles of the triangles formed (starting from any given ray) by every other ray,
> every third ray, etc. and the base line are also equal.

Choices:
* The plane is `EuclideanSpace ℝ (Fin 2)`: the source and the issue notes say Euclidean plane.
* A ray from `O` is recorded by the point where it meets the base line; the issue notes fix this.
* "Equal incircles" is equality of `Affine.Simplex.inradius` (issue notes: equal radii).
* A triangle is quantified as any `Affine.Triangle` whose vertex list is `![O, p i, p j]`.
  Under the hypotheses `O, p i, p j` are affinely independent, so such a triangle exists and
  is unique; quantifying avoids carrying an independence proof inside the statement.
-/

namespace TuriMath.EqualIncirclesTheorem.A

open EuclideanGeometry

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- **Equal incircles theorem.**

Line-by-line map from the source to the Lean:
* "a given point" — `O : Plane`.
* "a given line" — `L : AffineSubspace ℝ Plane` with `finrank ℝ L.direction = 1`.
* (issue notes) the point is not on the line — `O ∉ L`.
* "a series of rays … to a given line" — finitely many rays, `n + 1` of them, meeting `L` at
  `p : Fin (n + 1) → Plane`, each `p i ∈ L`.
* (issue notes) the meeting points are pairwise distinct — `Function.Injective p`.
* (issue notes) listed in order along the line — `Sbtw ℝ (p i) (p j) (p k)` whenever `i < j < k`.
* "the triangle formed by two rays and the base line" — any triangle `T` with
  `T.points = ![O, p i, p j]`.
* "the inscribed circles of the triangles formed by adjacent rays … are equal" — for adjacent
  pairs `(i, i + 1)` and `(i', i' + 1)`, the two triangles have the same `inradius`.
* "every other ray, every third ray, etc. … are also equal" — for every gap `k`, any two
  triangles `O, p i, p (i + k)` and `O, p i', p (i' + k)` have the same `inradius`.
  (`k = 1` is the hypothesis again; `k = 0` is vacuous since no such triangle exists; the
  common radius may depend on `k`.)
-/
def Statement : Prop :=
  ∀ (n : ℕ) (O : Plane) (L : AffineSubspace ℝ Plane) (p : Fin (n + 1) → Plane),
    Module.finrank ℝ L.direction = 1 →
    O ∉ L →
    (∀ i, p i ∈ L) →
    Function.Injective p →
    (∀ i j k : Fin (n + 1), i < j → j < k → Sbtw ℝ (p i) (p j) (p k)) →
    (∀ (i j i' j' : Fin (n + 1)), (j : ℕ) = i + 1 → (j' : ℕ) = i' + 1 →
      ∀ T T' : Affine.Triangle ℝ Plane, T.points = ![O, p i, p j] →
        T'.points = ![O, p i', p j'] → T.inradius = T'.inradius) →
    ∀ (k : ℕ) (i j i' j' : Fin (n + 1)), (j : ℕ) = i + k → (j' : ℕ) = i' + k →
      ∀ T T' : Affine.Triangle ℝ Plane, T.points = ![O, p i, p j] →
        T'.points = ![O, p i', p j'] → T.inradius = T'.inradius

/-! ## Sanity section

All hypotheses of `Statement` hold at once, with `n = 2` (three rays, so the conclusion has
real content at `k = 2` beyond the hypothesis): `O = (0, 1)`, base line the `x`-axis,
`p 0 = (-1, 0)`, `p 1 = (0, 0)`, `p 2 = (1, 0)`. The two adjacent triangles are mirror images
in the `y`-axis, so their incircles are equal. We also exhibit the triangles themselves, so the
triangle quantifiers are not vacuous. -/

section Sanity

/-- Sanity configuration: the apex. -/
noncomputable def sO : Plane := !₂[0, 1]
/-- Sanity configuration: the left point. -/
noncomputable def sA : Plane := !₂[-1, 0]

/-- Sanity configuration: the meeting points `(-1, 0), (0, 0), (1, 0)`. -/
noncomputable def sp : Fin 3 → Plane := ![sA, 0, -sA]

/-- Sanity configuration: the base line. -/
noncomputable def sL : AffineSubspace ℝ Plane := line[ℝ, sA, -sA]

lemma sA_ne_zero : sA ≠ 0 := by
  intro h
  have := congrArg (fun v : Plane => v 0) h
  simp [sA] at this

lemma sA_ne_neg : sA ≠ -sA := by
  intro h
  have := congrArg (fun v : Plane => v 0) h
  simp [sA] at this
  norm_num at this

lemma inradius_eq_of_points {T T' : Affine.Triangle ℝ Plane} (h : T.points = T'.points) :
    T.inradius = T'.inradius := by
  have : T = T' := Affine.Simplex.ext (fun i => congrFun h i)
  rw [this]

/-- The reflection in the `y`-axis. -/
noncomputable def refl : Plane ≃ₗᵢ[ℝ] Plane := (ℝ ∙ sO).reflection

lemma refl_sO : refl sO = sO :=
  Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self _)

lemma sA_mem_orth : sA ∈ (ℝ ∙ sO)ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  simp [sA, sO, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]

lemma refl_sA : refl sA = -sA := by
  have h1 := Submodule.reflection_orthogonal_apply (ℝ ∙ sO) sA
  rw [Submodule.reflection_mem_subspace_eq_self sA_mem_orth] at h1
  simp only [refl]
  rw [← neg_neg ((ℝ ∙ sO).reflection sA), ← h1]

/-- The two adjacent triangles in the sanity configuration have equal inradius. -/
lemma key {T T' : Affine.Triangle ℝ Plane} (hT : T.points = ![sO, sA, 0])
    (hT' : T'.points = ![sO, 0, -sA]) : T.inradius = T'.inradius := by
  let f : Plane →ᵃⁱ[ℝ] Plane := refl.toLinearIsometry.toAffineIsometry
  let T'' := (T.map f.toAffineMap f.injective).reindex (Equiv.swap 1 2)
  have h : T''.inradius = T.inradius := by simp [T'']
  rw [← h]
  apply inradius_eq_of_points
  rw [hT']
  funext i
  fin_cases i <;>
    simp [T'', hT, f, Affine.Simplex.reindex, Affine.Simplex.map, Equiv.swap_apply_def,
      refl_sO, refl_sA]

lemma sL_finrank : Module.finrank ℝ sL.direction = 1 := by
  rw [sL, direction_affineSpan, vectorSpan_pair, finrank_span_singleton]
  intro h
  rw [vsub_eq_sub, sub_neg_eq_add, ← two_smul ℝ] at h
  exact sA_ne_zero (by simpa using h)

lemma sO_not_mem : sO ∉ sL := by
  intro h
  rw [sL, mem_affineSpan_pair_iff_exists_lineMap_eq] at h
  obtain ⟨r, hr⟩ := h
  have := congrArg (fun v : Plane => v 1) hr
  simp [sA, sO, AffineMap.lineMap_apply] at this

lemma sp_mem (i : Fin 3) : sp i ∈ sL := by
  fin_cases i
  · exact left_mem_affineSpan_pair ℝ _ _
  · show (0 : Plane) ∈ sL
    rw [← midpoint_self_neg ℝ sA]
    exact (sbtw_midpoint_of_ne ℝ (sA_ne_neg)).wbtw.mem_affineSpan
  · exact right_mem_affineSpan_pair ℝ _ _

lemma sp_injective : Function.Injective sp := by
  intro a b h
  have h0 := congrArg (fun v : Plane => v 0) h
  fin_cases a <;> fin_cases b <;> first | rfl | (simp only [sp, sA] at h0; norm_num at h0)

lemma sp_sbtw (i j k : Fin 3) (hij : i < j) (hjk : j < k) : Sbtw ℝ (sp i) (sp j) (sp k) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hjk
  show Sbtw ℝ sA 0 (-sA)
  rw [← midpoint_self_neg ℝ sA]
  exact sbtw_midpoint_of_ne ℝ sA_ne_neg

lemma sp_indep (a b : Fin 3) (hab : a ≠ b) : AffineIndependent ℝ ![sO, sp a, sp b] := by
  rw [affineIndependent_iff_not_collinear_set]
  intro hc
  have hab' : sp a ≠ sp b := sp_injective.ne hab
  have h := hc.mem_affineSpan_of_mem_of_ne (p₁ := sp a) (p₂ := sp b) (p₃ := sO)
    (by simp) (by simp) (by simp) hab'
  exact sO_not_mem (affineSpan_pair_le_of_mem_of_mem (sp_mem a) (sp_mem b) h)

lemma sp_adjacent (i j i' j' : Fin 3) (hj : (j : ℕ) = i + 1) (hj' : (j' : ℕ) = i' + 1)
    (T T' : Affine.Triangle ℝ Plane) (hT : T.points = ![sO, sp i, sp j])
    (hT' : T'.points = ![sO, sp i', sp j']) : T.inradius = T'.inradius := by
  fin_cases i <;> fin_cases j <;> simp at hj <;> fin_cases i' <;> fin_cases j' <;> simp at hj'
  · exact inradius_eq_of_points (hT.trans hT'.symm)
  · exact key hT hT'
  · exact (key hT' hT).symm
  · exact inradius_eq_of_points (hT.trans hT'.symm)

/-- **Sanity.** Every hypothesis of `Statement` holds for the configuration above (`n = 2`), and
the triangles named in the hypothesis (`k = 1`) and in the conclusion at `k = 2` exist. -/
example :
    Module.finrank ℝ sL.direction = 1 ∧
    sO ∉ sL ∧
    (∀ i, sp i ∈ sL) ∧
    Function.Injective sp ∧
    (∀ i j k : Fin 3, i < j → j < k → Sbtw ℝ (sp i) (sp j) (sp k)) ∧
    (∀ (i j i' j' : Fin 3), (j : ℕ) = i + 1 → (j' : ℕ) = i' + 1 →
      ∀ T T' : Affine.Triangle ℝ Plane, T.points = ![sO, sp i, sp j] →
        T'.points = ![sO, sp i', sp j'] → T.inradius = T'.inradius) ∧
    (∀ a b : Fin 3, a ≠ b → ∃ T : Affine.Triangle ℝ Plane, T.points = ![sO, sp a, sp b]) :=
  ⟨sL_finrank, sO_not_mem, sp_mem, sp_injective, sp_sbtw, sp_adjacent,
    fun a b hab => ⟨⟨_, sp_indep a b hab⟩, rfl⟩⟩

end Sanity

end TuriMath.EqualIncirclesTheorem.A
