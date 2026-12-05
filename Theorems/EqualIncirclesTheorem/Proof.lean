import Theorems.EqualIncirclesTheorem.Equiv

/-!
# Equal incircles theorem: proof (Euler)

Proof in the coordinate form `B.Statement`, then transported to `A.Statement` by `equiv`.

Idea (the "hyperbolic" substitution, written algebraically). Let `H` be the distance from `O` to
the base line and let `σ t` be the signed position of the point with parameter `t` along the line,
measured from the foot of the perpendicular in units of `H`. With `a = √(1 + σ²)` and
`u = σ + a` (that is, `u = e^θ` where `σ = sinh θ`), the inradius of `O P_x P_y` (`x < y`) is
`H * (1 - u x / u y) / 2`. Equal adjacent inradii make `u x / u (x')` the same ratio `ρ` for every
adjacent pair, so `u_i / u_{i+k} = ρ ^ k`, which does not depend on `i`.
-/

namespace TuriMath.EqualIncirclesTheorem

lemma alg (sx sy ax ay : ℝ) (hx : ax ^ 2 = 1 + sx ^ 2) (hy : ay ^ 2 = 1 + sy ^ 2)
    (hax : 0 < ax) (hay : 0 < ay) (hxy : sx < sy) :
    (sy - sx) / (ax + ay + (sy - sx)) = (1 - (sx + ax) / (sy + ay)) / 2 := by
  have hpy : 0 < sy + ay := by nlinarith [sq_nonneg (sy + ay), sq_nonneg (sy - ay)]
  have hd : 0 < ax + ay + (sy - sx) := by
    have : 0 < sx + ax := by nlinarith [sq_nonneg (sx + ax), sq_nonneg (sx - ax)]
    linarith
  rw [div_eq_iff hd.ne']
  field_simp
  nlinarith [hx, hy]

/-- Squared length of `v`. -/
def nrm (v : ℝ × ℝ) : ℝ := v.1 ^ 2 + v.2 ^ 2

/-- Normalised position `σ` along the line, from the foot of the perpendicular, in units of `H`. -/
noncomputable def sig (O b0 v : ℝ × ℝ) (x : ℝ) : ℝ :=
  (nrm v * x - ((O - b0).1 * v.1 + (O - b0).2 * v.2)) / |B.cross v (O - b0)|

/-- Distance from `O` to the line. -/
noncomputable def hgt (O b0 v : ℝ × ℝ) : ℝ := |B.cross v (O - b0)| / B.len v

lemma nrm_pos {v : ℝ × ℝ} (hv : v ≠ 0) : 0 < nrm v := by
  by_contra h
  unfold nrm at h
  apply hv
  have h1 : v.1 ^ 2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
  have h2 : v.2 ^ 2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
  exact Prod.ext (pow_eq_zero_iff (by norm_num) |>.mp h1) (pow_eq_zero_iff (by norm_num) |>.mp h2)

lemma len_eq_sqrt (v : ℝ × ℝ) : B.len v = Real.sqrt (nrm v) := rfl

lemma len_pos {v : ℝ × ℝ} (hv : v ≠ 0) : 0 < B.len v := by
  rw [len_eq_sqrt]; exact Real.sqrt_pos.mpr (nrm_pos hv)

lemma len_sq {v : ℝ × ℝ} : B.len v ^ 2 = nrm v := by
  rw [len_eq_sqrt, Real.sq_sqrt]; unfold nrm; positivity

/-- Distance from `O` to `b0 + x v`, in terms of `σ`. -/
lemma len_pt {O b0 v : ℝ × ℝ} (hv : v ≠ 0) (hD : B.cross v (O - b0) ≠ 0) (x : ℝ) :
    B.len (b0 + x • v - O) = hgt O b0 v * Real.sqrt (1 + sig O b0 v x ^ 2) := by
  have hN := nrm_pos hv
  have hD' : 0 < |B.cross v (O - b0)| := abs_pos.mpr hD
  have hl := len_pos hv
  have hls := len_sq (v := v)
  have hH : 0 ≤ hgt O b0 v := by unfold hgt; positivity
  rw [← Real.sqrt_sq hH, ← Real.sqrt_mul (sq_nonneg _), B.len]
  congr 1
  have : hgt O b0 v ^ 2 = B.cross v (O - b0) ^ 2 / nrm v := by
    rw [hgt, div_pow, hls, sq_abs]
  rw [this, sig, div_pow, sq_abs]
  simp only [B.cross, nrm, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at *
  field_simp
  ring

/-- `u = e^θ`, where `σ = sinh θ`. -/
noncomputable def uu (O b0 v : ℝ × ℝ) (x : ℝ) : ℝ :=
  sig O b0 v x + Real.sqrt (1 + sig O b0 v x ^ 2)

lemma uu_pos (O b0 v : ℝ × ℝ) (x : ℝ) : 0 < uu O b0 v x := by
  unfold uu
  have h1 : 0 < Real.sqrt (1 + sig O b0 v x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have h2 := Real.sq_sqrt (show 0 ≤ 1 + sig O b0 v x ^ 2 by positivity)
  nlinarith [sq_nonneg (sig O b0 v x + Real.sqrt (1 + sig O b0 v x ^ 2)),
    sq_nonneg (sig O b0 v x - Real.sqrt (1 + sig O b0 v x ^ 2))]

lemma inradius_pt {O b0 v : ℝ × ℝ} (hv : v ≠ 0) (hD : B.cross v (O - b0) ≠ 0) {x y : ℝ}
    (hxy : x < y) :
    B.inradius O (b0 + x • v) (b0 + y • v) =
      hgt O b0 v * ((1 - uu O b0 v x / uu O b0 v y) / 2) := by
  have hN := nrm_pos hv
  have hD' : 0 < |B.cross v (O - b0)| := abs_pos.mpr hD
  have hl := len_pos hv
  have hls := len_sq (v := v)
  have hHp : 0 < hgt O b0 v := by unfold hgt; positivity
  have hcr : B.cross (b0 + x • v - O) (b0 + y • v - O) = (y - x) * B.cross v (O - b0) := by
    simp only [B.cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hlen : B.len (b0 + y • v - (b0 + x • v)) = B.len v * (y - x) := by
    have : b0 + y • v - (b0 + x • v) = (y - x) • v := by
      ext <;> simp <;> ring
    rw [this, len_eq_sqrt, len_eq_sqrt]
    have : nrm ((y - x) • v) = (y - x) ^ 2 * nrm v := by
      simp only [nrm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]; ring
  have hd1 : sig O b0 v y - sig O b0 v x = nrm v * (y - x) / |B.cross v (O - b0)| := by
    unfold sig; field_simp; ring
  have e1 : B.len v * (y - x) = hgt O b0 v * (sig O b0 v y - sig O b0 v x) := by
    rw [hd1, hgt]; field_simp; exact hls
  have e2 : |(y - x) * B.cross v (O - b0)| = hgt O b0 v * (hgt O b0 v * (sig O b0 v y - sig O b0 v x)) := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < y - x), mul_comm, ← e1, hgt]
    field_simp
  unfold B.inradius
  rw [hcr, len_pt hv hD, len_pt hv hD, hlen, e2, e1]
  have hax := Real.sqrt_pos.mpr (show 0 < 1 + sig O b0 v x ^ 2 by positivity)
  have hay := Real.sqrt_pos.mpr (show 0 < 1 + sig O b0 v y ^ 2 by positivity)
  have hsl : sig O b0 v x < sig O b0 v y := by
    have : 0 < nrm v * (y - x) / |B.cross v (O - b0)| := by
      apply div_pos (mul_pos hN (by linarith)) hD'
    linarith
  have key := alg (sig O b0 v x) (sig O b0 v y) _ _ (Real.sq_sqrt (by positivity))
    (Real.sq_sqrt (by positivity)) hax hay hsl
  unfold uu
  rw [← key]
  have hden : 0 < Real.sqrt (1 + sig O b0 v x ^ 2) + Real.sqrt (1 + sig O b0 v y ^ 2) +
      (sig O b0 v y - sig O b0 v x) := by linarith
  field_simp

/-- The theorem in coordinate form. -/
theorem main_B : B.Statement := by
  intro O b0 v n t hv hD ht hadj k i j hk hi hj
  have htm := strictMono_aux t n ht
  have hH : 0 < hgt O b0 v := by
    have : 0 < |B.cross v (O - b0)| := abs_pos.mpr hD
    unfold hgt; have := len_pos hv; positivity
  let U : ℕ → ℝ := fun m => uu O b0 v (t m)
  have hU : ∀ m, 0 < U m := fun m => uu_pos _ _ _ _
  have hrad : ∀ a b : ℕ, a < b → b ≤ n →
      B.inradius O (B.pt b0 v t a) (B.pt b0 v t b) =
        hgt O b0 v * ((1 - U a / U b) / 2) := fun a b hab hb =>
    inradius_pt hv hD (htm a b hab hb)
  have hn : 1 ≤ n := by omega
  let ρ : ℝ := U 0 / U 1
  have hρ : ∀ m, m + 1 ≤ n → U m / U (m + 1) = ρ := by
    intro m hm
    have h := hadj m 0 hm hn
    rw [hrad m (m + 1) (by omega) hm, hrad 0 1 (by omega) hn] at h
    have := mul_left_cancel₀ hH.ne' h
    simp only [ρ]
    linarith
  have hpow : ∀ d a : ℕ, a + d ≤ n → U a / U (a + d) = ρ ^ d := by
    intro d
    induction d with
    | zero => intro a _; simp [(hU a).ne']
    | succ d ih =>
      intro a had
      have h1 := ih a (by omega)
      have h2 := hρ (a + d) (by omega)
      rw [pow_succ, ← h1, ← h2, ← add_assoc]
      have := (hU a).ne'
      have := (hU (a + d)).ne'
      have := (hU (a + d + 1)).ne'
      field_simp
  rw [hrad i (i + k) (by omega) hi, hrad j (j + k) (by omega) hj, hpow k i hi, hpow k j hj]

/-- **Equal incircles theorem** (statement A). -/
theorem main : A.Statement := equiv.mpr main_B

end TuriMath.EqualIncirclesTheorem
