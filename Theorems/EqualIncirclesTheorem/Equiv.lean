import Theorems.EqualIncirclesTheorem.A
import Theorems.EqualIncirclesTheorem.B

namespace TuriMath.EqualIncirclesTheorem

/-- Coordinates of a point of the plane. -/
noncomputable def co (x : A.Plane) : ℝ × ℝ := (x 0, x 1)

lemma dist_co (x y : A.Plane) : dist x y = B.len (co x - co y) := by
  rw [EuclideanSpace.dist_eq]
  simp [B.len, co, Fin.sum_univ_two, Real.dist_eq, sq_abs]

lemma dist_sq_co (x y : A.Plane) :
    dist x y ^ 2 = (co x - co y).1 ^ 2 + (co x - co y).2 ^ 2 := by
  rw [dist_co, B.len, Real.sq_sqrt (by positivity)]

lemma volume_eq (T : Affine.Triangle ℝ A.Plane) :
    T.volume = |B.cross (co (T.points 1) - co (T.points 0)) (co (T.points 2) - co (T.points 0))| / 2 := by
  have h := T.volume_sq_eq_mul_sub_mul_sub_mul_sub (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by decide)
  have ha := dist_sq_co (T.points 0) (T.points 1)
  have hb := dist_sq_co (T.points 0) (T.points 2)
  have hc := dist_sq_co (T.points 1) (T.points 2)
  generalize dist (T.points 0) (T.points 1) = a at *
  generalize dist (T.points 0) (T.points 2) = b at *
  generalize dist (T.points 1) (T.points 2) = c at *
  have hV : T.volume ^ 2 = (|B.cross (co (T.points 1) - co (T.points 0)) (co (T.points 2) - co (T.points 0))| / 2) ^ 2 := by
    rw [div_pow, sq_abs, h]
    have : (a + b + c) / 2 * ((a + b + c) / 2 - a) * ((a + b + c) / 2 - b) * ((a + b + c) / 2 - c)
        = (2 * a^2 * b^2 + 2 * a^2 * c^2 + 2 * b^2 * c^2 - (a^2)^2 - (b^2)^2 - (c^2)^2) / 16 := by ring
    rw [this, ha, hb, hc]
    simp only [B.cross, co, Prod.fst_sub, Prod.snd_sub]
    ring
  exact (sq_eq_sq₀ T.volume_pos.le (by positivity)).mp hV

lemma inradius_eq (T : Affine.Triangle ℝ A.Plane) :
    T.inradius = B.inradius (co (T.points 0)) (co (T.points 1)) (co (T.points 2)) := by
  have hV := volume_eq T
  have hVp := T.volume_pos
  have h0 := T.volume_eq_height_mul (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by decide)
  have h1 := T.volume_eq_height_mul (i₁ := 1) (i₂ := 0) (i₃ := 2) (by decide) (by decide) (by decide)
  have h2 := T.volume_eq_height_mul (i₁ := 2) (i₂ := 0) (i₃ := 1) (by decide) (by decide) (by decide)
  have hne : ∀ i j : Fin 3, i ≠ j → 0 < dist (T.points i) (T.points j) := fun i j h =>
    dist_pos.mpr (T.independent.injective.ne h)
  have d01 := hne 0 1 (by decide)
  have d02 := hne 0 2 (by decide)
  have d12 := hne 1 2 (by decide)
  rw [Affine.Simplex.inradius_eq_abs_inv_sum]
  simp only [Affine.Simplex.excenterWeightsUnnorm_empty_apply]
  rw [Fin.sum_univ_three]
  have e0 : (T.height 0)⁻¹ = dist (T.points 1) (T.points 2) / (2 * T.volume) := by
    field_simp; linarith
  have e1 : (T.height 1)⁻¹ = dist (T.points 0) (T.points 2) / (2 * T.volume) := by
    field_simp; linarith
  have e2 : (T.height 2)⁻¹ = dist (T.points 0) (T.points 1) / (2 * T.volume) := by
    field_simp; linarith
  rw [e0, e1, e2, B.inradius, ← dist_co, ← dist_co, ← dist_co, dist_comm (T.points 1) (T.points 0),
    dist_comm (T.points 2) (T.points 0), dist_comm (T.points 2) (T.points 1)]
  have : |B.cross (co (T.points 1) - co (T.points 0)) (co (T.points 2) - co (T.points 0))| = 2 * T.volume := by
    rw [hV]; ring
  rw [this, ← add_div, ← add_div, inv_div, abs_of_pos (by positivity)]
  ring

/-- from coordinates -/
noncomputable def mk (z : ℝ × ℝ) : A.Plane := !₂[z.1, z.2]

@[simp] lemma co_mk (z : ℝ × ℝ) : co (mk z) = z := by simp [co, mk]
@[simp] lemma mk_co (x : A.Plane) : mk (co x) = x := by
  ext i; fin_cases i <;> simp [co, mk]
@[simp] lemma co_zero : co 0 = 0 := by simp [co]
@[simp] lemma co_add (x y : A.Plane) : co (x + y) = co x + co y := by simp [co]
@[simp] lemma co_sub (x y : A.Plane) : co (x - y) = co x - co y := by simp [co]
@[simp] lemma co_smul (c : ℝ) (x : A.Plane) : co (c • x) = c • co x := by simp [co]
lemma co_injective : Function.Injective co := fun x y h => by
  rw [← mk_co x, ← mk_co y, h]

lemma inradius_of_points {T : Affine.Triangle ℝ A.Plane} {O Q R : A.Plane}
    (h : T.points = ![O, Q, R]) :
    T.inradius = B.inradius (co O) (co Q) (co R) := by
  rw [inradius_eq, h]; rfl

lemma exists_tri {O Q R : A.Plane}
    (h : B.cross (co Q - co O) (co R - co O) ≠ 0) :
    ∃ T : Affine.Triangle ℝ A.Plane, T.points = ![O, Q, R] := by
  have hind : AffineIndependent ℝ ![O, Q, R] := by
    rw [affineIndependent_iff_not_collinear_set]
    intro hc
    rw [collinear_iff_of_mem (p₀ := O) (by simp)] at hc
    obtain ⟨w, hw⟩ := hc
    obtain ⟨a, ha⟩ := hw Q (by simp)
    obtain ⟨b, hb⟩ := hw R (by simp)
    apply h
    have ha' := congrArg co ha
    have hb' := congrArg co hb
    simp only [vadd_eq_add, co_add, co_smul] at ha' hb'
    rw [ha', hb']
    simp [B.cross]
    ring
  exact ⟨⟨_, hind⟩, rfl⟩

lemma cross_pt (O b0 v : ℝ × ℝ) (t : ℕ → ℝ) (i j : ℕ) :
    B.cross (B.pt b0 v t i - O) (B.pt b0 v t j - O) = (t j - t i) * B.cross v (O - b0) := by
  simp only [B.cross, B.pt, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

lemma strictMono_aux (t : ℕ → ℝ) (n : ℕ) (ht : ∀ i, i < n → t i < t (i + 1)) :
    ∀ i j, i < j → j ≤ n → t i < t j := by
  intro i j hij hj
  induction j, hij using Nat.le_induction with
  | base => exact ht i (by omega)
  | succ m hm ih => exact (ih (by omega)).trans (ht m (by omega))

/-- the line `B + s v` -/
noncomputable def lineOf (b0 v : ℝ × ℝ) : AffineSubspace ℝ A.Plane :=
  AffineSubspace.mk' (mk b0) (ℝ ∙ mk v)

lemma mem_lineOf {b0 v : ℝ × ℝ} {x : A.Plane} :
    x ∈ lineOf b0 v ↔ ∃ c : ℝ, co x = b0 + c • v := by
  rw [lineOf, AffineSubspace.mem_mk', Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have := congrArg co hc
    simp only [vsub_eq_sub, co_smul, co_sub, co_mk] at this
    rw [this]; abel
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    apply co_injective
    simp only [vsub_eq_sub, co_smul, co_sub, co_mk, hc]
    abel

lemma mk_inj {b0 v : ℝ × ℝ} (hv : v ≠ 0) {a b : ℝ}
    (h : mk (b0 + a • v) = mk (b0 + b • v)) : a = b := by
  have := congrArg co h
  simp only [co_mk, add_right_inj] at this
  exact smul_left_injective ℝ hv this

lemma sbtw_pt {b0 v : ℝ × ℝ} (hv : v ≠ 0) {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    Sbtw ℝ (mk (b0 + a • v)) (mk (b0 + b • v)) (mk (b0 + c • v)) := by
  refine ⟨⟨(b - a) / (c - a), ⟨by apply div_nonneg <;> linarith, ?_⟩, ?_⟩, ?_, ?_⟩
  · rw [div_le_one (by linarith)]; linarith
  · apply co_injective
    simp only [AffineMap.lineMap_apply, co_add, co_smul, co_sub, co_mk, vsub_eq_sub, vadd_eq_add]
    have : c - a ≠ 0 := by linarith
    ext <;> simp <;> field_simp <;> ring
  · intro h; exact hab.ne' (mk_inj hv h)
  · intro h; exact hbc.ne (mk_inj hv h)

lemma B_of_A : A.Statement → B.Statement := by
  intro hA O b0 v n t hv hO ht hadj k i j hk hi hj
  have hv' : mk v ≠ 0 := fun h => hv (by simpa using congrArg co h)
  have htm := strictMono_aux t n ht
  let L := lineOf b0 v
  let p : Fin (n + 1) → A.Plane := fun i => mk (B.pt b0 v t i)
  have hcross : ∀ a b : ℕ, a ≠ b → a ≤ n → b ≤ n →
      ∃ T : Affine.Triangle ℝ A.Plane, T.points = ![mk O, mk (B.pt b0 v t a), mk (B.pt b0 v t b)] := by
    intro a b hab ha hb
    apply exists_tri
    simp only [co_mk]
    rw [cross_pt]
    have : t a ≠ t b := by
      rcases lt_or_gt_of_ne hab with h | h
      · exact (htm a b h hb).ne
      · exact (htm b a h ha).ne'
    exact mul_ne_zero (sub_ne_zero.mpr this.symm) hO
  have htF : ∀ i j : Fin (n + 1), i < j → t i < t j := fun i j h => htm i j h (by omega)
  have hpi : ∀ i j : Fin (n + 1), i ≠ j → p i ≠ p j := by
    intro i j hij h
    have := mk_inj (b0 := b0) hv (a := t i) (b := t j) (by simpa [p, B.pt] using h)
    rcases lt_or_gt_of_ne hij with h' | h'
    · exact (htF i j h').ne this
    · exact (htF j i h').ne' this
  have key := hA n (mk O) L p ?_ ?_ ?_ ?_ ?_ ?_
  · obtain ⟨T, hT⟩ := hcross i (i + k) (by omega) (by omega) hi
    obtain ⟨T', hT'⟩ := hcross j (j + k) (by omega) (by omega) hj
    have := key k ⟨i, by omega⟩ ⟨i + k, by omega⟩ ⟨j, by omega⟩ ⟨j + k, by omega⟩ rfl rfl T T' hT hT'
    rw [inradius_of_points hT, inradius_of_points hT'] at this
    simpa using this
  · show Module.finrank ℝ (lineOf b0 v).direction = 1
    rw [lineOf, AffineSubspace.direction_mk', finrank_span_singleton hv']
  · intro h
    obtain ⟨c, hc⟩ := mem_lineOf.mp h
    rw [co_mk] at hc
    apply hO
    rw [hc]
    simp [B.cross]
    ring
  · intro i
    exact mem_lineOf.mpr ⟨t i, by simp [p, B.pt]⟩
  · intro i j h
    by_contra hij
    exact hpi i j hij h
  · intro i j k hij hjk
    have := sbtw_pt (b0 := b0) hv (htF i j hij) (htF j k hjk)
    simpa [p, B.pt] using this
  · intro i j i' j' hj hj' T T' hT hT'
    rw [inradius_of_points hT, inradius_of_points hT']
    simp only [p, co_mk, co_mk]
    have := hadj i i' (by omega) (by omega)
    rw [show (j : ℕ) = i + 1 from hj, show (j' : ℕ) = i' + 1 from hj']
    simpa using this

lemma cross_zero {v w : ℝ × ℝ} (hv : v ≠ 0) (h : B.cross v w = 0) : ∃ r : ℝ, w = r • v := by
  simp only [B.cross] at h
  by_cases h0 : v.1 = 0
  · have h1 : v.2 ≠ 0 := fun h1 => hv (Prod.ext h0 h1)
    refine ⟨w.2 / v.2, Prod.ext ?_ ?_⟩
    · have : v.2 * w.1 = 0 := by rw [h0] at h; linarith
      have hw : w.1 = 0 := (mul_eq_zero.mp this).resolve_left h1
      simp [hw, h0]
    · simp; field_simp
  · refine ⟨w.1 / v.1, Prod.ext ?_ ?_⟩
    · simp; field_simp
    · simp; field_simp; linarith

lemma A_of_B : B.Statement → A.Statement := by
  intro hB n O L p hfin hO hmem hinj hsb hadj k i j i' j' hj hj' T T' hT hT'
  rw [inradius_of_points hT, inradius_of_points hT']
  have hne : ∀ (a b : Fin (n + 1)) (T : Affine.Triangle ℝ A.Plane),
      T.points = ![O, p a, p b] → a ≠ b := by
    intro a b T hT hab
    have : T.points 1 = T.points 2 := by rw [hT]; simp [hab]
    exact absurd (T.independent.injective this) (by decide)
  have hij := hne i j T hT
  have hn : 1 ≤ n := by
    by_contra h
    have : n = 0 := by omega
    subst this
    exact hij (Fin.ext (by have := i.2; have := j.2; omega))
  let o : Fin (n + 1) := ⟨0, by omega⟩
  let e : Fin (n + 1) := ⟨1, by omega⟩
  have hoe : o ≠ e := by simp [o, e, Fin.ext_iff]
  let v₀ : A.Plane := p e - p o
  have hv₀ : v₀ ≠ 0 := sub_ne_zero.mpr (hinj.ne hoe.symm)
  have hv₀mem : v₀ ∈ L.direction := AffineSubspace.vsub_mem_direction (hmem e) (hmem o)
  have hspan : ∀ w : L.direction, ∃ c : ℝ, c • (⟨v₀, hv₀mem⟩ : L.direction) = w :=
    (finrank_eq_one_iff_of_ne_zero' (⟨v₀, hv₀mem⟩ : L.direction) (by simpa using hv₀)).mp hfin
  have hc : ∀ m : Fin (n + 1), ∃ c : ℝ, c • v₀ = p m - p o := by
    intro m
    obtain ⟨c, hc⟩ := hspan ⟨p m - p o, AffineSubspace.vsub_mem_direction (hmem m) (hmem o)⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  choose c hc using hc
  let t : ℕ → ℝ := fun m => if h : m < n + 1 then c ⟨m, h⟩ else 0
  have ht_eq : ∀ m : Fin (n + 1), t m = c m := fun m => by simp only [t, m.2, dite_true]
  have hco : ∀ m : Fin (n + 1), co (p m) = B.pt (co (p o)) (co v₀) t m := by
    intro m
    have := congrArg co (hc m)
    simp only [co_smul, co_sub] at this
    simp only [B.pt, ht_eq, this]
    abel
  have hco0 : c o = 0 := by
    have h := hc o
    rw [sub_self] at h
    exact (smul_eq_zero.mp h).resolve_right hv₀
  have hco1 : c e = 1 := by
    have h := hc e
    have h2 : (c e - 1) • v₀ = 0 := by
      rw [sub_smul, h, one_smul]; simp [v₀]
    have := (smul_eq_zero.mp h2).resolve_right hv₀
    linarith
  have hvB : co v₀ ≠ 0 := fun h => hv₀ (co_injective (by simpa using h))
  have hOB : B.cross (co v₀) (co O - co (p o)) ≠ 0 := by
    intro h
    obtain ⟨r, hr⟩ := cross_zero hvB h
    apply hO
    have hO2 : O = r • v₀ +ᵥ p o := by
      apply co_injective
      simp only [vadd_eq_add, co_add, co_smul]
      rw [← hr]; abel
    rw [hO2]
    exact AffineSubspace.vadd_mem_of_mem_direction (L.direction.smul_mem r hv₀mem) (hmem o)
  have ht : ∀ m, m < n → t m < t (m + 1) := by
    intro m
    induction m with
    | zero =>
      intro _
      have h0 : t 0 = c o := ht_eq o
      have h1 : t 1 = c e := ht_eq e
      rw [h0, h1, hco0, hco1]; norm_num
    | succ m ih =>
      intro hm
      have ih' := ih (by omega)
      let a : Fin (n + 1) := ⟨m, by omega⟩
      let b : Fin (n + 1) := ⟨m + 1, by omega⟩
      let d : Fin (n + 1) := ⟨m + 2, by omega⟩
      have hs := hsb a b d (by simp [a, b, Fin.lt_def]) (by simp [b, d, Fin.lt_def])
      obtain ⟨⟨l, ⟨hl0, hl1⟩, hl⟩, hba, hbd⟩ := hs
      rw [AffineMap.lineMap_apply] at hl
      simp only [vsub_eq_sub, vadd_eq_add] at hl
      have hl0' : l ≠ 0 := by
        rintro rfl; apply hba; rw [← hl]; simp
      have hl1' : l ≠ 1 := by
        rintro rfl; apply hbd; rw [← hl]; simp
      have hscal : (c b) • v₀ = (c a + l * (c d - c a)) • v₀ := by
        have e : (c a + l * (c d - c a)) • v₀ = c a • v₀ + l • (c d • v₀ - c a • v₀) := by module
        rw [e, hc a, hc d, hc b, ← hl]
        module
      have hsc := smul_left_injective ℝ hv₀ hscal
      have ha : t m = c a := ht_eq a
      have hb : t (m + 1) = c b := ht_eq b
      have hd : t (m + 1 + 1) = c d := ht_eq d
      rw [ha, hb] at ih'
      rw [hb, hd]
      have lpos : 0 < l := lt_of_le_of_ne hl0 (Ne.symm hl0')
      have llt : l < 1 := lt_of_le_of_ne hl1 hl1'
      nlinarith [mul_pos lpos lpos, mul_pos (sub_pos.mpr llt) lpos]
  have htm := strictMono_aux t n ht
  have htF : ∀ a b : Fin (n + 1), a < b → t a < t b := fun a b h => htm a b h (by omega)
  have hexists : ∀ a b : Fin (n + 1), a ≠ b → ∃ T : Affine.Triangle ℝ A.Plane,
      T.points = ![O, p a, p b] := by
    intro a b hab
    apply exists_tri
    rw [hco a, hco b, cross_pt]
    have : t a ≠ t b := by
      rcases lt_or_gt_of_ne hab with h | h
      · exact (htF a b h).ne
      · exact (htF b a h).ne'
    exact mul_ne_zero (sub_ne_zero.mpr this.symm) hOB
  have hadjB : ∀ m m' : ℕ, m + 1 ≤ n → m' + 1 ≤ n →
      B.inradius (co O) (B.pt (co (p o)) (co v₀) t m) (B.pt (co (p o)) (co v₀) t (m + 1)) =
      B.inradius (co O) (B.pt (co (p o)) (co v₀) t m') (B.pt (co (p o)) (co v₀) t (m' + 1)) := by
    intro m m' hm hm'
    let a : Fin (n + 1) := ⟨m, by omega⟩
    let b : Fin (n + 1) := ⟨m + 1, by omega⟩
    let a' : Fin (n + 1) := ⟨m', by omega⟩
    let b' : Fin (n + 1) := ⟨m' + 1, by omega⟩
    obtain ⟨U, hU⟩ := hexists a b (by simp [a, b, Fin.ext_iff])
    obtain ⟨U', hU'⟩ := hexists a' b' (by simp [a', b', Fin.ext_iff])
    have := hadj a b a' b' rfl rfl U U' hU hU'
    rw [inradius_of_points hU, inradius_of_points hU', hco a, hco b, hco a', hco b'] at this
    exact this
  have hk : 1 ≤ k := by
    by_contra h
    apply hij
    apply Fin.ext
    omega
  have hi1 : (i : ℕ) + k ≤ n := by have := j.2; omega
  have hi2 : (i' : ℕ) + k ≤ n := by have := j'.2; omega
  have := hB (co O) (co (p o)) (co v₀) n t hvB hOB ht hadjB k i i' hk hi1 hi2
  rw [hco i, hco j, hco i', hco j', hj, hj']
  exact this

/-- **Equivalence of statements A and B.** Each direction takes the other statement as a
hypothesis and transports its configuration (`A_of_B`, `B_of_A`). -/
theorem equiv : A.Statement ↔ B.Statement := ⟨B_of_A, A_of_B⟩

end TuriMath.EqualIncirclesTheorem
