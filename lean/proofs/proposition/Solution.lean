import Target

open scoped Matrix
open Matrix


abbrev admm_I := Σ _ : Fin 4, Fin 1
abbrev admm_J := Sum admm_I admm_I
abbrev admm_P := Equiv.Perm (Fin 4)

abbrev admm_A : Matrix admm_I admm_I ℚ := fun i j => if i = j then 37 / 38 else 5 / 38
abbrev admm_G : Matrix admm_I admm_I ℚ := admm_A.transpose * admm_A
abbrev admm_r : ℚ := 105 / 361
abbrev admm_L (σ : admm_P) : Matrix admm_I admm_I ℚ :=
  fun i j => if σ.symm j.1 ≤ σ.symm i.1 then admm_G i j else 0
abbrev admm_B (σ : admm_P) : Matrix admm_I admm_I ℚ :=
  fun i j => if i = j then 1 else
    if σ.symm j.1 < σ.symm i.1 then
      -admm_r * (1 - admm_r) ^ ((σ.symm i.1).val - (σ.symm j.1).val - 1)
    else 0
abbrev admm_D (σ : admm_P) : Matrix admm_J admm_J ℚ :=
  Matrix.fromBlocks (admm_B σ) 0 (-admm_A * admm_B σ) 1
abbrev admm_F (σ : admm_P) : Matrix admm_J admm_J ℚ :=
  Matrix.fromBlocks (admm_L σ) 0 admm_A 1
abbrev admm_R (σ : admm_P) : Matrix admm_J admm_J ℚ :=
  Matrix.fromBlocks (admm_L σ - admm_G) admm_A.transpose 0 1
abbrev admm_M : Matrix admm_J admm_J ℚ := (1 / 24 : ℚ) • ∑ σ : admm_P, admm_D σ * admm_R σ

theorem admm_g_cert : ∀ i j : admm_I, admm_G i j = if i = j then 1 else admm_r := by
  decide +kernel

theorem admm_inv_cert : ∀ σ : admm_P, admm_B σ * admm_L σ = 1 := by
  decide +kernel

abbrev admm_c : ℚ := -3439033920 / 16983563041
abbrev admm_u : ℚ := 1570968997 / 1787743478
abbrev admm_v : ℚ := 89414881920 / 322687697779
theorem admm_rows_cert : ∀ i : admm_I,
    (∑ j : admm_I, admm_M (Sum.inl i) (Sum.inl j)) = admm_c ∧
    (∑ j : admm_I, admm_M (Sum.inl i) (Sum.inr j)) = admm_u ∧
    (∑ j : admm_I, admm_M (Sum.inr i) (Sum.inl j)) = admm_v ∧
    (∑ j : admm_I, admm_M (Sum.inr i) (Sum.inr j)) = admm_c := by
  decide +kernel



theorem admm_detA_cert : admm_A.det ≠ 0 := by decide +kernel

theorem admm_left_inverse (σ : admm_P) : admm_D σ * admm_F σ = 1 := by
  have h : admm_B σ * admm_L σ = 1 := admm_inv_cert σ
  unfold admm_D admm_F
  rw [Matrix.fromBlocks_multiply]
  simp [Matrix.mul_assoc, h, Matrix.fromBlocks_one]

noncomputable def admm_rm {T : Type} [Fintype T] [DecidableEq T] :
    Matrix T T ℚ →+* Matrix T T ℝ := (Rat.castHom ℝ).mapMatrix

noncomputable def admm_ar : Matrix admm_I admm_I ℝ := admm_rm admm_A
noncomputable def admm_gr : Matrix admm_I admm_I ℝ := admm_ar.transpose * admm_ar
noncomputable def admm_lr (σ : admm_P) : Matrix admm_I admm_I ℝ :=
  fun i j => if σ.symm j.1 ≤ σ.symm i.1 then admm_gr i j else 0
noncomputable def admm_fr (σ : admm_P) : Matrix admm_J admm_J ℝ := Matrix.fromBlocks (admm_lr σ) 0 admm_ar 1
noncomputable def admm_rr (σ : admm_P) : Matrix admm_J admm_J ℝ := Matrix.fromBlocks (admm_lr σ - admm_gr) admm_ar.transpose 0 1
noncomputable def admm_mr : Matrix admm_J admm_J ℝ := (24 : ℝ)⁻¹ • ∑ σ : admm_P, (admm_fr σ)⁻¹ * admm_rr σ

theorem admm_gr_cast : admm_rm admm_G = admm_gr := by
  unfold admm_G admm_gr admm_ar
  rw [map_mul]
  rfl

theorem admm_lr_cast (σ : admm_P) : admm_rm (admm_L σ) = admm_lr σ := by
  ext i j
  change (↑(if σ.symm j.1 ≤ σ.symm i.1 then admm_G i j else 0) : ℝ) =
    if σ.symm j.1 ≤ σ.symm i.1 then admm_gr i j else 0
  split_ifs with h
  · exact congrFun (congrFun admm_gr_cast i) j
  · norm_num

theorem admm_fr_cast (σ : admm_P) : admm_rm (admm_F σ) = admm_fr σ := by
  unfold admm_fr admm_F
  change (Matrix.fromBlocks (admm_L σ) 0 admm_A 1).map (Rat.castHom ℝ) = _
  rw [Matrix.fromBlocks_map]
  change Matrix.fromBlocks (admm_rm (admm_L σ)) (admm_rm (0 : Matrix admm_I admm_I ℚ)) (admm_rm admm_A)
    (admm_rm (1 : Matrix admm_I admm_I ℚ)) = _
  simp only [admm_lr_cast, map_zero, map_one, admm_ar]

theorem admm_rr_cast (σ : admm_P) : admm_rm (admm_R σ) = admm_rr σ := by
  unfold admm_rr admm_R
  change (Matrix.fromBlocks (admm_L σ - admm_G) admm_A.transpose 0 1).map (Rat.castHom ℝ) = _
  rw [Matrix.fromBlocks_map]
  change Matrix.fromBlocks (admm_rm (admm_L σ - admm_G)) admm_ar.transpose
    (admm_rm (0 : Matrix admm_I admm_I ℚ)) (admm_rm (1 : Matrix admm_I admm_I ℚ)) = _
  simp only [map_sub, admm_lr_cast, admm_gr_cast, map_zero, map_one]

theorem admm_inv_cast (σ : admm_P) : (admm_fr σ)⁻¹ = admm_rm (admm_D σ) := by
  apply Matrix.inv_eq_left_inv
  rw [← admm_fr_cast, ← map_mul, admm_left_inverse, map_one]

theorem admm_mr_cast : admm_rm admm_M = admm_mr := by
  unfold admm_M admm_mr
  ext i j
  simp only [admm_inv_cast, ← admm_rr_cast, ← map_mul]
  change (↑((1 / 24 : ℚ) * (∑ σ : admm_P, (admm_D σ * admm_R σ) i j)) : ℝ) =
    (24 : ℝ)⁻¹ * ∑ σ : admm_P, ((admm_D σ * admm_R σ) i j : ℝ)
  push_cast
  ring

theorem admm_ar_det : admm_ar.det ≠ 0 := by
  unfold admm_ar
  change ((Rat.castHom ℝ).mapMatrix admm_A).det ≠ 0
  rw [← RingHom.map_det]
  change (admm_A.det : ℝ) ≠ 0
  exact_mod_cast admm_detA_cert

theorem admm_gr_value (i j : admm_I) : admm_gr i j = if i = j then 1 else (105/361 : ℝ) := by
  rw [← admm_gr_cast]
  change (↑(admm_G i j) : ℝ) = _
  rw [admm_g_cert]
  split_ifs <;> norm_num [admm_r]

theorem admm_gr_form : admm_gr = (256/361 : ℝ) • (1 : Matrix admm_I admm_I ℝ) + (Matrix.of fun (_ : admm_I) (_ : admm_I) => (105/361 : ℝ)) := by
  ext i j
  rw [admm_gr_value]
  by_cases h : i = j <;> norm_num [h]

theorem admm_min_lower (t : ℝ) (ht : (t • (1 : Matrix admm_I admm_I ℝ) - admm_gr).det = 0) :
    (256 / 361 : ℝ) ≤ t := by
  obtain ⟨x, hx, hxe⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr ht
  rw [admm_gr_form, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec] at hxe
  have he (i : admm_I) : (t - 256 / 361) * x i = (105/361 : ℝ) * ∑ j : admm_I, x j := by
    have h := congrFun hxe i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Matrix.mulVec, dotProduct, Matrix.of_apply, ← Finset.mul_sum] at h
    nlinarith only [h]
  by_contra! hlt
  have hs := congrArg (fun f : admm_I → ℝ => ∑ i : admm_I, f i) (funext he)
  simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  have cardI : Fintype.card admm_I = 4 := by decide
  rw [cardI] at hs
  norm_num at hs
  have hsum : (∑ j : admm_I, x j) = 0 := by
    by_contra hn
    have hprod : (t - 676/361) * ∑ j : admm_I, x j = 0 := by nlinarith only [hs]
    rcases mul_eq_zero.mp hprod with h | h
    · linarith
    · exact hn h
  apply hx
  funext i
  have h := he i
  rw [hsum, mul_zero] at h
  rcases mul_eq_zero.mp h with h | h
  · linarith
  · exact h



theorem admm_real_rows (i : admm_I) :
    (∑ j : admm_I, admm_mr (Sum.inl i) (Sum.inl j)) = (admm_c : ℝ) ∧
    (∑ j : admm_I, admm_mr (Sum.inl i) (Sum.inr j)) = (admm_u : ℝ) ∧
    (∑ j : admm_I, admm_mr (Sum.inr i) (Sum.inl j)) = (admm_v : ℝ) ∧
    (∑ j : admm_I, admm_mr (Sum.inr i) (Sum.inr j)) = (admm_c : ℝ) := by
  obtain ⟨h1,h2,h3,h4⟩ := admm_rows_cert i
  rw [← admm_mr_cast]
  change (∑ j : admm_I, (admm_M (Sum.inl i) (Sum.inl j) : ℝ)) = (admm_c : ℝ) ∧
    (∑ j : admm_I, (admm_M (Sum.inl i) (Sum.inr j) : ℝ)) = (admm_u : ℝ) ∧
    (∑ j : admm_I, (admm_M (Sum.inr i) (Sum.inl j) : ℝ)) = (admm_v : ℝ) ∧
    (∑ j : admm_I, (admm_M (Sum.inr i) (Sum.inr j) : ℝ)) = (admm_c : ℝ)
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2,
    by exact_mod_cast h3, by exact_mod_cast h4⟩

noncomputable def admm_mc : Matrix admm_J admm_J ℂ := fun i j => (admm_mr i j : ℂ)

theorem admm_violating_root :
    ∃ z : ℂ, (z • (1 : Matrix admm_J admm_J ℂ) - admm_mc).det = 0 ∧ (233/361 : ℝ) < ‖z‖ := by
  let y : ℝ := - Real.sqrt ((admm_u : ℝ) * (admm_v : ℝ))
  let z : ℝ := (admm_c : ℝ) + y
  have hu : (0 : ℝ) < (admm_u : ℝ) := by norm_num [admm_u]
  have hv : (0 : ℝ) < (admm_v : ℝ) := by norm_num [admm_v]
  have hsq : y ^ 2 = (admm_u : ℝ) * (admm_v : ℝ) := by
    dsimp [y]
    rw [neg_sq, Real.sq_sqrt (mul_nonneg hu.le hv.le)]
  have hlim : ((233/361 : ℝ) + (admm_c : ℝ)) ^ 2 < (admm_u : ℝ) * (admm_v : ℝ) := by
    norm_num [admm_c, admm_u, admm_v]
  have hpos : 0 < (233/361 : ℝ) + (admm_c : ℝ) := by norm_num [admm_c]
  have hneg : z < -(233/361 : ℝ) := by
    have hn : 0 ≤ -y := by dsimp [y]; simp [Real.sqrt_nonneg]
    by_contra! h
    have h1 : -y ≤ (233/361 : ℝ) + (admm_c : ℝ) := by dsimp [z] at h; linarith
    have h2 : (-y)^2 ≤ ((233/361 : ℝ) + (admm_c : ℝ))^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (add_nonneg hn hpos.le)]
    rw [neg_sq, hsq] at h2
    exact (not_le_of_gt hlim) h2
  let w : admm_J → ℝ := Sum.elim (fun _ => (admm_u : ℝ)) (fun _ => y)
  have hw : w ≠ 0 := by
    intro h
    have h0 := congrFun h (Sum.inl (⟨0, 0⟩ : admm_I))
    change (admm_u : ℝ) = 0 at h0
    linarith
  have heig : admm_mr *ᵥ w = z • w := by
    funext i
    cases i with
    | inl i =>
      obtain ⟨h1,h2,_,_⟩ := admm_real_rows i
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, w, Sum.elim_inl, Sum.elim_inr,
        Pi.smul_apply, smul_eq_mul, ← Finset.sum_mul, h1, h2, z]
      ring
    | inr i =>
      obtain ⟨_,_,h3,h4⟩ := admm_real_rows i
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, w, Sum.elim_inl, Sum.elim_inr,
        Pi.smul_apply, smul_eq_mul, ← Finset.sum_mul, h3, h4, z]
      nlinarith [hsq]
  have hdet : (z • (1 : Matrix admm_J admm_J ℝ) - admm_mr).det = 0 := by
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    exact ⟨w, hw, by rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig, sub_self]⟩
  have hmap : (z • (1 : Matrix admm_J admm_J ℝ) - admm_mr).map Complex.ofRealHom =
      (z : ℂ) • (1 : Matrix admm_J admm_J ℂ) - admm_mc := by
    ext i j
    by_cases h : i = j <;> simp [admm_mc, h, Matrix.map_apply]
  refine ⟨(z : ℂ), ?_, ?_⟩
  · rw [← hmap]
    change (Complex.ofRealHom.mapMatrix (z • (1 : Matrix admm_J admm_J ℝ) - admm_mr)).det = 0
    rw [← RingHom.map_det, hdet, map_zero]
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith


theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have h' := h 4 (fun _ => 1) (by decide) (by intro i; decide) admm_ar admm_ar_det
  have hnorm : ∀ (i : Fin 4) (j k : Fin 1),
      admm_gr ⟨i,j⟩ ⟨i,k⟩ = if j = k then 1 else 0 := by
    intro i j k
    have hk : j = k := Subsingleton.elim _ _
    subst k
    simp [admm_gr_value]
  obtain ⟨least, hleast, _, hbound⟩ := h' hnorm
  have hl := admm_min_lower least hleast
  obtain ⟨z, hz, hviol⟩ := admm_violating_root
  have hb := hbound z (show (z • (1 : Matrix admm_J admm_J ℂ) - admm_mc).det = 0 from hz)
  linarith
