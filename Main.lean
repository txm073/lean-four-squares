import Mathlib


-- Main predicate

def IsSumFourSquares (n : ℕ) : Prop :=
  ∃ a b c d : ℤ, (n : ℤ) = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2


-- Number theory section

lemma exists_sq_sum_eq_neg_one {p : ℕ} (hp : Nat.Prime p)
    : ∃ u v : ZMod p, u ^ 2 + v ^ 2 = (-1 : ZMod p) := by
  rcases hp.eq_two_or_odd with rfl | h_odd
  · use 1, 0
    decide
  obtain ⟨m, hm⟩ := Nat.odd_iff.mpr h_odd
  let f := fun a : Fin (m + 1) => (a : ZMod p) ^ 2
  let g := fun x : ZMod p => -1 - x
  have : Fact p.Prime := ⟨hp⟩
  have f_inj : Function.Injective f := by
    intro a b hab
    dsimp [f] at hab
    rw [←sub_eq_zero] at hab
    have h_factor :
      ((a : ZMod p) - (b : ZMod p)) * ((a : ZMod p) + (b : ZMod p)) = 0 := by grind
    rcases mul_eq_zero.mp h_factor with h_eq | h_eq_neg
    · apply Fin.ext
      rw [sub_eq_zero, ZMod.natCast_eq_natCast_iff] at h_eq
      exact h_eq.eq_of_lt_of_lt (by grind) (by grind)
    · have h_div : p ∣ (a + b) := by
        norm_cast at h_eq_neg
        rw [ZMod.natCast_eq_iff, ZMod.val_zero] at h_eq_neg
        simp only [zero_add] at h_eq_neg
        exact h_eq_neg
      have h_eq_zero := Nat.add_eq_zero_iff.mp (Nat.eq_zero_of_dvd_of_lt h_div (by grind))
      grind
  have g_bij : Function.Bijective g := by
    constructor
    · intro a b hab
      dsimp [g] at hab
      grind
    · intro y
      dsimp [g]
      use -1 - y
      grind
  let A : Finset (ZMod p) := Finset.univ.image f
  let B : Finset (ZMod p) := Finset.univ.image (g ∘ f)
  have h_card_a : A.card = m + 1 := by
    rw [Finset.card_image_of_injective]
    · simp only [Finset.card_univ, Fintype.card_fin]
    · exact f_inj
  have h_card_b : B.card = m + 1 := by
    rw [Finset.card_image_of_injective]
    · simp only [Finset.card_univ, Fintype.card_fin]
    · exact Function.Injective.comp (g_bij.injective) f_inj
  have h_inter : (A ∩ B).Nonempty := by
    by_contra h'
    have h_disj : A ∩ B = ∅ := Finset.not_nonempty_iff_eq_empty.mp h'
    have h_union := Finset.card_union_add_card_inter A B
    rw [h_disj, Finset.card_empty, h_card_a, h_card_b, Nat.add_zero] at h_union
    have h_sub := Finset.card_le_card (Finset.subset_univ (A ∪ B))
    have h_univ_card : (Finset.univ : Finset (ZMod p)).card = p := ZMod.card p
    rw [h_union, h_univ_card] at h_sub
    grind
  obtain ⟨x, hx⟩ := h_inter
  obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (Finset.mem_of_mem_inter_left hx)
  obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (Finset.mem_of_mem_inter_right hx)
  dsimp [f, g] at hu hv
  use u, v
  grind


-- Lattice definition and results

abbrev E := EuclideanSpace ℝ (Fin 4)

structure LatticeParameters where
  (p u v : ℕ)
  (hp : Nat.Prime p)
  (h : (u : ZMod p) ^ 2 + (v : ZMod p) ^ 2 = (-1 : ZMod p))

def primeVectors (params : LatticeParameters) : Fin 4 → E
  | 0 => WithLp.toLp 2 ![(params.p : ℝ), 0, 0, 0]
  | 1 => WithLp.toLp 2 ![0, (params.p : ℝ), 0, 0]
  | 2 => WithLp.toLp 2 ![(params.u : ℝ), (params.v : ℝ), 1, 0]
  | 3 => WithLp.toLp 2 ![(params.v : ℝ), -(params.u : ℝ), 0, 1]

def primeLattice (params : LatticeParameters) : Submodule ℤ E :=
  Submodule.span ℤ (Set.range (primeVectors params))

noncomputable def primeLatticeVectors (params : LatticeParameters)
    : Fin 4 → ↑(primeLattice params) :=
  fun i => ⟨primeVectors params i, Submodule.subset_span ⟨i, rfl⟩⟩

lemma primeVectors_linear_independent (params : LatticeParameters)
    : LinearIndependent ℝ (primeVectors params) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have e0 := congr_arg (fun x : E => x 0) hc
  have e1 := congr_arg (fun x : E => x 1) hc
  have e2 := congr_arg (fun x : E => x 2) hc
  have e3 := congr_arg (fun x : E => x 3) hc
  have hp : (params.p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr params.hp.ne_zero
  simp [Fin.sum_univ_four, primeVectors] at e0 e1 e2 e3
  simp [e2, e3, hp]  at e0 e1
  intro i
  fin_cases i
  all_goals grind

noncomputable def primeVectors_basis (params : LatticeParameters)
    : Module.Basis (Fin 4) ℝ E :=
  basisOfLinearIndependentOfCardEqFinrank
  (primeVectors_linear_independent params)
  (by simp only [Fintype.card_fin, finrank_euclideanSpace])

lemma primeLatticeVectors_linear_independent (params : LatticeParameters) :
    LinearIndependent ℤ (primeLatticeVectors params) := by
  rw [Fintype.linearIndependent_iff]
  have h_li := Fintype.linearIndependent_iff.mp 
    (primeVectors_linear_independent params)
  intro c hc
  let c' : Fin 4 → ℝ := fun i => (c i : ℝ)
  have hc' : ∑ i, c' i • (primeLatticeVectors params i).val = 0 := by
    rw [Fin.sum_univ_four] at ⊢ hc
    dsimp [c']
    norm_cast
  specialize h_li c' hc'
  intro i
  dsimp [c'] at h_li
  exact_mod_cast h_li i 

lemma primeLatticeVectors_linear_comb (params : LatticeParameters) :
    ∀ (x : ↑(primeLattice params)),
      ∃ c : Fin 4 → ℤ, x = ∑ i, c i • primeLatticeVectors params i := by
  intro x
  obtain ⟨c, hc⟩ :=
    (Submodule.mem_span_range_iff_exists_fun (R := ℤ)).mp x.property
  rw [eq_comm] at hc
  use c
  apply Subtype.ext
  dsimp [primeLatticeVectors]
  norm_cast at hc

lemma primeLatticeVectors_span (params : LatticeParameters)
    : ⊤ ≤ Submodule.span ℤ (Set.range (primeLatticeVectors params)) := by
  intro x hx
  obtain ⟨c, hc⟩ := primeLatticeVectors_linear_comb params x
  rw [hc]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)    

noncomputable def primeLattice_basis (params : LatticeParameters) :
    Module.Basis (Fin 4) ℤ (primeLattice params) :=
  Module.Basis.mk
    (primeLatticeVectors_linear_independent params)
    (primeLatticeVectors_span params)

def primeBasisMatrix (params : LatticeParameters)
    : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => primeVectors params j i

lemma primeBasisMatrix_det (params : LatticeParameters)
    : (primeBasisMatrix params).det = params.p ^ 2 := by
  let B := primeBasisMatrix params
  have hut : Matrix.IsUpperTriangular B := by
    intro i j
    fin_cases i <;> fin_cases j <;>
    simp [B, primeBasisMatrix, primeVectors] at *
  rw [B.det_of_isUpperTriangular hut, Fin.prod_univ_four]
  dsimp [B, primeBasisMatrix, primeVectors]
  grind

lemma primeVectors_basis_det (params : LatticeParameters)
  : (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det (primeVectors_basis params) 
    = (primeBasisMatrix params).det := by
  rw [Module.Basis.det_apply]
  congr 1
  ext i j
  simp [primeBasisMatrix, primeVectors_basis, Module.Basis.toMatrix_apply]

structure LatticeCongruences (x : E) (params : LatticeParameters) where
  (a b c d : ℤ)
  hx0 : x 0 = (a : ℝ)
  hx1 : x 1 = (b : ℝ)
  hx2 : x 2 = (c : ℝ)
  hx3 : x 3 = (d : ℝ)
  a_congr : (a : ZMod params.p) =
    (params.u : ZMod params.p) * (c : ZMod params.p) +
    (params.v : ZMod params.p) * (d : ZMod params.p)
  b_congr : (b : ZMod params.p) =
    (params.v : ZMod params.p) * (c : ZMod params.p) -
    (params.u : ZMod params.p) * (d : ZMod params.p)

lemma norm_ge_one_of_int_coords {x : E}
    (hint : ∀ i : Fin 4, ∃ z : ℤ, x i = (z : ℝ))
    (hne : x ≠ 0) : 1 ≤ ‖x‖ := by
  have hcoord : ∃ i : Fin 4, x i ≠ 0 := by
    by_contra! h
    apply hne
    ext i
    exact h i
  obtain ⟨i, hi⟩ := hcoord
  obtain ⟨z, hz⟩ := hint i
  have hz_ne : z ≠ 0 := by
    intro hz0
    apply hi
    rw [hz, hz0]
    simp
  have hz_abs : (1 : ℝ) ≤ |(z : ℝ)| := by
    have hz_int : (1 : ℤ) ≤ |z| := Int.one_le_abs hz_ne
    exact_mod_cast hz_int
  have hcoord_le : |x i| ≤ ‖x‖ := by
    rw [EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs]
    have hsum : (x i) ^ 2 ≤ ∑ j : Fin 4, (x j) ^ 2 := by
      exact Finset.single_le_sum
        (fun j hj => sq_nonneg (x j))
        (Finset.mem_univ i)
    apply (Real.le_sqrt (abs_nonneg (x.ofLp i)) (by positivity)).mpr
    simp [hsum]
  rw [hz] at hcoord_le
  exact le_trans hz_abs hcoord_le

def primeBasisMatrixInt (params : LatticeParameters) :
    Matrix (Fin 4) (Fin 4) ℤ :=
  !![params.p, 0, params.u, params.v;
     0, params.p, params.v, -params.u;
     0, 0, 1, 0;
     0, 0, 0, 1]

lemma primeBasisMatrixInt_cast (params : LatticeParameters) :
  (primeBasisMatrixInt params).map (Int.castRingHom ℝ) =
    primeBasisMatrix params := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [primeBasisMatrixInt, primeBasisMatrix, primeVectors,
      WithLp.ofLp_toLp]
    
lemma primeBasisMatrix_entry_int (params : LatticeParameters)
    (i j : Fin 4) :
    ∃ z : ℤ, primeBasisMatrix params i j = (z : ℝ) := by
  refine ⟨primeBasisMatrixInt params i j, ?_⟩
  have h := congrFun (congrFun (primeBasisMatrixInt_cast params) i) j
  simpa using h.symm

lemma primeLattice_coord_int (params : LatticeParameters)
    (c : Fin 4 → ℤ) (i : Fin 4) :
    (∑ j, c j • primeLatticeVectors params j).val.ofLp i =
      ((Matrix.mulVec (primeBasisMatrixInt params) c) i : ℝ) := by
  change
    (WithLp.ofLp (∑ j, c j • (primeVectors params j))) i = _
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, zsmul_eq_mul, Finset.sum_apply, Pi.mul_apply,
    Pi.intCast_apply]
  simp only [Matrix.mulVec, dotProduct]
  change
    (∑ j : Fin 4, (c j : ℝ) * primeBasisMatrix params i j) = _
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro j hj
  obtain ⟨a, ha⟩ := primeBasisMatrix_entry_int params i j
  have ha' : a = primeBasisMatrixInt params i j := by
    have h := congrFun (congrFun (primeBasisMatrixInt_cast params) i) j
    have h' : (a : ℝ) =
        (primeBasisMatrixInt params i j : ℝ) := by
      calc
        (a : ℝ) = primeBasisMatrix params i j := ha.symm
        _ = (primeBasisMatrixInt params i j : ℝ) := by
          simpa [Matrix.map_apply] using h.symm
    exact_mod_cast h'
  rw [ha, ← ha']
  push_cast
  rw [mul_comm]  

lemma primeLattice_norm_ge_one {params : LatticeParameters} {x : primeLattice params}
    (h_ne : x ≠ 0) : 1 ≤ ‖x‖ := by
  obtain ⟨c, hc⟩ := primeLatticeVectors_linear_comb params x
  let z : Fin 4 → ℤ := Matrix.mulVec (primeBasisMatrixInt params) c
  apply norm_ge_one_of_int_coords
  · intro i 
    use z i
    rw [← primeLattice_coord_int]
    exact congrArg (fun y : E => y.ofLp i) (congrArg Subtype.val hc)
  · intro hx
    apply h_ne
    apply Subtype.ext
    exact hx

lemma primeLattice_mem_iff (x : E) (params : LatticeParameters)
    : x ∈ primeLattice params ↔ Nonempty (LatticeCongruences x params) := by
  constructor
  · intro h
    rw [primeLattice] at h
    obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun (R := ℤ)).mp h
    rw [Fin.sum_univ_four] at hf
    let a : ℤ := f 0 * params.p + f 2 * params.u + f 3 * params.v
    let b : ℤ := f 1 * params.p + f 2 * params.v - f 3 * params.u
    let c : ℤ := f 2
    let d : ℤ := f 3
    have hx0' := congr_arg (fun v : E => v 0) hf
    have hx1' := congr_arg (fun v : E => v 1) hf
    have hx2' := congr_arg (fun v : E => v 2) hf
    have hx3' := congr_arg (fun v : E => v 3) hf
    simp [primeVectors] at hx0' hx1' hx2' hx3'
    exact ⟨a, b, c, d, (by grind), (by grind), (by grind), (by grind),
      (by simp [a, c, d, mul_comm]), (by simp [b, c, d, mul_comm])⟩
  · intro hc
    obtain ⟨hc⟩ := hc
    let x₀ := (hc.a - params.u * hc.c - params.v * hc.d)
    let x₁ := (hc.b - params.v * hc.c + params.u * hc.d)
    have h_div₀ : ↑params.p ∣ x₀ := by
      dsimp [x₀]
      have h := sub_eq_zero.mpr (hc.a_congr)
      norm_cast at h
      rwa [ZMod.intCast_zmod_eq_zero_iff_dvd, ←sub_sub] at h
    have h_div₁ : ↑params.p ∣ x₁ := by
      dsimp [x₁]
      have h := sub_eq_zero.mpr (hc.b_congr)
      norm_cast at h
      rwa [ZMod.intCast_zmod_eq_zero_iff_dvd, ←sub_add] at h
    let c : Fin 4 → ℤ := ![x₀ / ↑params.p, x₁ / ↑params.p, hc.c, hc.d]
    let b := primeVectors params
    let v := c 0 • b 0 + c 1 • b 1 + c 2 • b 2 + c 3 • b 3
    have h_eq : x = v := by
      ext i
      simp only [primeVectors, v, c, b]
      fin_cases i
      · simp [hc.hx0]
        norm_cast
        simp [Int.ediv_mul_cancel h_div₀]
        grind
      · simp [hc.hx1]
        norm_cast
        simp [Int.ediv_mul_cancel h_div₁]
        grind
      · simp [hc.hx2]
      · simp [hc.hx3]
    rw [h_eq, primeLattice, Submodule.mem_span_range_iff_exists_fun]
    use c
    rw [Fin.sum_univ_four]

lemma primeLattice_norm_dvd {x : E} {params : LatticeParameters}
    (hx : x ∈ primeLattice params)
    : ∃ n : ℤ, ‖x‖ ^ 2 = (n : ℝ) ∧ (params.p : ℤ) ∣ n := by
  obtain ⟨hc⟩ := (primeLattice_mem_iff x params).mp hx
  use hc.a ^ 2 + hc.b ^ 2 + hc.c ^ 2 + hc.d ^ 2
  constructor
  · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    repeat rw [Real.norm_eq_abs, sq_abs]
    simp [hc.hx0, hc.hx1, hc.hx2, hc.hx3]
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ params.p).mp
    push_cast
    have hfactor :
      (params.u * (hc.c : ZMod params.p) + params.v * (hc.d : ZMod params.p)) ^ 2 
      + (params.v * (hc.c : ZMod params.p) - params.u * (hc.d : ZMod params.p)) ^ 2 
      = (params.u ^ 2 + params.v ^ 2) * (hc.c ^ 2 + hc.d ^ 2) := by grind
    rw [hc.a_congr, hc.b_congr, hfactor, params.h]
    grind


instance primeLattice_discrete (params : LatticeParameters)
    : DiscreteTopology ↑(primeLattice params) := by sorry

instance primeLattice_isZLattice (params : LatticeParameters)
    : IsZLattice ℝ (primeLattice params) := by sorry

lemma fundamentalDomain_volume :
    MeasureTheory.volume
      (ZSpan.fundamentalDomain
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis) = 1 := by sorry

lemma primeLattice_covolume' (params : LatticeParameters)
    : ZLattice.covolume (primeLattice params) = params.p ^ 2 := by 
  rw [ZLattice.covolume_eq_det_mul_measureReal (L := primeLattice params) 
      (b := primeLattice_basis params) (b₀ := primeVectors_basis params) 
      (MeasureTheory.volume)]
  let b₀ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  rw [ZSpan.measureReal_fundamentalDomain (b := primeVectors_basis params)
      (μ := MeasureTheory.volume) (b₀ := b₀)] 
  have hfun : (Subtype.val ∘ ⇑(primeLattice_basis params)) = 
      ↑(primeVectors_basis params) := by
    funext i
    change ((primeLattice_basis params) i).val = primeVectors_basis params i
    simp [primeLattice_basis, primeLatticeVectors, primeVectors_basis]
  rw [hfun, Module.Basis.det_self, abs_one, one_mul]
  simp [b₀, primeVectors_basis_det, primeBasisMatrix_det]
  

#check ZLattice.covolume_eq_det
#check ZLattice.covolume_eq_measure_fundamentalDomain

lemma primeLattice_covolume (params : LatticeParameters)
    : ENNReal.ofReal (ZLattice.covolume (primeLattice params)) =
        ENNReal.ofReal ((params.p : ℝ) ^ 2) := by
  rw [ZLattice.covolume_eq_det_mul_measure
    (L := primeLattice params)
    (b := primeLattice_basis params)
    (b₀ := primeVectors_basis params)
    (MeasureTheory.volume)]
  let b₀ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  rw [ZSpan.measure_fundamentalDomain
    (b := primeVectors_basis params)
    (μ := MeasureTheory.volume)
    (b₀ := b₀)]
  have hfun :
      (Subtype.val ∘ ⇑(primeLattice_basis params)) =
        ⇑(primeVectors_basis params) := by
    funext i
    change ((primeLattice_basis params) i).val =
      primeVectors_basis params i
    simp [primeLattice_basis, primeLatticeVectors, primeVectors_basis]
  rw [hfun, Module.Basis.det_self, abs_one, one_mul]
  simp [b₀, fundamentalDomain_volume,
    primeVectors_basis_det, primeBasisMatrix_det, abs_sq]

lemma volume_ball (x : E) (r : ℝ) (hr : 0 ≤ r)
    : MeasureTheory.volume (Metric.ball x r) = ENNReal.ofReal (Real.pi ^ 2 / 2 * r ^ 4) := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 2 * 2 := by
    simp
  rw [InnerProductSpace.volume_ball_of_dim_even hdim]
  norm_num [Nat.factorial]
  rw [←ENNReal.ofReal_pow hr, ←ENNReal.ofReal_mul (by positivity)]
  congr 1
  grind
  
lemma primeLattice_exists_nonzero_mem_ball (params : LatticeParameters)
    : ∃ x ∈ primeLattice params, x ≠ 0 ∧ ‖x‖ ^ 2 < 2 * params.p := by 
  let B : Set E := Metric.ball (0 : E) (Real.sqrt (2 * params.p))
  let : Countable (Fin 4 →₀ ℤ) := inferInstance
  let : Countable ↥(primeLattice params) :=
    Function.Injective.countable
      (primeLattice_basis params).repr.injective
  have h_span : Submodule.span ℤ (Set.range (primeVectors params)) 
      = primeLattice params := by rfl
  have h_range :
      Set.range ⇑(primeVectors_basis params) =
        Set.range (primeVectors params) := by
    congr 1
    funext i
    simp [primeVectors_basis]  
  have h_fund :
    MeasureTheory.IsAddFundamentalDomain
      (↑(primeLattice params))
      (ZSpan.fundamentalDomain (primeVectors_basis params))
      MeasureTheory.volume := by
    rw [← h_span, ←h_range]
    exact ZSpan.isAddFundamentalDomain (primeVectors_basis params) MeasureTheory.volume
  have h_symm : ∀ x ∈ B, -x ∈ B := by
    intro x hx
    change dist (-x) 0 < _ 
    rw [dist_zero_right, norm_neg]
    change dist x 0 < _ at hx
    rwa [dist_zero_right] at hx
  have h_conv : Convex ℝ B := convex_ball (0 : E) (Real.sqrt (2 * params.p))
  have h_volume_real :
      (MeasureTheory.volume
        (ZSpan.fundamentalDomain (primeVectors_basis params))).toReal * 2 ^ 4 <
      Real.pi ^ 2 / 2 * Real.sqrt (2 * (params.p : ℝ)) ^ 4 := by
    have hv := volume_ball (0 : E) (Real.sqrt (2 * params.p)) (by norm_num)
    change
      MeasureTheory.volume.real
          (ZSpan.fundamentalDomain (primeVectors_basis params)) * 2 ^ 4 <
        Real.pi ^ 2 / 2 * Real.sqrt (2 * (params.p : ℝ)) ^ 4
    rw [ZSpan.measureReal_fundamentalDomain
      (b := primeVectors_basis params)
      (μ := MeasureTheory.volume)
      (b₀ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis)]
    rw [fundamentalDomain_volume, primeVectors_basis_det, primeBasisMatrix_det, abs_sq]
    simp only [mul_one, Nat.ofNat_nonneg, Real.sqrt_mul]
    have h_pos : (0 : ℝ) < params.p := by exact_mod_cast params.hp.pos
    have h_pi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have h_sqrt : (Real.sqrt 2 * Real.sqrt (params.p : ℝ)) ^ 4 =
        4 * (params.p : ℝ) ^ 2 := by
      have h_sq : ∀ (x : ℝ), x ^ 4 = (x ^ 2) ^ 2 := by 
        intro x
        rw [show 4 = 2 * 2 by rfl, pow_mul x 2 2]
      rw [←Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), h_sq]
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ (2 * params.p))]
      ring
    nlinarith [sq_nonneg (Real.pi - 3)]
  let F := ZSpan.fundamentalDomain (primeVectors_basis params)
  have h_F :
      MeasureTheory.volume
        (ZSpan.fundamentalDomain (primeVectors_basis params)) =
        ENNReal.ofReal ((params.p : ℝ) ^ 2) := by
    rw [ZSpan.measure_fundamentalDomain
      (b := primeVectors_basis params)
      (μ := MeasureTheory.volume)
      (b₀ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis)]
    rw [fundamentalDomain_volume, primeVectors_basis_det,
      primeBasisMatrix_det, abs_sq]
    norm_num
  have h_volume :
      MeasureTheory.volume F * 2 ^ (Module.finrank ℝ E) < MeasureTheory.volume B := by
    have h := (ENNReal.ofReal_lt_ofReal_iff (by positivity [params.hp.pos])).mpr h_volume_real
    sorry
  dsimp [F] at h_volume
  obtain ⟨a, ha_ne, ha_mem⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      (μ := MeasureTheory.volume)
      (F := ZSpan.fundamentalDomain (primeVectors_basis params))
      (s := B)
      (L := (primeLattice params).toAddSubgroup)
      h_fund
      h_symm
      h_conv
      h_volume
  use a
  simp only [Nat.ofNat_nonneg, Real.sqrt_mul, Metric.mem_ball, dist_zero_right, B] at ha_mem
  have h_norm : 1 ≤ ‖(a : E)‖ := primeLattice_norm_ge_one ha_ne
  have h_sq_norm : ‖(a : E)‖ ^ 2 < ((Real.sqrt 2) * (Real.sqrt params.p)) ^ 2 := by
    simp [sq]
    nlinarith [h_norm, ha_mem]
  rw [←Real.sqrt_mul (by grind)] at h_sq_norm
  rw [Real.sq_sqrt (by positivity [params.hp.pos])] at h_sq_norm
  exact ⟨a.property, (by exact_mod_cast ha_ne), (by nlinarith [h_sq_norm])⟩ 

-- Helpers and main result

lemma isSumFourSquares_trivial {n : ℕ} (hn : n < 2) : IsSumFourSquares n := by
  by_cases h : n = 0
  · use 0, 0, 0, 0
    grind
  use 1, 0, 0, 0
  grind

lemma isSumFourSquares_mul {m n : ℕ}
  (hm : IsSumFourSquares m) (hn : IsSumFourSquares n)
    : IsSumFourSquares (m * n) := by
  obtain ⟨a₁, a₂, a₃, a₄, h₁⟩ := hm
  obtain ⟨b₁, b₂, b₃, b₄, h₂⟩ := hn
  use (a₁*b₁-a₂*b₂-a₃*b₃-a₄*b₄), (a₁*b₂+a₂*b₁+a₃*b₄-a₄*b₃)
  use (a₁*b₃-a₂*b₄+a₃*b₁+a₄*b₂), (a₁*b₄+a₂*b₃-a₃*b₂+a₄*b₁)
  grind

lemma isSumFourSquares_prime {p : ℕ} (hp : Nat.Prime p) : IsSumFourSquares p := by
  obtain ⟨u, v, h⟩ := exists_sq_sum_eq_neg_one hp 
  have : NeZero p := ⟨hp.ne_zero⟩
  let params : LatticeParameters := ⟨p, u.val, v.val, hp, (by simpa using h)⟩ 
  obtain ⟨x, h_mem, h_gt, h_lt⟩ := primeLattice_exists_nonzero_mem_ball params
  have h_gt' : (0 : ℤ) < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h_gt)
  obtain ⟨norm, ⟨h_norm, h_div⟩⟩ := primeLattice_norm_dvd h_mem
  obtain ⟨k, hk⟩ := h_div
  have h : k = 1 := by 
    by_contra h'
    rcases Int.ne_iff_lt_or_gt.mp h' with h_lt_one | h_gt_one
    · have h_norm_nonpos : params.p * k ≤ 0 := mul_nonpos_iff.mpr
        (Or.inl (And.intro (by grind) (by grind)))
      have h_norm_pos : (0 : ℤ) < (norm : ℤ) := by 
        rw [h_norm] at h_gt'
        exact_mod_cast h_gt'
      nlinarith 
    · have h_norm_ge : ↑norm ≥ (2 : ℤ) * ↑params.p := by 
        rw [h_norm] at h_lt 
        rw [mul_comm] at hk
        rw [hk, ge_iff_le] 
        exact (Int.mul_le_mul_right (by grind)).mpr (by grind)
      have h_norm_lt' : (norm : ℝ) < ((2 * params.p) : ℝ) := by 
        rw [h_norm] at h_lt
        exact h_lt
      have h_norm_lt := by exact_mod_cast h_norm_lt'          
      push_cast at h_norm_lt
      nlinarith 
  rw [hk, h, mul_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, eq_comm] at h_norm
  obtain ⟨hc⟩ := (primeLattice_mem_iff x params).mp h_mem
  repeat rw [Real.norm_eq_abs, sq_abs] at h_norm
  rw [hc.hx0, hc.hx1, hc.hx2, hc.hx3] at h_norm
  use hc.a, hc.b, hc.c, hc.d
  exact_mod_cast h_norm
  
theorem isSumFourSquares {n : ℕ} : IsSumFourSquares n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < 2
    · exact isSumFourSquares_trivial hn
    by_cases hp : Nat.Prime n
    · exact isSumFourSquares_prime hp
    obtain ⟨p, h_prime, h_div⟩ := Nat.exists_prime_and_dvd (n:=n) (by grind)
    rw [←Nat.div_mul_cancel h_div]
    have h1_lt_p : 1 < p := And.left (Nat.prime_def.mp h_prime)
    have h : n / p < n := Nat.div_lt_self (by grind) (h1_lt_p)
    exact isSumFourSquares_mul (ih (n / p) h) (isSumFourSquares_prime h_prime)

