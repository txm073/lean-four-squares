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
  simp [e2, e3, hp] at e0 e1
  intro i
  fin_cases i
  all_goals grind

noncomputable def primeVectors_basis (params : LatticeParameters)
    : Module.Basis (Fin 4) ℝ E :=
  basisOfLinearIndependentOfCardEqFinrank
  (primeVectors_linear_independent params)
  (by simp only [Fintype.card_fin, finrank_euclideanSpace])

noncomputable def primeLattice_basis (params : LatticeParameters) 
    : Module.Basis (Fin 4) ℤ E (primeLattice params) :=  sorry

def primeBasisMatrix (params : LatticeParameters)
    : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => primeVectors params j i

def primeLattice (params : LatticeParameters) : Submodule ℤ E :=
  Submodule.span ℤ (Set.range (primeVectors params))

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




lemma primeLattice_covolume (params : LatticeParameters) 
    : ZLattice.covolume (primeLattice params) = params.p ^ 2 := by sorry
  --rw [ZLattice.covolume_eq_det_mul_measureReal (L := primeLattice params) (b := primeLattice_basis params) (b₀ := primeVectors_basis params)]
    --#check ZLattice.covolume_eq_det_mul_measureReal
    --    let b := primeBasisMatrix params
    --rw [ZLattice.covolume_eq_det (primeLattice params) (primeVectors_basis params)]
      

lemma primeLattice_exists_nonzero_mem_ball (params : LatticeParameters) 
    : ∃ x ∈ primeLattice params, x ≠ 0 ∧ ‖x‖ ^ 2 < 2 * params.p := by sorry 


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
  obtain ⟨x, h_mem, h_gt, h_t⟩ := primeLattice_exists_nonzero_mem_ball params
  


  --let params : LatticeParameters := ⟨p, u.val, v.val, hp, (by simpa using huv)⟩ 
  
  --obtain ⟨x, hx⟩ :=  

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

