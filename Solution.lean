/-
Copyright 2026 Hong Haomiao (dumbjack).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic

@[expose] public section

open scoped Matrix ComplexOrder

namespace OpenQuantumProblem18

variable {n m : Type*}

/-- A density matrix is a positive semidefinite complex matrix with trace `1`. -/
def IsDensityMatrix {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The partial transpose $X^{T_2}$ on the second factor, defined by
$(A \otimes B)^{T_2} = A \otimes B^\intercal$ on simple tensors and extended linearly. -/
def partialTranspose (X : Matrix (n × m) (n × m) ℂ) : Matrix (n × m) (n × m) ℂ :=
  fun i j => X (i.1, j.2) (j.1, i.2)

section Helpers

open Matrix

private abbrev Q2 := Fin 2 × Fin 2
private abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ
private abbrev M4 := Matrix Q2 Q2 ℂ

private def kron (A B : M2) : M4 :=
  fun i j => A i.1 j.1 * B i.2 j.2

private lemma kron_mul (A₁ B₁ A₂ B₂ : M2) :
    kron A₁ B₁ * kron A₂ B₂ = kron (A₁ * A₂) (B₁ * B₂) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.mul_apply, kron, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

private lemma kron_conjTranspose (A B : M2) :
    (kron A B)ᴴ = kron Aᴴ Bᴴ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [kron, Matrix.conjTranspose_apply]

private lemma kron_one : kron 1 1 = 1 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> simp [kron]

private lemma partialTranspose_partialTranspose (X : M4) :
    partialTranspose (partialTranspose X) = X := by
  ext i j
  simp [partialTranspose]

private lemma partialTranspose_add (X Y : M4) :
    partialTranspose (X + Y) = partialTranspose X + partialTranspose Y := by
  ext i j
  simp [partialTranspose]

private lemma partialTranspose_sub (X Y : M4) :
    partialTranspose (X - Y) = partialTranspose X - partialTranspose Y := by
  ext i j
  simp [partialTranspose]

private lemma partialTranspose_smul (c : ℂ) (X : M4) :
    partialTranspose (c • X) = c • partialTranspose X := by
  ext i j
  simp [partialTranspose]

private lemma partialTranspose_one : partialTranspose (1 : M4) = 1 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> simp [partialTranspose]

private lemma partialTranspose_sum {ι : Type*} (s : Finset ι) (f : ι → M4) :
    partialTranspose (∑ i ∈ s, f i) = ∑ i ∈ s, partialTranspose (f i) := by
  ext a b
  simp [partialTranspose]

private lemma isHermitian_partialTranspose {X : M4} (hX : X.IsHermitian) :
    (partialTranspose X).IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by
    simpa [partialTranspose] using hX.apply (i.1, j.2) (j.1, i.2)

private lemma partialTranspose_kron (A B : M2) :
    partialTranspose (kron A B) = kron A Bᵀ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [partialTranspose, kron]

private lemma partialTranspose_conj_kron (A B : M2) (X : M4) :
    partialTranspose (kron A B * X * (kron A B)ᴴ) =
      kron A (B.map star) * partialTranspose X * (kron A (B.map star))ᴴ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [partialTranspose, Matrix.mul_apply, kron, Matrix.conjTranspose_apply,
    Matrix.map_apply, Fintype.sum_prod_type, Fin.sum_univ_two, star_mul', star_star]
  ring

private lemma quad_hermitian_im {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ} (hM : M.IsHermitian)
    (v : ι → ℂ) : (star v ⬝ᵥ M.mulVec v).im = 0 := by
  have hconj : star (star v ⬝ᵥ M.mulVec v) = star v ⬝ᵥ M.mulVec v := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij : star (M j i) = M i j := by
      simpa [Matrix.conjTranspose_apply] using hM.apply i j
    rw [hij]
    ring
  have him := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

private lemma posSemidef_iff_re {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ} :
    M.PosSemidef ↔ M.IsHermitian ∧ ∀ v : ι → ℂ, 0 ≤ (star v ⬝ᵥ M.mulVec v).re := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨hH, hq⟩
    exact ⟨hH, fun v => (Complex.le_def.mp (hq v)).1⟩
  · rintro ⟨hH, hq⟩
    refine ⟨hH, fun v => Complex.le_def.mpr ⟨hq v, by simp [quad_hermitian_im hH v]⟩⟩

private lemma vecMulVec_posSemidef {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    (Matrix.vecMulVec v (star v)).PosSemidef := by
  rw [posSemidef_iff_re]
  refine ⟨by ext i j; simp [Matrix.vecMulVec_apply, Matrix.conjTranspose_apply, mul_comm], fun w => ?_⟩
  have h : star w ⬝ᵥ (Matrix.vecMulVec v (star v)).mulVec w =
      star (star v ⬝ᵥ w) * (star v ⬝ᵥ w) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply, star_sum,
      star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

private lemma quad_partialTranspose_prod (σ : M4) (a b : Fin 2 → ℂ) :
    star (fun p : Q2 => a p.1 * b p.2) ⬝ᵥ
      (partialTranspose σ).mulVec (fun p : Q2 => a p.1 * b p.2) =
    star (fun p : Q2 => a p.1 * star (b p.2)) ⬝ᵥ
      σ.mulVec (fun p : Q2 => a p.1 * star (b p.2)) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, partialTranspose,
    Fintype.sum_prod_type, Fin.sum_univ_two, star_mul', star_star]
  ring

private lemma quad_partialTranspose_prod_nonneg {σ : M4} (hσ : σ.PosSemidef) (a b : Fin 2 → ℂ) :
    0 ≤ star (fun p : Q2 => a p.1 * b p.2) ⬝ᵥ
      (partialTranspose σ).mulVec (fun p : Q2 => a p.1 * b p.2) := by
  rw [quad_partialTranspose_prod]
  exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hσ).2 _

private lemma complex_exists_sq (z : ℂ) : ∃ w : ℂ, w * w = z := by
  let r := ‖z‖
  have hr : 0 ≤ r := norm_nonneg z
  have hre : |z.re| ≤ r := Complex.abs_re_le_norm z
  have h1 : 0 ≤ (r + z.re) / 2 := by linarith [(abs_le.mp hre).1]
  have h2 : 0 ≤ (r - z.re) / 2 := by linarith [(abs_le.mp hre).2]
  let u := Real.sqrt ((r + z.re) / 2)
  let v := Real.sqrt ((r - z.re) / 2)
  have hu : u ^ 2 = (r + z.re) / 2 := Real.sq_sqrt h1
  have hv : v ^ 2 = (r - z.re) / 2 := Real.sq_sqrt h2
  have huv : (2 * u * v) ^ 2 = z.im ^ 2 := by
    have hr2 : r ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    calc (2 * u * v) ^ 2 = 4 * u ^ 2 * v ^ 2 := by ring
      _ = 4 * ((r + z.re) / 2) * ((r - z.re) / 2) := by rw [hu, hv]
      _ = r ^ 2 - z.re ^ 2 := by ring
      _ = z.im ^ 2 := by linarith
  have huv_nonneg : 0 ≤ 2 * u * v := by positivity
  by_cases him : 0 ≤ z.im
  · refine ⟨⟨u, v⟩, ?_⟩
    apply Complex.ext
    · simp only [Complex.mul_re]; linarith [hu, hv]
    · simp only [Complex.mul_im]
      have : 2 * u * v = z.im := by nlinarith
      linarith
  · refine ⟨⟨u, -v⟩, ?_⟩
    apply Complex.ext
    · simp only [Complex.mul_re]; linarith [hu, hv]
    · simp only [Complex.mul_im]
      have : 2 * u * v = -z.im := by nlinarith
      linarith

private lemma exists_nonzero_quadratic_root (A B C : ℂ) :
    ∃ c₀ c₁ : ℂ, (c₀ ≠ 0 ∨ c₁ ≠ 0) ∧ A * c₀ ^ 2 + B * c₀ * c₁ + C * c₁ ^ 2 = 0 := by
  by_cases hA : A = 0
  · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
    simp [hA]
  · obtain ⟨d, hd⟩ := complex_exists_sq (B ^ 2 - 4 * A * C)
    refine ⟨(-B + d) / (2 * A), 1, Or.inr one_ne_zero, ?_⟩
    have h2A : (2 : ℂ) * A ≠ 0 := mul_ne_zero two_ne_zero hA
    field_simp [h2A]
    linear_combination hd

private lemma exists_prod_of_det_zero (w : Q2 → ℂ)
    (hw : w (0, 0) * w (1, 1) - w (0, 1) * w (1, 0) = 0) :
    ∃ a b : Fin 2 → ℂ, ∀ p : Q2, w p = a p.1 * b p.2 := by
  have hdet : w (0, 0) * w (1, 1) = w (0, 1) * w (1, 0) := sub_eq_zero.mp hw
  by_cases h00 : w (0, 0) ≠ 0
  · refine ⟨![w (0, 0), w (1, 0)], ![1, w (0, 1) / w (0, 0)], fun ⟨i, j⟩ => ?_⟩
    fin_cases i <;> fin_cases j <;> simp
    · field_simp [h00]
    · field_simp [h00]; linear_combination hdet
  · push Not at h00
    by_cases h01 : w (0, 1) ≠ 0
    · have h10 : w (1, 0) = 0 := by
        have : w (0, 1) * w (1, 0) = 0 := by rw [← hdet, h00, zero_mul]
        exact (mul_eq_zero.mp this).resolve_left h01
      refine ⟨![w (0, 1), w (1, 1)], ![0, 1], fun ⟨i, j⟩ => ?_⟩
      fin_cases i <;> fin_cases j <;> simp [h00, h10]
    · push Not at h01
      refine ⟨![0, 1], ![w (1, 0), w (1, 1)], fun ⟨i, j⟩ => ?_⟩
      fin_cases i <;> fin_cases j <;> simp [h00, h01]

private lemma at_most_one_neg_eigenvalue {σ : M4} (hσ : σ.PosSemidef)
    {k₀ k₁ : Q2}
    (hk₀ : (isHermitian_partialTranspose hσ.isHermitian).eigenvalues k₀ < 0)
    (hk₁ : (isHermitian_partialTranspose hσ.isHermitian).eigenvalues k₁ < 0) :
    k₀ = k₁ := by
  by_contra hne
  set hX := isHermitian_partialTranspose hσ.isHermitian
  set v₀ : Q2 → ℂ := ⇑(hX.eigenvectorBasis k₀)
  set v₁ : Q2 → ℂ := ⇑(hX.eigenvectorBasis k₁)
  let A : ℂ := v₀ (0, 0) * v₀ (1, 1) - v₀ (0, 1) * v₀ (1, 0)
  let B : ℂ := v₀ (0, 0) * v₁ (1, 1) + v₁ (0, 0) * v₀ (1, 1) -
               v₀ (0, 1) * v₁ (1, 0) - v₁ (0, 1) * v₀ (1, 0)
  let C : ℂ := v₁ (0, 0) * v₁ (1, 1) - v₁ (0, 1) * v₁ (1, 0)
  obtain ⟨c₀, c₁, hc_ne, hquad⟩ := exists_nonzero_quadratic_root A B C
  let w : Q2 → ℂ := c₀ • v₀ + c₁ • v₁
  have hw_det : w (0, 0) * w (1, 1) - w (0, 1) * w (1, 0) = 0 := by
    change (c₀ * v₀ (0, 0) + c₁ * v₁ (0, 0)) * (c₀ * v₀ (1, 1) + c₁ * v₁ (1, 1)) -
           (c₀ * v₀ (0, 1) + c₁ * v₁ (0, 1)) * (c₀ * v₀ (1, 0) + c₁ * v₁ (1, 0)) = 0
    linear_combination hquad
  obtain ⟨a, b, hab⟩ := exists_prod_of_det_zero w hw_det
  have hnonneg : 0 ≤ star w ⬝ᵥ (partialTranspose σ).mulVec w := by
    have : w = fun p : Q2 => a p.1 * b p.2 := funext hab
    rw [this]
    exact quad_partialTranspose_prod_nonneg hσ a b
  have hv₀_eig : (partialTranspose σ).mulVec v₀ = (hX.eigenvalues k₀ : ℂ) • v₀ :=
    hX.mulVec_eigenvectorBasis k₀
  have hv₁_eig : (partialTranspose σ).mulVec v₁ = (hX.eigenvalues k₁ : ℂ) • v₁ :=
    hX.mulVec_eigenvectorBasis k₁
  have h00 : star v₀ ⬝ᵥ v₀ = 1 := by
    have h : inner ℂ (hX.eigenvectorBasis k₀) (hX.eigenvectorBasis k₀) = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hX.eigenvectorBasis.orthonormal.1 k₀]
      simp
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa [dotProduct, mul_comm] using h
  have h11 : star v₁ ⬝ᵥ v₁ = 1 := by
    have h : inner ℂ (hX.eigenvectorBasis k₁) (hX.eigenvectorBasis k₁) = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hX.eigenvectorBasis.orthonormal.1 k₁]
      simp
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa [dotProduct, mul_comm] using h
  have h01 : star v₀ ⬝ᵥ v₁ = 0 := by
    have h := hX.eigenvectorBasis.orthonormal.2 hne
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using h
  have h10 : star v₁ ⬝ᵥ v₀ = 0 := by
    have h := hX.eigenvectorBasis.orthonormal.2 (Ne.symm hne)
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using h
  have hval : star w ⬝ᵥ (partialTranspose σ).mulVec w =
      ((‖c₀‖ ^ 2 * hX.eigenvalues k₀ + ‖c₁‖ ^ 2 * hX.eigenvalues k₁ : ℝ) : ℂ) := by
    have hXw : (partialTranspose σ).mulVec w =
        (c₀ * (hX.eigenvalues k₀ : ℂ)) • v₀ + (c₁ * (hX.eigenvalues k₁ : ℂ)) • v₁ := by
      simp only [w, Matrix.mulVec_add, Matrix.mulVec_smul, hv₀_eig, hv₁_eig, smul_smul]
    rw [hXw]
    simp only [w, star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, h00, h11, h01, h10, mul_one, mul_zero, add_zero, zero_add, smul_eq_mul]
    push_cast
    have hc₀ : star c₀ * c₀ = (‖c₀‖ : ℂ) ^ 2 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; rfl
    have hc₁ : star c₁ * c₁ = (‖c₁‖ : ℂ) ^ 2 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; rfl
    linear_combination (hX.eigenvalues k₀ : ℂ) * hc₀ + (hX.eigenvalues k₁ : ℂ) * hc₁
  rw [hval, Complex.zero_le_real] at hnonneg
  have hneg : ‖c₀‖ ^ 2 * hX.eigenvalues k₀ + ‖c₁‖ ^ 2 * hX.eigenvalues k₁ < 0 := by
    rcases hc_ne with hc₀ | hc₁
    · have h1 : 0 < ‖c₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc₀)
      have h2 : 0 ≤ ‖c₁‖ ^ 2 := sq_nonneg _
      nlinarith
    · have h1 : 0 ≤ ‖c₀‖ ^ 2 := sq_nonneg _
      have h2 : 0 < ‖c₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc₁)
      nlinarith
  linarith

private lemma one_sub_pt_rankOne_posSemidef (ψ : Q2 → ℂ) (hψ : ∑ p : Q2, ‖ψ p‖ ^ 2 = 1) :
    (1 - partialTranspose (Matrix.vecMulVec ψ (star ψ))).PosSemidef := by
  have hH : (1 - partialTranspose (Matrix.vecMulVec ψ (star ψ))).IsHermitian := by
    refine Matrix.IsHermitian.sub Matrix.isHermitian_one ?_
    apply isHermitian_partialTranspose
    ext i j
    simp [Matrix.vecMulVec_apply, Matrix.conjTranspose_apply, mul_comm]
  rw [posSemidef_iff_re]
  refine ⟨hH, fun v => ?_⟩
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re, sub_nonneg]
  have hnorm_v : (star v ⬝ᵥ v).re = ∑ p : Q2, ‖v p‖ ^ 2 := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hnorm_v]
  have hle_norm : (star v ⬝ᵥ (partialTranspose (Matrix.vecMulVec ψ (star ψ))).mulVec v).re ≤
      ‖star v ⬝ᵥ (partialTranspose (Matrix.vecMulVec ψ (star ψ))).mulVec v‖ :=
    Complex.re_le_norm _
  refine hle_norm.trans ?_
  let A : Fin 2 → Fin 2 → ℂ := fun j l => ∑ i : Fin 2, star (v (i, j)) * ψ (i, l)
  let B : Fin 2 → Fin 2 → ℂ := fun j l => ∑ k : Fin 2, star (ψ (k, j)) * v (k, l)
  have hsum_eq : star v ⬝ᵥ (partialTranspose (Matrix.vecMulVec ψ (star ψ))).mulVec v =
      ∑ j : Fin 2, ∑ l : Fin 2, A j l * B j l := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, partialTranspose,
      Matrix.vecMulVec_apply, A, B, Fintype.sum_prod_type, Fin.sum_univ_two]
    ring
  rw [hsum_eq]
  have hA_sq : ∀ j l, ‖A j l‖ ^ 2 ≤ (∑ i : Fin 2, ‖v (i, j)‖ ^ 2) * (∑ i : Fin 2, ‖ψ (i, l)‖ ^ 2) := by
    intro j l
    have h1 : ‖A j l‖ ≤ ∑ i : Fin 2, ‖v (i, j)‖ * ‖ψ (i, l)‖ := by
      calc ‖A j l‖ ≤ ∑ i : Fin 2, ‖star (v (i, j)) * ψ (i, l)‖ := norm_sum_le _ _
        _ = ∑ i : Fin 2, ‖v (i, j)‖ * ‖ψ (i, l)‖ := by simp
    have h2 : (∑ i : Fin 2, ‖v (i, j)‖ * ‖ψ (i, l)‖) ^ 2 ≤
        (∑ i : Fin 2, ‖v (i, j)‖ ^ 2) * (∑ i : Fin 2, ‖ψ (i, l)‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    nlinarith [norm_nonneg (A j l)]
  have hB_sq : ∀ j l, ‖B j l‖ ^ 2 ≤ (∑ k : Fin 2, ‖ψ (k, j)‖ ^ 2) * (∑ k : Fin 2, ‖v (k, l)‖ ^ 2) := by
    intro j l
    have h1 : ‖B j l‖ ≤ ∑ k : Fin 2, ‖ψ (k, j)‖ * ‖v (k, l)‖ := by
      calc ‖B j l‖ ≤ ∑ k : Fin 2, ‖star (ψ (k, j)) * v (k, l)‖ := norm_sum_le _ _
        _ = ∑ k : Fin 2, ‖ψ (k, j)‖ * ‖v (k, l)‖ := by simp
    have h2 : (∑ k : Fin 2, ‖ψ (k, j)‖ * ‖v (k, l)‖) ^ 2 ≤
        (∑ k : Fin 2, ‖ψ (k, j)‖ ^ 2) * (∑ k : Fin 2, ‖v (k, l)‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    nlinarith [norm_nonneg (B j l)]
  have hAB : ∀ j l, ‖A j l‖ * ‖B j l‖ ≤ (‖A j l‖ ^ 2 + ‖B j l‖ ^ 2) / 2 := fun j l => by
    nlinarith [sq_nonneg (‖A j l‖ - ‖B j l‖)]
  calc ‖∑ j : Fin 2, ∑ l : Fin 2, A j l * B j l‖
      ≤ ∑ j : Fin 2, ∑ l : Fin 2, ‖A j l * B j l‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ = ∑ j : Fin 2, ∑ l : Fin 2, ‖A j l‖ * ‖B j l‖ := by simp
    _ ≤ ∑ j : Fin 2, ∑ l : Fin 2, (‖A j l‖ ^ 2 + ‖B j l‖ ^ 2) / 2 :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => hAB j l
    _ ≤ ∑ j : Fin 2, ∑ l : Fin 2,
          ((∑ i : Fin 2, ‖v (i, j)‖ ^ 2) * (∑ i : Fin 2, ‖ψ (i, l)‖ ^ 2) +
           (∑ k : Fin 2, ‖ψ (k, j)‖ ^ 2) * (∑ k : Fin 2, ‖v (k, l)‖ ^ 2)) / 2 :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => by
          linarith [hA_sq j l, hB_sq j l]
    _ = (∑ p : Q2, ‖v p‖ ^ 2) * (∑ p : Q2, ‖ψ p‖ ^ 2) := by
        simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
        ring
    _ = ∑ p : Q2, ‖v p‖ ^ 2 := by rw [hψ, mul_one]

/-! ### Part 4: Ishizaka's Equations (10)–(27) from the Bell-diagonal normal form -/

private noncomputable def invSqrt2 : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

private lemma invSqrt2_sq : invSqrt2 * invSqrt2 = (1 / 2 : ℂ) := by
  simp only [invSqrt2]
  norm_cast
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma star_invSqrt2 : star invSqrt2 = invSqrt2 := by
  simp [invSqrt2]

/-- Standard Bell basis ordered as `{|ψ⁻⟩, |ψ⁺⟩, |φ⁻⟩, |φ⁺⟩}`. -/
private noncomputable def bell : Fin 4 → Q2 → ℂ
  | 0 => fun p => match p with | (0, 1) => invSqrt2 | (1, 0) => -invSqrt2 | _ => 0
  | 1 => fun p => match p with | (0, 1) => invSqrt2 | (1, 0) => invSqrt2 | _ => 0
  | 2 => fun p => match p with | (0, 0) => invSqrt2 | (1, 1) => -invSqrt2 | _ => 0
  | 3 => fun p => match p with | (0, 0) => invSqrt2 | (1, 1) => invSqrt2 | _ => 0

private noncomputable def bellProj (i : Fin 4) : M4 :=
  Matrix.vecMulVec (bell i) (star (bell i))

private def swapOp : M4 :=
  fun i j => if i.1 = j.2 ∧ i.2 = j.1 then 1 else 0

private lemma bellProj_sum_eq_one :
    bellProj 0 + bellProj 1 + bellProj 2 + bellProj 3 = 1 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [bellProj, bell, Matrix.vecMulVec_apply, star_invSqrt2] <;>
    linear_combination 2 * invSqrt2_sq

private lemma partialTranspose_bellProj_0 :
    partialTranspose (bellProj 0) =
      (1 / 2 : ℂ) • (bellProj 0 + bellProj 1 + bellProj 2 - bellProj 3) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [partialTranspose, bellProj, bell, Matrix.vecMulVec_apply, star_invSqrt2] <;> ring

private lemma partialTranspose_bellProj_1 :
    partialTranspose (bellProj 1) =
      (1 / 2 : ℂ) • (bellProj 0 + bellProj 1 - bellProj 2 + bellProj 3) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [partialTranspose, bellProj, bell, Matrix.vecMulVec_apply, star_invSqrt2] <;> ring

private lemma partialTranspose_bellProj_2 :
    partialTranspose (bellProj 2) =
      (1 / 2 : ℂ) • (bellProj 0 - bellProj 1 + bellProj 2 + bellProj 3) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [partialTranspose, bellProj, bell, Matrix.vecMulVec_apply, star_invSqrt2] <;> ring

private lemma partialTranspose_bellProj_3 :
    partialTranspose (bellProj 3) = (1 / 2 : ℂ) • swapOp := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [partialTranspose, bellProj, bell, swapOp, Matrix.vecMulVec_apply, star_invSqrt2] <;>
    simpa [one_div] using invSqrt2_sq

private def tildeM (A : M2) : M2 :=
  !![star (A 1 1), -star (A 1 0); -star (A 0 1), star (A 0 0)]

private lemma conjTranspose_mul_tildeM {A : M2} (hA : A.det = 1) :
    Aᴴ * tildeM A = 1 := by
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hA
  have hdet' : (starRingEnd ℂ) (A 0 0) * (starRingEnd ℂ) (A 1 1) -
      (starRingEnd ℂ) (A 0 1) * (starRingEnd ℂ) (A 1 0) = 1 := by
    have := congrArg (starRingEnd ℂ) hdet
    simpa using this
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, tildeM, Fin.sum_univ_two]
  · linear_combination hdet'
  · ring
  · ring
  · linear_combination hdet'

private lemma tildeM_conjTranspose_mul {A : M2} (hA : A.det = 1) :
    (tildeM A)ᴴ * A = 1 := by
  have h := congrArg Matrix.conjTranspose (conjTranspose_mul_tildeM hA)
  simpa [Matrix.conjTranspose_mul] using h

private lemma mul_tildeM_conjTranspose {A : M2} (hA : A.det = 1) :
    A * (tildeM A)ᴴ = 1 := by
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hA
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, tildeM, Fin.sum_univ_two]
  · linear_combination hdet
  · ring
  · ring
  · linear_combination hdet

private lemma tildeM_det {A : M2} (hA : A.det = 1) :
    (tildeM A).det = 1 := by
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hA
  have hdet' : (starRingEnd ℂ) (A 0 0) * (starRingEnd ℂ) (A 1 1) -
      (starRingEnd ℂ) (A 0 1) * (starRingEnd ℂ) (A 1 0) = 1 := by
    have := congrArg (starRingEnd ℂ) hdet
    simpa using this
  simp only [Matrix.det_fin_two, tildeM, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Complex.star_def]
  linear_combination hdet'

private lemma kron_swapOp_conj (X Y : M2) :
    kron X Y * swapOp * (kron X Y)ᴴ = kron (X * Yᴴ) 1 * swapOp * (kron (X * Yᴴ) 1)ᴴ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.mul_apply, kron, swapOp, Matrix.conjTranspose_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> simp <;> ring

private lemma trace_CC_star_ge_two {H₁ H₂ : M2}
    (hH₁ : H₁.PosDef) (hH₂ : H₂.PosDef) (hd₁ : H₁.det = 1) (hd₂ : H₂.det = 1) :
    2 ≤ ((H₁ * H₂) * (H₁ * H₂).map star).trace.re := by
  -- Ishizaka (2004), Footnote [16]
  have hHerm₁ := hH₁.isHermitian
  have hHerm₂ := hH₂.isHermitian
  have ha₁_im : (H₁ 0 0).im = 0 := by
    have := congrArg Complex.im (hHerm₁.apply 0 0); simp at this; linarith
  have hd₁_im : (H₁ 1 1).im = 0 := by
    have := congrArg Complex.im (hHerm₁.apply 1 1); simp at this; linarith
  have ha₂_im : (H₂ 0 0).im = 0 := by
    have := congrArg Complex.im (hHerm₂.apply 0 0); simp at this; linarith
  have hd₂_im : (H₂ 1 1).im = 0 := by
    have := congrArg Complex.im (hHerm₂.apply 1 1); simp at this; linarith
  have h10_1 : H₁ 1 0 = star (H₁ 0 1) := by simpa [Matrix.conjTranspose_apply] using (hHerm₁.apply 1 0).symm
  have h10_2 : H₂ 1 0 = star (H₂ 0 1) := by simpa [Matrix.conjTranspose_apply] using (hHerm₂.apply 1 0).symm
  set a₁ := (H₁ 0 0).re
  set d₁ := (H₁ 1 1).re
  set b₁ := (H₁ 0 1).re
  set c₁ := (H₁ 0 1).im
  set a₂ := (H₂ 0 0).re
  set d₂ := (H₂ 1 1).re
  set b₂ := (H₂ 0 1).re
  set c₂ := (H₂ 0 1).im
  have ha₁_pos : 0 < a₁ := by
    have h := (Matrix.posDef_iff_dotProduct_mulVec.mp hH₁).2 (x := ![1, 0]) (by intro h; have := congrFun h 0; simp at this)
    have hre := (Complex.lt_def.mp h).1
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two, a₁] using hre
  have hd₁_pos : 0 < d₁ := by
    have h := (Matrix.posDef_iff_dotProduct_mulVec.mp hH₁).2 (x := ![0, 1]) (by intro h; have := congrFun h 1; simp at this)
    have hre := (Complex.lt_def.mp h).1
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two, d₁] using hre
  have ha₂_pos : 0 < a₂ := by
    have h := (Matrix.posDef_iff_dotProduct_mulVec.mp hH₂).2 (x := ![1, 0]) (by intro h; have := congrFun h 0; simp at this)
    have hre := (Complex.lt_def.mp h).1
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two, a₂] using hre
  have hd₂_pos : 0 < d₂ := by
    have h := (Matrix.posDef_iff_dotProduct_mulVec.mp hH₂).2 (x := ![0, 1]) (by intro h; have := congrFun h 1; simp at this)
    have hre := (Complex.lt_def.mp h).1
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two, d₂] using hre
  have hdet₁ : a₁ * d₁ - b₁ ^ 2 - c₁ ^ 2 = 1 := by
    have := congrArg Complex.re hd₁
    simp only [Matrix.det_fin_two, h10_1, Complex.sub_re, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im, ha₁_im, hd₁_im, Complex.one_re] at this
    linarith
  have hdet₂ : a₂ * d₂ - b₂ ^ 2 - c₂ ^ 2 = 1 := by
    have := congrArg Complex.re hd₂
    simp only [Matrix.det_fin_two, h10_2, Complex.sub_re, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im, ha₂_im, hd₂_im, Complex.one_re] at this
    linarith
  have htr : ((H₁ * H₂) * (H₁ * H₂).map star).trace.re =
      2 + ((a₁ * a₂ - d₁ * d₂) ^ 2 + 4 * (a₁ * b₂ + d₂ * b₁) * (a₂ * b₁ + d₁ * b₂)) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_two,
      h10_1, h10_2, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.add_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, ha₁_im, hd₁_im, ha₂_im, hd₂_im]
    linear_combination 2 * (a₁ * d₁ - b₁ ^ 2 - c₁ ^ 2) * hdet₂ + 2 * hdet₁
  rw [htr]
  have hr₁ : 0 < Real.sqrt (a₁ * d₁) := Real.sqrt_pos.mpr (mul_pos ha₁_pos hd₁_pos)
  have hr₂ : 0 < Real.sqrt (a₂ * d₂) := Real.sqrt_pos.mpr (mul_pos ha₂_pos hd₂_pos)
  set p := Real.sqrt (a₁ * a₂)
  set q := Real.sqrt (d₁ * d₂)
  set r₁ := Real.sqrt (a₁ * d₁)
  set r₂ := Real.sqrt (a₂ * d₂)
  set x₁ := b₁ / r₁
  set x₂ := b₂ / r₂
  have hp2 : p ^ 2 = a₁ * a₂ := Real.sq_sqrt (le_of_lt (mul_pos ha₁_pos ha₂_pos))
  have hq2 : q ^ 2 = d₁ * d₂ := Real.sq_sqrt (le_of_lt (mul_pos hd₁_pos hd₂_pos))
  have hr₁2 : r₁ ^ 2 = a₁ * d₁ := Real.sq_sqrt (le_of_lt (mul_pos ha₁_pos hd₁_pos))
  have hr₂2 : r₂ ^ 2 = a₂ * d₂ := Real.sq_sqrt (le_of_lt (mul_pos ha₂_pos hd₂_pos))
  have hpq : p * q = r₁ * r₂ := by
    have h1 : (p * q) ^ 2 = (r₁ * r₂) ^ 2 := by
      calc (p * q) ^ 2 = p ^ 2 * q ^ 2 := by ring
        _ = (a₁ * a₂) * (d₁ * d₂) := by rw [hp2, hq2]
        _ = (a₁ * d₁) * (a₂ * d₂) := by ring
        _ = r₁ ^ 2 * r₂ ^ 2 := by rw [hr₁2, hr₂2]
        _ = (r₁ * r₂) ^ 2 := by ring
    have hp0 : 0 ≤ p * q := by positivity
    have hr0 : 0 ≤ r₁ * r₂ := by positivity
    nlinarith
  have hx₁_sq : x₁ ^ 2 ≤ 1 := by
    rw [div_pow, div_le_one (by positivity), hr₁2]
    nlinarith [sq_nonneg c₁]
  have hx₂_sq : x₂ ^ 2 ≤ 1 := by
    rw [div_pow, div_le_one (by positivity), hr₂2]
    nlinarith [sq_nonneg c₂]
  have hxdiff : (x₁ - x₂) ^ 2 ≤ 4 := by
    nlinarith [sq_nonneg (x₁ + x₂)]
  have hb₁ : b₁ = r₁ * x₁ := by simp only [x₁]; field_simp [ne_of_gt hr₁]
  have hb₂ : b₂ = r₂ * x₂ := by simp only [x₂]; field_simp [ne_of_gt hr₂]
  have hdecomp : (a₁ * a₂ - d₁ * d₂) ^ 2 + 4 * (a₁ * b₂ + d₂ * b₁) * (a₂ * b₁ + d₁ * b₂) =
      (p ^ 2 - q ^ 2) ^ 2 + p * q * (p + q) ^ 2 * (x₁ + x₂) ^ 2 -
        p * q * (p - q) ^ 2 * (x₁ - x₂) ^ 2 := by
    rw [hb₁, hb₂]
    calc (a₁ * a₂ - d₁ * d₂) ^ 2 + 4 * (a₁ * (r₂ * x₂) + d₂ * (r₁ * x₁)) * (a₂ * (r₁ * x₁) + d₁ * (r₂ * x₂))
        = (a₁ * a₂ - d₁ * d₂) ^ 2 + 4 * (a₁ * a₂ + d₁ * d₂) * (r₁ * r₂) * x₁ * x₂ +
          4 * ((a₁ * d₁) * r₂ ^ 2 * x₂ ^ 2 + (a₂ * d₂) * r₁ ^ 2 * x₁ ^ 2) := by ring
      _ = (p ^ 2 - q ^ 2) ^ 2 + 4 * (p ^ 2 + q ^ 2) * (p * q) * x₁ * x₂ +
          4 * (r₁ ^ 2 * r₂ ^ 2 * x₂ ^ 2 + r₂ ^ 2 * r₁ ^ 2 * x₁ ^ 2) := by
            rw [hp2, hq2, hr₁2, hr₂2, hpq]
      _ = (p ^ 2 - q ^ 2) ^ 2 + 4 * (p ^ 2 + q ^ 2) * (p * q) * x₁ * x₂ +
          4 * (p * q) ^ 2 * (x₁ ^ 2 + x₂ ^ 2) := by
            have : r₁ ^ 2 * r₂ ^ 2 = (p * q) ^ 2 := by rw [hpq]; ring
            linear_combination 4 * (x₁ ^ 2 + x₂ ^ 2) * this
      _ = (p ^ 2 - q ^ 2) ^ 2 + p * q * (p + q) ^ 2 * (x₁ + x₂) ^ 2 -
          p * q * (p - q) ^ 2 * (x₁ - x₂) ^ 2 := by ring
  rw [hdecomp]
  have hpq_nonneg : 0 ≤ p * q := by positivity
  have hterm1 : 0 ≤ p * q * (p + q) ^ 2 * (x₁ + x₂) ^ 2 := by positivity
  have hterm2 : p * q * (p - q) ^ 2 * (x₁ - x₂) ^ 2 ≤ 4 * p * q * (p - q) ^ 2 := by
    have hnn : 0 ≤ p * q * (p - q) ^ 2 := by positivity
    calc p * q * (p - q) ^ 2 * (x₁ - x₂) ^ 2
        ≤ p * q * (p - q) ^ 2 * 4 := mul_le_mul_of_nonneg_left hxdiff hnn
      _ = 4 * p * q * (p - q) ^ 2 := by ring
  have hterm3 : (p ^ 2 - q ^ 2) ^ 2 - 4 * p * q * (p - q) ^ 2 = ((p - q) ^ 2) ^ 2 := by ring
  have hterm4 : 0 ≤ ((p - q) ^ 2) ^ 2 := sq_nonneg _
  linarith only [hterm1, hterm2, hterm3, hterm4]

private lemma kron_posDef_det_one_add_swapOp_posSemidef {K : M2}
    (hK : K.PosDef) (hdet : K.det = 1) :
    (kron K 1 + swapOp).PosSemidef := by
  -- Diagonalize K = U * diag(t, 1/t) * Uᴴ, conjugate by U ⊗ U (which commutes with swapOp)!
  have hH := hK.isHermitian
  let U : M2 := hH.eigenvectorUnitary
  have hU_mul : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hU_mul' : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hK_eq : K = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
      hH.spectral_theorem
  set t₀ : ℝ := hH.eigenvalues 0
  set t₁ : ℝ := hH.eigenvalues 1
  have ht₀ : 0 < t₀ := hK.eigenvalues_pos 0
  have ht₁ : 0 < t₁ := hK.eigenvalues_pos 1
  have ht_prod : t₀ * t₁ = 1 := by
    have hdet' : (Matrix.diagonal (fun i : Fin 2 => (hH.eigenvalues i : ℂ))).det = 1 := by
      have h1 : K.det = (U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ).det :=
        congrArg Matrix.det hK_eq
      rw [hdet, Matrix.det_mul, Matrix.det_mul, mul_assoc, mul_comm (Matrix.diagonal _).det,
        ← mul_assoc, ← Matrix.det_mul, hU_mul, Matrix.det_one, one_mul] at h1
      exact h1.symm
    have hre := congrArg Complex.re hdet'
    simpa [Matrix.det_diagonal, Fin.prod_univ_two, t₀, t₁] using hre
  -- Show D := kron (diagonal (t₀, t₁)) 1 + swapOp is PosSemidef
  let D : M4 := kron (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))) 1 + swapOp
  have hD_psd : D.PosSemidef := by
    rw [posSemidef_iff_re]
    refine ⟨?_, fun v => ?_⟩
    · ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
        simp [D, kron, swapOp, Matrix.conjTranspose_apply]
    · have hquad : (star v ⬝ᵥ D.mulVec v).re =
          (t₀ + 1) * ‖v (0, 0)‖ ^ 2 + (t₁ + 1) * ‖v (1, 1)‖ ^ 2 +
          (t₀ * ‖v (0, 1)‖ ^ 2 + t₁ * ‖v (1, 0)‖ ^ 2 + 2 * (star (v (0, 1)) * v (1, 0)).re) := by
        simp only [D, dotProduct, Matrix.mulVec, Pi.star_apply, kron, swapOp, Matrix.add_apply,
          Matrix.diagonal_apply, Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
          Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.star_def,
          Complex.conj_re, Complex.conj_im, Complex.normSq_apply, ← Complex.normSq_eq_norm_sq,
          t₀, t₁]
        simp only [Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, and_self, and_false,
          false_and, zero_mul, add_zero, Complex.ofReal_re, Complex.ofReal_im,
          Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
        ring
      rw [hquad]
      have hmid : 0 ≤ t₀ * ‖v (0, 1)‖ ^ 2 + t₁ * ‖v (1, 0)‖ ^ 2 + 2 * (star (v (0, 1)) * v (1, 0)).re := by
        have hre : -(‖v (0, 1)‖ * ‖v (1, 0)‖) ≤ (star (v (0, 1)) * v (1, 0)).re := by
          have := neg_abs_le (star (v (0, 1)) * v (1, 0)).re
          have h2 : |(star (v (0, 1)) * v (1, 0)).re| ≤ ‖star (v (0, 1)) * v (1, 0)‖ :=
            Complex.abs_re_le_norm _
          simp only [norm_mul, norm_star] at h2
          linarith
        have hsq : 0 ≤ (Real.sqrt t₀ * ‖v (0, 1)‖ - Real.sqrt t₁ * ‖v (1, 0)‖) ^ 2 := sq_nonneg _
        have hst : Real.sqrt t₀ * Real.sqrt t₁ = 1 := by
          rw [← Real.sqrt_mul (le_of_lt ht₀), ht_prod, Real.sqrt_one]
        have hexp : (Real.sqrt t₀ * ‖v (0, 1)‖ - Real.sqrt t₁ * ‖v (1, 0)‖) ^ 2 =
            t₀ * ‖v (0, 1)‖ ^ 2 + t₁ * ‖v (1, 0)‖ ^ 2 - 2 * (‖v (0, 1)‖ * ‖v (1, 0)‖) := by
          calc (Real.sqrt t₀ * ‖v (0, 1)‖ - Real.sqrt t₁ * ‖v (1, 0)‖) ^ 2
              = (Real.sqrt t₀) ^ 2 * ‖v (0, 1)‖ ^ 2 + (Real.sqrt t₁) ^ 2 * ‖v (1, 0)‖ ^ 2 -
                2 * (Real.sqrt t₀ * Real.sqrt t₁) * (‖v (0, 1)‖ * ‖v (1, 0)‖) := by ring
            _ = t₀ * ‖v (0, 1)‖ ^ 2 + t₁ * ‖v (1, 0)‖ ^ 2 - 2 * (‖v (0, 1)‖ * ‖v (1, 0)‖) := by
                rw [Real.sq_sqrt (le_of_lt ht₀), Real.sq_sqrt (le_of_lt ht₁), hst, mul_one]
        linarith
      nlinarith [sq_nonneg ‖v (0, 0)‖, sq_nonneg ‖v (1, 1)‖]
  -- Now kron K 1 + swapOp = kron U U * D * (kron U U)ᴴ
  have hconj_eq : kron U U * D * (kron U U)ᴴ = kron K 1 + swapOp := by
    have hswap : kron U U * swapOp * (kron U U)ᴴ = swapOp := by
      rw [kron_swapOp_conj, hU_mul, kron_one, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
    calc kron U U * D * (kron U U)ᴴ
        = kron U U * kron (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))) 1 * (kron U U)ᴴ +
          kron U U * swapOp * (kron U U)ᴴ := by
            simp only [D, Matrix.mul_add, Matrix.add_mul]
      _ = kron (U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ) (U * 1 * Uᴴ) + swapOp := by
            rw [hswap, kron_conjTranspose, kron_mul, kron_mul]
      _ = kron K 1 + swapOp := by
            rw [← hK_eq, Matrix.mul_one, hU_mul]
  rw [← hconj_eq]
  simpa [Matrix.conjTranspose_conjTranspose] using hD_psd.mul_mul_conjTranspose_same (kron U U)

private lemma posDef_conjTranspose_mul_self_of_det_one {A : M2} (hA : A.det = 1) :
    (Aᴴ * A).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by simp [Matrix.IsHermitian, Matrix.conjTranspose_mul], fun x hx => ?_⟩
  have hAx_ne : A.mulVec x ≠ 0 := by
    intro hzero
    apply hx
    have hmul := congrArg ((tildeM A)ᴴ.mulVec) hzero
    rw [Matrix.mulVec_mulVec, tildeM_conjTranspose_mul hA, Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
    exact hmul
  have hquad : star x ⬝ᵥ (Aᴴ * A).mulVec x = star (A.mulVec x) ⬝ᵥ (A.mulVec x) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
  rw [hquad]
  have hre : (star (A.mulVec x) ⬝ᵥ A.mulVec x).re = ∑ i : Fin 2, ‖(A.mulVec x) i‖ ^ 2 := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have him : (star (A.mulVec x) ⬝ᵥ A.mulVec x).im = 0 := by
    simp only [dotProduct, Pi.star_apply, Complex.im_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_im]
  rw [Complex.lt_def]
  refine ⟨?_, by rw [Complex.zero_im, him]⟩
  rw [Complex.zero_re, hre]
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, (A.mulVec x) i ≠ 0 := by
    by_contra hall; push Not at hall; exact hAx_ne (funext hall)
  have hpos : 0 < ‖(A.mulVec x) i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hi)
  have hle : ‖(A.mulVec x) i‖ ^ 2 ≤ ∑ j : Fin 2, ‖(A.mulVec x) j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖(A.mulVec x) j‖ ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  linarith

private lemma map_star_posDef {H : M2} (hH : H.PosDef) : (H.map star).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, star_star]
    have := congrArg star (hH.isHermitian.apply i j)
    simpa [Matrix.conjTranspose_apply] using this
  · have hx' : star x ≠ 0 := by
      intro h; apply hx; ext i; have := congrFun h i; simpa using this
    have hval : star x ⬝ᵥ (H.map star).mulVec x = star (star (star x) ⬝ᵥ H.mulVec (star x)) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.map_apply, star_sum, star_mul',
        star_star]
    rw [hval]
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hH).2 hx'
    rw [Complex.lt_def] at hpos ⊢
    simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.zero_re, Complex.zero_im] at hpos ⊢
    exact ⟨hpos.1, by linarith [hpos.2]⟩

private lemma bell3_quad_kron_swapOp (C : M2) :
    star (bell 3) ⬝ᵥ (kron C 1 * swapOp * (kron C 1)ᴴ).mulVec (bell 3) =
      (1 / 2 : ℂ) * (C * C.map star).trace := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.mul_apply, kron, swapOp,
    Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.trace, Matrix.diag, Matrix.map_apply,
    bell, Fintype.sum_prod_type, Fin.sum_univ_two, star_invSqrt2, star_zero]
  simp only [Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, and_self, and_false, false_and,
    mul_zero, zero_mul, add_zero, zero_add, mul_one, Complex.star_def, map_zero]
  linear_combination (C 0 0 * (starRingEnd ℂ) (C 0 0) + C 0 1 * (starRingEnd ℂ) (C 1 0) +
    C 1 0 * (starRingEnd ℂ) (C 0 1) + C 1 1 * (starRingEnd ℂ) (C 1 1)) * invSqrt2_sq

private lemma posSemidef_smul_real {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ} {c : ℝ}
    (hc : 0 ≤ c) (hM : M.PosSemidef) : ((c : ℂ) • M).PosSemidef := by
  rw [posSemidef_iff_re] at hM ⊢
  refine ⟨?_, fun v => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    rw [show (starRingEnd ℂ) (M j i) = M i j from by simpa [Matrix.conjTranspose_apply] using hM.1.apply i j]
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg hc (hM.2 v)

private lemma normal_form_binegativity (A B : M2) (p : Fin 3 → ℝ) (N μ : ℝ)
    (hA : A.det = 1) (hB : B.det = 1) (hN : 0 < N) (hμ : 0 < μ)
    (hp0 : p 1 ≤ p 0) (hp1 : p 2 ≤ p 1) (hp2 : 0 < p 2) (hpsum : p 0 + p 1 + p 2 = 1)
    (P : M4)
    (hP_eq : P = (N : ℂ) • ∑ i : Fin 3, (p i : ℂ) • (kron A B * bellProj i.castSucc * (kron A B)ᴴ))
    (ψ_proj : M4)
    (hψ_eq : ψ_proj = (((∑ k : Q2, ‖(kron (tildeM A) (tildeM B)).mulVec (bell 3) k‖ ^ 2)⁻¹ : ℝ) : ℂ) •
      (kron (tildeM A) (tildeM B) * bellProj 3 * (kron (tildeM A) (tildeM B))ᴴ))
    (hσ : (partialTranspose P - (μ : ℂ) • partialTranspose ψ_proj).PosSemidef) :
    (partialTranspose P + (μ : ℂ) • partialTranspose ψ_proj).PosSemidef := by
  set φ : Q2 → ℂ := (kron (tildeM A) (tildeM B)).mulVec (bell 3)
  set M : ℝ := ∑ k : Q2, ‖φ k‖ ^ 2
  have hM_pos : 0 < M := by
    have hφ_ne : φ ≠ 0 := by
      intro hzero
      have hmul := congrArg (kron Aᴴ Bᴴ).mulVec hzero
      rw [Matrix.mulVec_mulVec, kron_mul, conjTranspose_mul_tildeM hA, conjTranspose_mul_tildeM hB,
        kron_one, Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
      have h00 := congrFun hmul (0, 0)
      simp only [bell, Pi.zero_apply, invSqrt2, Complex.ofReal_eq_zero, inv_eq_zero] at h00
      linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
    obtain ⟨k, hk⟩ : ∃ k : Q2, φ k ≠ 0 := by
      by_contra hall; push Not at hall; exact hφ_ne (funext hall)
    have hpos : 0 < ‖φ k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hk)
    exact lt_of_lt_of_le hpos
      (Finset.single_le_sum (f := fun j => ‖φ j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ k))
  set U : M4 := kron A (B.map star)
  set S : M4 := kron (tildeM A) ((tildeM B).map star)
  have hU_conj_S : Uᴴ * S = 1 := by
    have hB' : (B.map star)ᴴ * (tildeM B).map star = 1 := by
      have h := congrArg (Matrix.map · star) (conjTranspose_mul_tildeM hB)
      ext i j
      have hij := congrFun (congrFun h i) j
      simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
        Fin.sum_univ_two, star_add, star_mul', star_star] at hij ⊢
      fin_cases i <;> fin_cases j <;> simpa using hij
    rw [show Uᴴ = kron Aᴴ (B.map star)ᴴ from kron_conjTranspose A (B.map star),
      kron_mul, conjTranspose_mul_tildeM hA, hB', kron_one]
  have hS_conj_U : Sᴴ * U = 1 := by
    have := congrArg Matrix.conjTranspose hU_conj_S
    simpa [Matrix.conjTranspose_mul] using this
  have hU_S_conj : U * Sᴴ = 1 := by
    have hB' : (B.map star) * ((tildeM B).map star)ᴴ = 1 := by
      have h := congrArg (Matrix.map · star) (mul_tildeM_conjTranspose hB)
      ext i j
      have hij := congrFun (congrFun h i) j
      simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
        Fin.sum_univ_two, star_add, star_mul', star_star] at hij ⊢
      fin_cases i <;> fin_cases j <;> simpa using hij
    rw [show Sᴴ = kron (tildeM A)ᴴ ((tildeM B).map star)ᴴ from kron_conjTranspose _ _,
      kron_mul, mul_tildeM_conjTranspose hA, hB', kron_one]
  -- Eq. (10): partialTranspose P
  let D_pt : M4 := (1 : ℂ) • bellProj 0 + ((1 - 2 * p 2 : ℝ) : ℂ) • bellProj 1 +
      ((1 - 2 * p 1 : ℝ) : ℂ) • bellProj 2 + ((1 - 2 * p 0 : ℝ) : ℂ) • bellProj 3
  have hP_pt : partialTranspose P = ((N / 2 : ℝ) : ℂ) • (U * D_pt * Uᴴ) := by
    rw [hP_eq, partialTranspose_smul, partialTranspose_sum]
    simp only [Fin.sum_univ_three, partialTranspose_smul, partialTranspose_conj_kron,
      Fin.castSucc_zero, Fin.castSucc_one, show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl,
      partialTranspose_bellProj_0, partialTranspose_bellProj_1, partialTranspose_bellProj_2]
    have hp_c : (p 0 : ℂ) + (p 1 : ℂ) + (p 2 : ℂ) = 1 := by exact_mod_cast hpsum
    have hD_lin : (p 0 : ℂ) • ((1 / 2 : ℂ) • (bellProj 0 + bellProj 1 + bellProj 2 - bellProj 3)) +
        (p 1 : ℂ) • ((1 / 2 : ℂ) • (bellProj 0 + bellProj 1 - bellProj 2 + bellProj 3)) +
        (p 2 : ℂ) • ((1 / 2 : ℂ) • (bellProj 0 - bellProj 1 + bellProj 2 + bellProj 3)) =
        (1 / 2 : ℂ) • D_pt := by
      ext x y
      simp only [D_pt, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
      push_cast
      linear_combination (1 / 2 : ℂ) * bellProj 0 x y * hp_c +
        (1 / 2 : ℂ) * bellProj 1 x y * hp_c +
        (1 / 2 : ℂ) * bellProj 2 x y * hp_c +
        (1 / 2 : ℂ) * bellProj 3 x y * hp_c
    have hM_lin :
        (p 0 : ℂ) • (U * ((1 / 2 : ℂ) • (bellProj 0 + bellProj 1 + bellProj 2 - bellProj 3)) * Uᴴ) +
        (p 1 : ℂ) • (U * ((1 / 2 : ℂ) • (bellProj 0 + bellProj 1 - bellProj 2 + bellProj 3)) * Uᴴ) +
        (p 2 : ℂ) • (U * ((1 / 2 : ℂ) • (bellProj 0 - bellProj 1 + bellProj 2 + bellProj 3)) * Uᴴ) =
        (1 / 2 : ℂ) • (U * D_pt * Uᴴ) := by
      have hfactor : ∀ (c : ℂ) (M₁ : M4), c • (U * M₁ * Uᴴ) = U * (c • M₁) * Uᴴ := by
        intro c M₁; simp
      rw [hfactor, hfactor, hfactor, ← Matrix.add_mul, ← Matrix.add_mul,
        ← Matrix.mul_add, ← Matrix.mul_add, hD_lin, Matrix.mul_smul, Matrix.smul_mul]
    change (N : ℂ) • ((p 0 : ℂ) • (U * ((1 / 2 : ℂ) • (bellProj 0 + bellProj 1 + bellProj 2 - bellProj 3)) * Uᴴ) +
      (p 1 : ℂ) • (U * ((1 / 2 : ℂ) • (bellProj 0 + bellProj 1 - bellProj 2 + bellProj 3)) * Uᴴ) +
      (p 2 : ℂ) • (U * ((1 / 2 : ℂ) • (bellProj 0 - bellProj 1 + bellProj 2 + bellProj 3)) * Uᴴ)) = _
    rw [hM_lin, smul_smul]
    congr 1; push_cast; ring
  have hψ_pt : partialTranspose ψ_proj = ((1 / (2 * M) : ℝ) : ℂ) • (S * swapOp * Sᴴ) := by
    rw [hψ_eq, partialTranspose_smul, partialTranspose_conj_kron, partialTranspose_bellProj_3]
    simp only [S, M, φ, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    congr 1
    push_cast; ring
  -- Define H₁, H₂, C
  set H₁ : M2 := (tildeM A)ᴴ * tildeM A
  set H₂ : M2 := ((tildeM B)ᴴ * tildeM B).map star
  set C : M2 := H₁ * H₂
  have hH₁_pd : H₁.PosDef := posDef_conjTranspose_mul_self_of_det_one (tildeM_det hA)
  have hH₂_pd : H₂.PosDef := map_star_posDef (posDef_conjTranspose_mul_self_of_det_one (tildeM_det hB))
  have hH₁_det : H₁.det = 1 := by
    simp [H₁, Matrix.det_mul, Matrix.det_conjTranspose, tildeM_det hA]
  have hH₂_det : H₂.det = 1 := by
    have hdet : ((tildeM B)ᴴ * tildeM B).det = 1 := by
      simp [Matrix.det_mul, Matrix.det_conjTranspose, tildeM_det hB]
    have hmap : H₂.det = star ((tildeM B)ᴴ * tildeM B).det := by
      simp only [H₂, Matrix.det_fin_two, Matrix.map_apply, star_sub, star_mul']
    rw [hmap, hdet, star_one]
  have hS_conj_S : Sᴴ * S = kron H₁ H₂ := by
    have hB_star : ((tildeM B).map star)ᴴ * (tildeM B).map star = H₂ := by
      ext i j
      simp only [H₂, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
        Fin.sum_univ_two, star_add, star_mul', star_star]
    rw [show Sᴴ = kron (tildeM A)ᴴ ((tildeM B).map star)ᴴ from kron_conjTranspose _ _,
      kron_mul, hB_star]
  have hS_swap_S : Sᴴ * (S * swapOp * Sᴴ) * S = kron C 1 * swapOp * (kron C 1)ᴴ := by
    calc Sᴴ * (S * swapOp * Sᴴ) * S
        = (Sᴴ * S) * swapOp * (Sᴴ * S)ᴴ := by
            simp only [Matrix.mul_assoc, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = kron H₁ H₂ * swapOp * (kron H₁ H₂)ᴴ := by rw [hS_conj_S]
      _ = kron (H₁ * H₂ᴴ) 1 * swapOp * (kron (H₁ * H₂ᴴ) 1)ᴴ := kron_swapOp_conj H₁ H₂
      _ = kron C 1 * swapOp * (kron C 1)ᴴ := by rw [hH₂_pd.isHermitian.eq]
  -- Evaluate ⟨bell 3 | Sᴴ σ S | bell 3⟩ ≥ 0
  have hSσS : (Sᴴ * (partialTranspose P - (μ : ℂ) • partialTranspose ψ_proj) * S).PosSemidef :=
    hσ.conjTranspose_mul_mul_same S
  have hSσS_eq : Sᴴ * (partialTranspose P - (μ : ℂ) • partialTranspose ψ_proj) * S =
      ((N / 2 : ℝ) : ℂ) • D_pt - ((μ / (2 * M) : ℝ) : ℂ) • (kron C 1 * swapOp * (kron C 1)ᴴ) := by
    rw [hP_pt, hψ_pt, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    have h1 : Sᴴ * (U * D_pt * Uᴴ) * S = D_pt := by
      calc Sᴴ * (U * D_pt * Uᴴ) * S
          = (Sᴴ * U) * D_pt * (Uᴴ * S) := by simp only [Matrix.mul_assoc]
        _ = D_pt := by rw [hS_conj_U, hU_conj_S, Matrix.one_mul, Matrix.mul_one]
    rw [h1, hS_swap_S]
    congr 2; push_cast; ring
  have hbell3_D : star (bell 3) ⬝ᵥ D_pt.mulVec (bell 3) = ((1 - 2 * p 0 : ℝ) : ℂ) := by
    have h03 : star (bell 3) ⬝ᵥ (bellProj 0).mulVec (bell 3) = 0 := by
      simp [dotProduct, Matrix.mulVec, bellProj, bell, Matrix.vecMulVec_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two]
    have h13 : star (bell 3) ⬝ᵥ (bellProj 1).mulVec (bell 3) = 0 := by
      simp [dotProduct, Matrix.mulVec, bellProj, bell, Matrix.vecMulVec_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two]
    have h23 : star (bell 3) ⬝ᵥ (bellProj 2).mulVec (bell 3) = 0 := by
      simp [dotProduct, Matrix.mulVec, bellProj, bell, Matrix.vecMulVec_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two]
    have h33 : star (bell 3) ⬝ᵥ (bellProj 3).mulVec (bell 3) = 1 := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, bellProj, bell, Matrix.vecMulVec_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, star_invSqrt2, star_zero, mul_zero, zero_mul,
        add_zero, zero_add]
      linear_combination (4 * invSqrt2 ^ 2 + 2) * invSqrt2_sq
    simp only [D_pt, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, h03, h13, h23, h33, mul_zero, add_zero, zero_add, mul_one]
  have hwitness_nonneg : 0 ≤ N / 2 * (1 - 2 * p 0) - μ / (2 * M) := by
    have hq := (posSemidef_iff_re.mp hSσS).2 (bell 3)
    rw [hSσS_eq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hbell3_D,
      bell3_quad_kron_swapOp C] at hq
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hq
    have htr_ge : 2 ≤ (C * C.map star).trace.re :=
      trace_CC_star_ge_two hH₁_pd hH₂_pd hH₁_det hH₂_det
    have h12 : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
    have h12_im : (1 / 2 : ℂ).im = 0 := by norm_num
    rw [h12, h12_im, zero_mul, sub_zero] at hq
    have hμM : 0 < μ / (2 * M) := by positivity
    nlinarith
  have h12p0_pos : 0 < 1 - 2 * p 0 := by
    have : 0 < μ / (2 * M) := by positivity
    nlinarith
  set μ₀ : ℝ := (1 - 2 * p 0) * M * N
  have hμ₀_pos : 0 < μ₀ := by positivity
  have hμ_le : μ ≤ μ₀ := by
    have h1 : μ / (2 * M) ≤ N / 2 * (1 - 2 * p 0) := by linarith
    have h2M : 0 < 2 * M := by positivity
    have h2 := (div_le_iff₀ h2M).mp h1
    linarith
  -- Step 4a: partialTranspose P is PosSemidef
  have hP_pt_psd : (partialTranspose P).PosSemidef := by
    rw [hP_pt]
    apply posSemidef_smul_real (by positivity)
    have hD_psd : D_pt.PosSemidef := by
      have h0 : ((1 : ℂ) • bellProj 0).PosSemidef := by
        rw [one_smul]; exact vecMulVec_posSemidef (bell 0)
      have h1 : (((1 - 2 * p 2 : ℝ) : ℂ) • bellProj 1).PosSemidef :=
        posSemidef_smul_real (by linarith) (vecMulVec_posSemidef (bell 1))
      have h2 : (((1 - 2 * p 1 : ℝ) : ℂ) • bellProj 2).PosSemidef :=
        posSemidef_smul_real (by linarith) (vecMulVec_posSemidef (bell 2))
      have h3 : (((1 - 2 * p 0 : ℝ) : ℂ) • bellProj 3).PosSemidef :=
        posSemidef_smul_real (by linarith) (vecMulVec_posSemidef (bell 3))
      exact ((h0.add h1).add h2).add h3
    simpa [Matrix.conjTranspose_conjTranspose] using hD_psd.mul_mul_conjTranspose_same U
  -- Step 4b: X := partialTranspose P + μ₀ • partialTranspose ψ_proj is PosSemidef
  let X : M4 := partialTranspose P + (μ₀ : ℂ) • partialTranspose ψ_proj
  have hX_psd : X.PosSemidef := by
    have hSXS : (Sᴴ * X * S).PosSemidef := by
      have hSXS_eq : Sᴴ * X * S = ((N / 2 : ℝ) : ℂ) • (
          ((2 * p 0 : ℝ) : ℂ) • bellProj 0 +
          ((2 * (p 0 - p 2) : ℝ) : ℂ) • bellProj 1 +
          ((2 * (p 0 - p 1) : ℝ) : ℂ) • bellProj 2 +
          ((1 - 2 * p 0 : ℝ) : ℂ) •
            (kron C 1 * (kron ((tildeM C)ᴴ * tildeM C) 1 + swapOp) * (kron C 1)ᴴ)) := by
        have hC_det : C.det = 1 := by simp [C, Matrix.det_mul, hH₁_det, hH₂_det]
        have hC_id : kron C 1 * (kron ((tildeM C)ᴴ * tildeM C) 1 + swapOp) * (kron C 1)ᴴ =
            1 + kron C 1 * swapOp * (kron C 1)ᴴ := by
          rw [Matrix.mul_add, Matrix.add_mul, kron_conjTranspose, kron_mul, kron_mul,
            Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul,
            show C * ((tildeM C)ᴴ * tildeM C) * Cᴴ = (C * (tildeM C)ᴴ) * ((tildeM C) * Cᴴ) by
              simp only [Matrix.mul_assoc],
            mul_tildeM_conjTranspose hC_det, Matrix.one_mul,
            show tildeM C * Cᴴ = (C * (tildeM C)ᴴ)ᴴ by simp [Matrix.conjTranspose_mul],
            mul_tildeM_conjTranspose hC_det, Matrix.conjTranspose_one, kron_one]
        rw [hC_id]
        simp only [X, hP_pt, hψ_pt, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
          Matrix.smul_mul, smul_smul]
        have h1 : Sᴴ * (U * D_pt * Uᴴ) * S = D_pt := by
          calc Sᴴ * (U * D_pt * Uᴴ) * S
              = (Sᴴ * U) * D_pt * (Uᴴ * S) := by simp only [Matrix.mul_assoc]
            _ = D_pt := by rw [hS_conj_U, hU_conj_S, Matrix.one_mul, Matrix.mul_one]
        rw [h1, hS_swap_S]
        have hcoeff : (μ₀ : ℂ) * ((1 / (2 * M) : ℝ) : ℂ) = ((N / 2 : ℝ) : ℂ) * ((1 - 2 * p 0 : ℝ) : ℂ) := by
          simp only [μ₀]
          push_cast
          have hM_ne : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hM_pos)
          field_simp [hM_ne]
        rw [hcoeff, ← smul_smul, ← smul_add]
        congr 1
        rw [← bellProj_sum_eq_one]
        ext a b
        simp only [D_pt, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        push_cast; ring
      rw [hSXS_eq]
      apply posSemidef_smul_real (by positivity)
      have hC_det : C.det = 1 := by simp [C, Matrix.det_mul, hH₁_det, hH₂_det]
      have hK_pd : ((tildeM C)ᴴ * tildeM C).PosDef :=
        posDef_conjTranspose_mul_self_of_det_one (tildeM_det hC_det)
      have hK_det : ((tildeM C)ᴴ * tildeM C).det = 1 := by
        simp [Matrix.det_mul, Matrix.det_conjTranspose, tildeM_det hC_det]
      have hswap_psd : (kron ((tildeM C)ᴴ * tildeM C) 1 + swapOp).PosSemidef :=
        kron_posDef_det_one_add_swapOp_posSemidef hK_pd hK_det
      have hterm0 : (((2 * p 0 : ℝ) : ℂ) • bellProj 0).PosSemidef :=
        posSemidef_smul_real (by linarith) (vecMulVec_posSemidef (bell 0))
      have hterm1 : (((2 * (p 0 - p 2) : ℝ) : ℂ) • bellProj 1).PosSemidef :=
        posSemidef_smul_real (by linarith) (vecMulVec_posSemidef (bell 1))
      have hterm2 : (((2 * (p 0 - p 1) : ℝ) : ℂ) • bellProj 2).PosSemidef :=
        posSemidef_smul_real (by linarith) (vecMulVec_posSemidef (bell 2))
      have hterm3 : (((1 - 2 * p 0 : ℝ) : ℂ) •
          (kron C 1 * (kron ((tildeM C)ᴴ * tildeM C) 1 + swapOp) * (kron C 1)ᴴ)).PosSemidef :=
        posSemidef_smul_real (le_of_lt h12p0_pos)
          (by simpa [Matrix.conjTranspose_conjTranspose] using
            hswap_psd.mul_mul_conjTranspose_same (kron C 1))
      exact ((hterm0.add hterm1).add hterm2).add hterm3
    have hX_eq : U * (Sᴴ * X * S) * Uᴴ = X := by
      have hSU : S * Uᴴ = 1 := by
        have := congrArg Matrix.conjTranspose hU_S_conj
        simpa [Matrix.conjTranspose_mul] using this
      calc U * (Sᴴ * X * S) * Uᴴ
          = (U * Sᴴ) * X * (S * Uᴴ) := by simp only [Matrix.mul_assoc]
        _ = X := by rw [hU_S_conj, hSU, Matrix.one_mul, Matrix.mul_one]
    rw [← hX_eq]
    simpa [Matrix.conjTranspose_conjTranspose] using hSXS.mul_mul_conjTranspose_same U
  -- Step 4c: Convex combination!
  have hconv : partialTranspose P + (μ : ℂ) • partialTranspose ψ_proj =
      (((1 - μ / μ₀ : ℝ) : ℂ) • partialTranspose P) + (((μ / μ₀ : ℝ) : ℂ) • X) := by
    simp only [X, smul_add, smul_smul, ← add_assoc, ← add_smul]
    have h1 : ((1 - μ / μ₀ : ℝ) : ℂ) + ((μ / μ₀ : ℝ) : ℂ) = 1 := by push_cast; ring
    have h2 : ((μ / μ₀ : ℝ) : ℂ) * (μ₀ : ℂ) = (μ : ℂ) := by
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt hμ₀_pos)]
    rw [h1, one_smul, h2]
  rw [hconv]
  have h1_nonneg : 0 ≤ 1 - μ / μ₀ := by
    rw [sub_nonneg, div_le_one hμ₀_pos]
    exact hμ_le
  exact (posSemidef_smul_real h1_nonneg hP_pt_psd).add
    (posSemidef_smul_real (by positivity) hX_psd)

/-! ### Part 3: Bell-diagonal normal form for rank-3 positive semidefinite matrices -/

/-- The three Pauli matrices `σ_0 = X`, `σ_1 = Y`, `σ_2 = Z`. -/
private def pauli : Fin 3 → M2
  | 0 => !![0, 1; 1, 0]
  | 1 => !![0, -Complex.I; Complex.I, 0]
  | 2 => !![1, 0; 0, -1]

private lemma pauli_isHermitian (j : Fin 3) : (pauli j).IsHermitian := by
  fin_cases j <;> ext i k <;> fin_cases i <;> fin_cases k <;>
    simp [pauli, Matrix.conjTranspose_apply]

private lemma pauli_mul_self (j : Fin 3) : pauli j * pauli j = 1 := by
  fin_cases j <;> ext i k <;> fin_cases i <;> fin_cases k <;>
    simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]

private lemma det_one_add_smul_pauli (j : Fin 3) (t : ℝ) :
    ((1 : M2) + (t : ℂ) • pauli j).det = ((1 - t ^ 2 : ℝ) : ℂ) := by
  fin_cases j
  · simp [pauli, Matrix.det_fin_two]; ring
  · simp [pauli, Matrix.det_fin_two]; ring_nf; simp [Complex.I_sq]; ring
  · simp [pauli, Matrix.det_fin_two]; ring

private lemma frobenius_sq_ge_two_of_det_one {A : M2} (hA : A.det = 1) :
    2 ≤ ∑ i : Fin 2, ∑ k : Fin 2, ‖A i k‖ ^ 2 := by
  have h1 : (1 : ℝ) = ‖A.det‖ := by rw [hA, norm_one]
  rw [Matrix.det_fin_two] at h1
  have htri : ‖A 0 0 * A 1 1 - A 0 1 * A 1 0‖ ≤ ‖A 0 0‖ * ‖A 1 1‖ + ‖A 0 1‖ * ‖A 1 0‖ := by
    calc ‖A 0 0 * A 1 1 - A 0 1 * A 1 0‖
        ≤ ‖A 0 0 * A 1 1‖ + ‖A 0 1 * A 1 0‖ := norm_sub_le _ _
      _ = ‖A 0 0‖ * ‖A 1 1‖ + ‖A 0 1‖ * ‖A 1 0‖ := by rw [norm_mul, norm_mul]
  simp only [Fin.sum_univ_two]
  nlinarith [sq_nonneg (‖A 0 0‖ - ‖A 1 1‖), sq_nonneg (‖A 0 1‖ - ‖A 1 0‖)]

private lemma trace_kron_conj_eq_sum (A B : M2) (P : M4) :
    (kron A B * P * (kron A B)ᴴ).trace =
      ∑ i : Fin 2, ∑ j : Fin 2,
        star (fun p : Q2 => star (A i p.1) * star (B j p.2)) ⬝ᵥ
          P.mulVec (fun p : Q2 => star (A i p.1) * star (B j p.2)) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, kron, Matrix.conjTranspose_apply,
    dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    star_mul', star_star]
  ring

private lemma exists_prod_lower_bound {P : M4} (hP : P.PosSemidef)
    {ψ : Q2 → ℂ} (hP_ker : ∀ v : Q2 → ℂ, star v ⬝ᵥ P.mulVec v = 0 ↔ ∃ c : ℂ, v = c • ψ)
    (hψ_ent : ∀ u v : Fin 2 → ℂ, ψ ≠ fun p => u p.1 * v p.2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u v : Fin 2 → ℂ,
      δ * (∑ i : Fin 2, ‖u i‖ ^ 2) * (∑ j : Fin 2, ‖v j‖ ^ 2) ≤
        (star (fun p : Q2 => u p.1 * v p.2) ⬝ᵥ P.mulVec (fun p : Q2 => u p.1 * v p.2)).re := by
  let S : Set (Fin 2 → ℂ) := {u | ∑ i : Fin 2, ‖u i‖ ^ 2 = 1}
  have hS_closed : IsClosed S := by
    refine isClosed_eq ?_ continuous_const
    simp only [Fin.sum_univ_two]
    fun_prop
  have hS_bdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin 2 → ℂ)]
    refine ⟨1, fun u hu => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hle : ‖u i‖ ^ 2 ≤ ∑ j : Fin 2, ‖u j‖ ^ 2 :=
      Finset.single_le_sum (f := fun j => ‖u j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    rw [hu] at hle
    nlinarith [norm_nonneg (u i)]
  have hS_cpt : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  have hS_ne : S.Nonempty := by
    refine ⟨![1, 0], ?_⟩
    simp [S, Fin.sum_univ_two]
  let g : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℝ := fun uv =>
    (star (fun p : Q2 => uv.1 p.1 * uv.2 p.2) ⬝ᵥ P.mulVec (fun p : Q2 => uv.1 p.1 * uv.2 p.2)).re
  have hg_cont : Continuous g := by
    simp only [g, dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    fun_prop
  obtain ⟨⟨u₀, v₀⟩, ⟨hu₀, hv₀⟩, hmin⟩ := (hS_cpt.prod hS_cpt).exists_isMinOn (hS_ne.prod hS_ne)
    hg_cont.continuousOn
  have hδ_pos : 0 < g (u₀, v₀) := by
    have hge : 0 ≤ g (u₀, v₀) := (posSemidef_iff_re.mp hP).2 _
    rcases lt_or_eq_of_le hge with hlt | heq
    · exact hlt
    · exfalso
      have him : (star (fun p : Q2 => u₀ p.1 * v₀ p.2) ⬝ᵥ
          P.mulVec (fun p : Q2 => u₀ p.1 * v₀ p.2)).im = 0 :=
        quad_hermitian_im hP.isHermitian _
      have hzero : star (fun p : Q2 => u₀ p.1 * v₀ p.2) ⬝ᵥ
          P.mulVec (fun p : Q2 => u₀ p.1 * v₀ p.2) = 0 :=
        Complex.ext (by simpa [g] using heq.symm) him
      obtain ⟨c, hc⟩ := (hP_ker _).mp hzero
      by_cases hc0 : c = 0
      · subst hc0
        have hu₀' : ∑ i : Fin 2, ‖u₀ i‖ ^ 2 = 1 := hu₀
        have hv₀' : ∑ j : Fin 2, ‖v₀ j‖ ^ 2 = 1 := hv₀
        have hu₀_ne : ∃ i, u₀ i ≠ 0 := by
          by_contra hall; push Not at hall
          have : ∑ i : Fin 2, ‖u₀ i‖ ^ 2 = 0 := by simp [hall]
          linarith
        have hv₀_ne : ∃ j, v₀ j ≠ 0 := by
          by_contra hall; push Not at hall
          have : ∑ j : Fin 2, ‖v₀ j‖ ^ 2 = 0 := by simp [hall]
          linarith
        obtain ⟨i, hi⟩ := hu₀_ne
        obtain ⟨j, hj⟩ := hv₀_ne
        have hfun := congrFun hc (i, j)
        simp only [zero_smul, Pi.zero_apply] at hfun
        exact mul_ne_zero hi hj hfun
      · exact hψ_ent (c⁻¹ • u₀) v₀ (funext fun p => by
          have hp := congrFun hc p
          simp only [Pi.smul_apply, smul_eq_mul] at hp ⊢
          rw [mul_assoc, hp, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul])
  refine ⟨g (u₀, v₀), hδ_pos, fun u v => ?_⟩
  by_cases hu0 : ∑ i : Fin 2, ‖u i‖ ^ 2 = 0
  · rw [hu0, mul_zero, zero_mul]
    exact (posSemidef_iff_re.mp hP).2 _
  by_cases hv0 : ∑ j : Fin 2, ‖v j‖ ^ 2 = 0
  · rw [hv0, mul_zero]
    exact (posSemidef_iff_re.mp hP).2 _
  have hu_pos : 0 < ∑ i : Fin 2, ‖u i‖ ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) (Ne.symm hu0)
  have hv_pos : 0 < ∑ j : Fin 2, ‖v j‖ ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun j _ => sq_nonneg _) (Ne.symm hv0)
  let r₁ : ℝ := Real.sqrt (∑ i : Fin 2, ‖u i‖ ^ 2)
  let r₂ : ℝ := Real.sqrt (∑ j : Fin 2, ‖v j‖ ^ 2)
  have hr₁_pos : 0 < r₁ := Real.sqrt_pos.mpr hu_pos
  have hr₂_pos : 0 < r₂ := Real.sqrt_pos.mpr hv_pos
  let u' : Fin 2 → ℂ := ((r₁⁻¹ : ℝ) : ℂ) • u
  let v' : Fin 2 → ℂ := ((r₂⁻¹ : ℝ) : ℂ) • v
  have hu'_mem : u' ∈ S := by
    simp only [S, Set.mem_ofPred_eq, u', Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hr₁_pos)), mul_pow, ← Finset.mul_sum]
    rw [inv_pow, Real.sq_sqrt (le_of_lt hu_pos), inv_mul_cancel₀ (ne_of_gt hu_pos)]
  have hv'_mem : v' ∈ S := by
    simp only [S, Set.mem_ofPred_eq, v', Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hr₂_pos)), mul_pow, ← Finset.mul_sum]
    rw [inv_pow, Real.sq_sqrt (le_of_lt hv_pos), inv_mul_cancel₀ (ne_of_gt hv_pos)]
  have hle : g (u₀, v₀) ≤ g (u', v') := hmin ⟨hu'_mem, hv'_mem⟩
  have hscale : g (u', v') =
      (∑ i : Fin 2, ‖u i‖ ^ 2)⁻¹ * (∑ j : Fin 2, ‖v j‖ ^ 2)⁻¹ * g (u, v) := by
    have hvec : (fun p : Q2 => u' p.1 * v' p.2) =
        (((r₁⁻¹ * r₂⁻¹ : ℝ) : ℂ) • (fun p : Q2 => u p.1 * v p.2)) := by
      ext p; simp only [u', v', Pi.smul_apply, smul_eq_mul]; push_cast; ring
    have hq : star (fun p : Q2 => u' p.1 * v' p.2) ⬝ᵥ P.mulVec (fun p : Q2 => u' p.1 * v' p.2) =
        ((((r₁⁻¹ * r₂⁻¹) ^ 2 : ℝ) : ℂ)) *
          (star (fun p : Q2 => u p.1 * v p.2) ⬝ᵥ P.mulVec (fun p : Q2 => u p.1 * v p.2)) := by
      rw [hvec, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
      push_cast; ring
    simp only [g, hq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [mul_pow, inv_pow, inv_pow, Real.sq_sqrt (le_of_lt hu_pos), Real.sq_sqrt (le_of_lt hv_pos)]
  rw [hscale] at hle
  have hmul := mul_le_mul_of_nonneg_right hle (mul_nonneg (le_of_lt hu_pos) (le_of_lt hv_pos))
  have hcancel : (∑ i : Fin 2, ‖u i‖ ^ 2)⁻¹ * (∑ j : Fin 2, ‖v j‖ ^ 2)⁻¹ * g (u, v) *
      ((∑ i : Fin 2, ‖u i‖ ^ 2) * (∑ j : Fin 2, ‖v j‖ ^ 2)) = g (u, v) := by
    field_simp [ne_of_gt hu_pos, ne_of_gt hv_pos]
  rw [hcancel] at hmul
  linarith

private lemma continuous_trace_kron_conj (P : M4) :
    Continuous (fun AB : M2 × M2 => (kron AB.1 AB.2 * P * (kron AB.1 AB.2)ᴴ).trace.re) := by
  have hkron : Continuous (fun AB : M2 × M2 => kron AB.1 AB.2) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    change Continuous (fun AB : M2 × M2 => AB.1 i.1 j.1 * AB.2 i.2 j.2)
    fun_prop
  have hconj : Continuous (fun M : M4 => Mᴴ) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    change Continuous (fun M : M4 => star (M j i))
    fun_prop
  have hmul : Continuous (fun AB : M2 × M2 => kron AB.1 AB.2 * P * (kron AB.1 AB.2)ᴴ) :=
    (hkron.mul continuous_const).mul (hconj.comp hkron)
  have htr : Continuous (fun M : M4 => M.trace) := by
    simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two]
    fun_prop
  exact Complex.continuous_re.comp (htr.comp hmul)

private lemma exists_min_trace_sl2 {P : M4} (hP : P.PosSemidef)
    {ψ : Q2 → ℂ} (hP_ker : ∀ v : Q2 → ℂ, star v ⬝ᵥ P.mulVec v = 0 ↔ ∃ c : ℂ, v = c • ψ)
    (hψ_ent : ∀ u v : Fin 2 → ℂ, ψ ≠ fun p => u p.1 * v p.2) :
    ∃ A₀ B₀ : M2, A₀.det = 1 ∧ B₀.det = 1 ∧
      ∀ A B : M2, A.det = 1 → B.det = 1 →
        (kron A₀ B₀ * P * (kron A₀ B₀)ᴴ).trace.re ≤ (kron A B * P * (kron A B)ᴴ).trace.re := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_prod_lower_bound hP hP_ker hψ_ent
  let f : M2 × M2 → ℝ := fun AB => (kron AB.1 AB.2 * P * (kron AB.1 AB.2)ᴴ).trace.re
  have hf_cont : Continuous f := continuous_trace_kron_conj P
  have hf_lb : ∀ A B : M2, A.det = 1 → B.det = 1 →
      δ * (∑ i : Fin 2, ∑ k : Fin 2, ‖A i k‖ ^ 2) * (∑ j : Fin 2, ∑ l : Fin 2, ‖B j l‖ ^ 2) ≤
        f (A, B) := by
    intro A B _ _
    have htr := congrArg Complex.re (trace_kron_conj_eq_sum A B P)
    simp only [Complex.re_sum] at htr
    change _ ≤ (kron A B * P * (kron A B)ᴴ).trace.re
    rw [htr]
    calc δ * (∑ i : Fin 2, ∑ k : Fin 2, ‖A i k‖ ^ 2) * (∑ j : Fin 2, ∑ l : Fin 2, ‖B j l‖ ^ 2)
        = ∑ i : Fin 2, ∑ j : Fin 2,
            δ * (∑ k : Fin 2, ‖star (A i k)‖ ^ 2) * (∑ l : Fin 2, ‖star (B j l)‖ ^ 2) := by
          simp only [norm_star, Fin.sum_univ_two]; ring
      _ ≤ ∑ i : Fin 2, ∑ j : Fin 2,
            (star (fun p : Q2 => star (A i p.1) * star (B j p.2)) ⬝ᵥ
              P.mulVec (fun p : Q2 => star (A i p.1) * star (B j p.2))).re := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          exact hδ (fun k => star (A i k)) (fun l => star (B j l))
  let K : Set (M2 × M2) := {AB | AB.1.det = 1 ∧ AB.2.det = 1 ∧ f AB ≤ f (1, 1)}
  have hdet_cont : Continuous (fun A : M2 => A.det) := by
    simp only [Matrix.det_fin_two]
    fun_prop
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {AB : M2 × M2 | AB.1.det = 1} :=
      isClosed_eq (hdet_cont.comp continuous_fst) continuous_const
    have h2 : IsClosed {AB : M2 × M2 | AB.2.det = 1} :=
      isClosed_eq (hdet_cont.comp continuous_snd) continuous_const
    have h3 : IsClosed {AB : M2 × M2 | f AB ≤ f (1, 1)} :=
      isClosed_le hf_cont continuous_const
    exact h1.inter (h2.inter h3)
  let R : ℝ := Real.sqrt (max 0 (f (1, 1) / (2 * δ)))
  let Box : Set M2 := Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall (0 : ℂ) R
  have hBox_cpt : IsCompact Box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 R
  have hK_sub : K ⊆ Box ×ˢ Box := by
    intro ⟨A, B⟩ ⟨hA, hB, hle⟩
    have hlb := hf_lb A B hA hB
    have hAf : 2 ≤ ∑ i : Fin 2, ∑ k : Fin 2, ‖A i k‖ ^ 2 := frobenius_sq_ge_two_of_det_one hA
    have hBf : 2 ≤ ∑ j : Fin 2, ∑ l : Fin 2, ‖B j l‖ ^ 2 := frobenius_sq_ge_two_of_det_one hB
    have hA_le : ∑ i : Fin 2, ∑ k : Fin 2, ‖A i k‖ ^ 2 ≤ f (1, 1) / (2 * δ) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : (δ * ∑ i : Fin 2, ∑ k : Fin 2, ‖A i k‖ ^ 2) * 2 ≤
          (δ * ∑ i : Fin 2, ∑ k : Fin 2, ‖A i k‖ ^ 2) * (∑ j : Fin 2, ∑ l : Fin 2, ‖B j l‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hBf
          (mul_nonneg (le_of_lt hδ_pos) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => sq_nonneg _))
      linarith
    have hB_le : ∑ j : Fin 2, ∑ l : Fin 2, ‖B j l‖ ^ 2 ≤ f (1, 1) / (2 * δ) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : (δ * 2) * (∑ j : Fin 2, ∑ l : Fin 2, ‖B j l‖ ^ 2) ≤
          (δ * ∑ i : Fin 2, ∑ k : Fin 2, ‖A i k‖ ^ 2) * (∑ j : Fin 2, ∑ l : Fin 2, ‖B j l‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAf (le_of_lt hδ_pos))
          (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => sq_nonneg _)
      linarith
    have hmem : ∀ (X : M2), (∑ i : Fin 2, ∑ k : Fin 2, ‖X i k‖ ^ 2 ≤ f (1, 1) / (2 * δ)) →
        X ∈ Box := by
      intro X hX i _ k _
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : ‖X i k‖ ^ 2 ≤ ∑ l : Fin 2, ‖X i l‖ ^ 2 :=
        Finset.single_le_sum (f := fun l => ‖X i l‖ ^ 2) (fun l _ => sq_nonneg _) (Finset.mem_univ k)
      have h2 : ∑ l : Fin 2, ‖X i l‖ ^ 2 ≤ ∑ j : Fin 2, ∑ l : Fin 2, ‖X j l‖ ^ 2 :=
        Finset.single_le_sum (f := fun j => ∑ l : Fin 2, ‖X j l‖ ^ 2)
          (fun j _ => Finset.sum_nonneg fun l _ => sq_nonneg _) (Finset.mem_univ i)
      have h3 : ‖X i k‖ ^ 2 ≤ max 0 (f (1, 1) / (2 * δ)) :=
        le_trans (le_trans h1 h2) (le_trans hX (le_max_right _ _))
      calc ‖X i k‖ = Real.sqrt (‖X i k‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ R := Real.sqrt_le_sqrt h3
    exact ⟨hmem A hA_le, hmem B hB_le⟩
  have hK_cpt : IsCompact K := (hBox_cpt.prod hBox_cpt).of_isClosed_subset hK_closed hK_sub
  have hK_ne : K.Nonempty := ⟨(1, 1), by simp [K]⟩
  obtain ⟨⟨A₀, B₀⟩, ⟨hA₀, hB₀, hle₀⟩, hmin⟩ := hK_cpt.exists_isMinOn hK_ne hf_cont.continuousOn
  refine ⟨A₀, B₀, hA₀, hB₀, fun A B hA hB => ?_⟩
  by_cases h : f (A, B) ≤ f (1, 1)
  · exact @hmin (A, B) ⟨hA, hB, h⟩
  · exact le_trans hle₀ (le_of_not_ge h)

private lemma zero_local_traces_of_min {P₀ : M4} (hP₀ : P₀.IsHermitian)
    (hmin : ∀ A B : M2, A.det = 1 → B.det = 1 →
      P₀.trace.re ≤ (kron A B * P₀ * (kron A B)ᴴ).trace.re) :
    (∀ j : Fin 3, (kron (pauli j) 1 * P₀).trace = 0) ∧
    (∀ k : Fin 3, (kron 1 (pauli k) * P₀).trace = 0) := by
  have hreal_tr : ∀ (H : M4), H.IsHermitian → (H * P₀).trace.im = 0 := by
    intro H hH
    have hconj : star (H * P₀).trace = (H * P₀).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hH.eq, hP₀.eq,
        Matrix.trace_mul_comm]
    rw [Complex.star_def, Complex.conj_eq_iff_im] at hconj
    exact hconj
  have hstep : ∀ (H : M4), H.IsHermitian → H * H = 1 →
      (∀ t : ℝ, |t| < 1 →
        P₀.trace.re ≤
          ((((1 - t ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) • ((1 + (t : ℂ) • H) * P₀ * (1 + (t : ℂ) • H))).trace.re) →
      (H * P₀).trace = 0 := by
    intro H hH hHsq hineq
    set c : ℝ := P₀.trace.re
    set b : ℝ := (H * P₀).trace.re
    have halg : ∀ t : ℝ, |t| < 1 → 0 ≤ t * (t * c + b) := by
      intro t ht
      have h1mt : 0 < 1 - t ^ 2 := by nlinarith [abs_lt.mp ht]
      have hle := hineq t ht
      have hexp : (1 + (t : ℂ) • H) * P₀ * (1 + (t : ℂ) • H) =
          P₀ + (t : ℂ) • (H * P₀ + P₀ * H) + ((t ^ 2 : ℝ) : ℂ) • (H * P₀ * H) := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add]
        push_cast; rw [sq]; abel
      rw [hexp, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul,
        Matrix.trace_add, Matrix.trace_smul, Matrix.trace_mul_comm P₀ H,
        Matrix.trace_mul_comm (H * P₀) H, ← Matrix.mul_assoc, hHsq, Matrix.one_mul] at hle
      simp only [smul_eq_mul, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero] at hle
      have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt h1mt)
      have hcancel : (1 - t ^ 2) * ((1 - t ^ 2)⁻¹ * (c + t * (b + b) + t ^ 2 * c)) =
          c + t * (b + b) + t ^ 2 * c := by
        field_simp [ne_of_gt h1mt]
      rw [hcancel] at hmul
      nlinarith
    have hb0 : b = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · let t : ℝ := min (1 / 2) ((-b) / (2 * (|c| + 1)))
        have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
        have ht_lt1 : |t| < 1 := by
          rw [abs_of_pos ht_pos]; exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        have ht_le : t ≤ (-b) / (2 * (|c| + 1)) := min_le_right _ _
        have h1 : t * (|c| + 1) ≤ (-b) / 2 := by
          have := mul_le_mul_of_nonneg_right ht_le (show 0 ≤ 2 * (|c| + 1) by positivity)
          have hcan : (-b) / (2 * (|c| + 1)) * (2 * (|c| + 1)) = -b := by
            field_simp [show (2 : ℝ) * (|c| + 1) ≠ 0 by positivity]
          rw [hcan] at this; linarith
        have htc : t * c ≤ t * |c| := mul_le_mul_of_nonneg_left (le_abs_self c) (le_of_lt ht_pos)
        have hneg : t * c + b < 0 := by linarith
        have hprod := halg t ht_lt1
        nlinarith
      · let t : ℝ := -min (1 / 2) (b / (2 * (|c| + 1)))
        have ht_neg : t < 0 := neg_lt_zero.mpr (lt_min (by norm_num) (div_pos hgt (by positivity)))
        have ht_lt1 : |t| < 1 := by
          rw [abs_neg, abs_of_pos (lt_min (by norm_num) (div_pos hgt (by positivity)))]
          exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        have ht_le : -t ≤ b / (2 * (|c| + 1)) := by simp only [t, neg_neg]; exact min_le_right _ _
        have h1 : (-t) * (|c| + 1) ≤ b / 2 := by
          have := mul_le_mul_of_nonneg_right ht_le (show 0 ≤ 2 * (|c| + 1) by positivity)
          have hcan : b / (2 * (|c| + 1)) * (2 * (|c| + 1)) = b := by
            field_simp [show (2 : ℝ) * (|c| + 1) ≠ 0 by positivity]
          rw [hcan] at this; linarith
        have htc : (-t) * c ≤ (-t) * |c| :=
          mul_le_mul_of_nonneg_left (le_abs_self c) (by linarith)
        have hpos : 0 < t * c + b := by linarith
        have hprod := halg t ht_lt1
        nlinarith
    exact Complex.ext hb0 (hreal_tr H hH)
  refine ⟨fun j => ?_, fun k => ?_⟩
  · apply hstep (kron (pauli j) 1)
    · rw [Matrix.IsHermitian, kron_conjTranspose, (pauli_isHermitian j).eq, Matrix.conjTranspose_one]
    · rw [kron_mul, pauli_mul_self, Matrix.mul_one, kron_one]
    · intro t ht
      have h1mt : 0 < 1 - t ^ 2 := by nlinarith [abs_lt.mp ht]
      let r : ℝ := (Real.sqrt (1 - t ^ 2))⁻¹
      let A : M2 := (r : ℂ) • ((1 : M2) + (t : ℂ) • pauli j)
      have hAdet : A.det = 1 := by
        simp only [A, Matrix.det_smul, Fintype.card_fin, det_one_add_smul_pauli]
        norm_cast
        rw [inv_pow, Real.sq_sqrt (le_of_lt h1mt), inv_mul_cancel₀ (ne_of_gt h1mt)]
      have hAh : Aᴴ = A := by
        simp only [A, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
          Matrix.conjTranspose_one, (pauli_isHermitian j).eq, Complex.star_def, Complex.conj_ofReal]
      have hkron_eq : kron A 1 = (r : ℂ) • (1 + (t : ℂ) • kron (pauli j) 1) := by
        ext ⟨i₁, i₂⟩ ⟨k₁, k₂⟩
        simp only [A, kron, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul,
          Prod.mk.injEq]
        by_cases h1 : i₁ = k₁ <;> by_cases h2 : i₂ = k₂ <;> simp [h1, h2]
      have h := hmin A 1 hAdet Matrix.det_one
      rw [kron_conjTranspose, hAh, Matrix.conjTranspose_one, hkron_eq, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, smul_smul] at h
      have hr2 : (r : ℂ) * (r : ℂ) = (((1 - t ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) := by
        norm_cast
        rw [← sq, inv_pow, Real.sq_sqrt (le_of_lt h1mt)]
      rw [hr2] at h
      exact h
  · apply hstep (kron 1 (pauli k))
    · rw [Matrix.IsHermitian, kron_conjTranspose, (pauli_isHermitian k).eq, Matrix.conjTranspose_one]
    · rw [kron_mul, pauli_mul_self, Matrix.mul_one, kron_one]
    · intro t ht
      have h1mt : 0 < 1 - t ^ 2 := by nlinarith [abs_lt.mp ht]
      let r : ℝ := (Real.sqrt (1 - t ^ 2))⁻¹
      let B : M2 := (r : ℂ) • ((1 : M2) + (t : ℂ) • pauli k)
      have hBdet : B.det = 1 := by
        simp only [B, Matrix.det_smul, Fintype.card_fin, det_one_add_smul_pauli]
        norm_cast
        rw [inv_pow, Real.sq_sqrt (le_of_lt h1mt), inv_mul_cancel₀ (ne_of_gt h1mt)]
      have hBh : Bᴴ = B := by
        simp only [B, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
          Matrix.conjTranspose_one, (pauli_isHermitian k).eq, Complex.star_def, Complex.conj_ofReal]
      have hkron_eq : kron 1 B = (r : ℂ) • (1 + (t : ℂ) • kron 1 (pauli k)) := by
        ext ⟨i₁, i₂⟩ ⟨k₁, k₂⟩
        simp only [B, kron, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul,
          Prod.mk.injEq]
        by_cases h1 : i₁ = k₁ <;> by_cases h2 : i₂ = k₂ <;> simp [h1, h2]
      have h := hmin 1 B Matrix.det_one hBdet
      rw [kron_conjTranspose, hBh, Matrix.conjTranspose_one, hkron_eq, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, smul_smul] at h
      have hr2 : (r : ℂ) * (r : ℂ) = (((1 - t ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) := by
        norm_cast
        rw [← sq, inv_pow, Real.sq_sqrt (le_of_lt h1mt)]
      rw [hr2] at h
      exact h

private def pauli4 : Fin 4 → M2
  | 0 => 1
  | 1 => pauli 0
  | 2 => pauli 1
  | 3 => pauli 2

private lemma pauli4_completeness (a b c d : Fin 2) :
    ∑ α : Fin 4, pauli4 α a b * pauli4 α c d = if a = d ∧ b = c then 2 else 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [pauli4, pauli, Fin.sum_univ_four] <;> ring

private lemma pauli_expansion {P₀ : M4} (hP₀ : P₀.IsHermitian)
    (hL : ∀ j : Fin 3, (kron (pauli j) 1 * P₀).trace = 0)
    (hR : ∀ k : Fin 3, (kron 1 (pauli k) * P₀).trace = 0) :
    P₀ = (1 / 4 : ℂ) • ((P₀.trace.re : ℂ) • (1 : M4) +
      ∑ j : Fin 3, ∑ k : Fin 3,
        (((kron (pauli j) (pauli k) * P₀).trace.re : ℝ) : ℂ) • kron (pauli j) (pauli k)) := by
  have hreal : ∀ (H : M4), H.IsHermitian → ((H * P₀).trace.re : ℂ) = (H * P₀).trace := by
    intro H hH
    have hconj : star (H * P₀).trace = (H * P₀).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hH.eq, hP₀.eq,
        Matrix.trace_mul_comm]
    rw [Complex.star_def, Complex.conj_eq_iff_im] at hconj
    exact Complex.ext rfl (by simp [hconj])
  have htr_re : (P₀.trace.re : ℂ) = P₀.trace := by
    have := hreal 1 Matrix.isHermitian_one
    simpa using this
  have hjk_re : ∀ j k : Fin 3,
      (((kron (pauli j) (pauli k) * P₀).trace.re : ℝ) : ℂ) = (kron (pauli j) (pauli k) * P₀).trace := by
    intro j k
    apply hreal
    rw [Matrix.IsHermitian, kron_conjTranspose, (pauli_isHermitian j).eq, (pauli_isHermitian k).eq]
  rw [htr_re]
  simp_rw [hjk_re]
  have hfull : ∑ α : Fin 4, ∑ β : Fin 4,
      (kron (pauli4 α) (pauli4 β) * P₀).trace • kron (pauli4 α) (pauli4 β) = (4 : ℂ) • P₀ := by
    ext ⟨i₁, i₂⟩ ⟨k₁, k₂⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, kron]
    have hrearr :
        ∑ α : Fin 4, ∑ β : Fin 4,
          (∑ x : Q2, ∑ y : Q2,
            pauli4 α x.1 y.1 * pauli4 β x.2 y.2 * P₀ y x) *
            (pauli4 α i₁ k₁ * pauli4 β i₂ k₂) =
        ∑ x : Q2, ∑ y : Q2,
          P₀ y x *
            (∑ α : Fin 4, pauli4 α x.1 y.1 * pauli4 α i₁ k₁) *
            (∑ β : Fin 4, pauli4 β x.2 y.2 * pauli4 β i₂ k₂) := by
      have h1 : ∀ α β : Fin 4,
          (∑ x : Q2, ∑ y : Q2, pauli4 α x.1 y.1 * pauli4 β x.2 y.2 * P₀ y x) *
            (pauli4 α i₁ k₁ * pauli4 β i₂ k₂) =
          ∑ x : Q2, ∑ y : Q2,
            P₀ y x * (pauli4 α x.1 y.1 * pauli4 α i₁ k₁) * (pauli4 β x.2 y.2 * pauli4 β i₂ k₂) := by
        intro α β
        simp only [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      simp_rw [h1]
      trans ∑ α : Fin 4, ∑ x : Q2, ∑ y : Q2, ∑ β : Fin 4,
          P₀ y x * (pauli4 α x.1 y.1 * pauli4 α i₁ k₁) * (pauli4 β x.2 y.2 * pauli4 β i₂ k₂)
      · refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      trans ∑ x : Q2, ∑ y : Q2, ∑ α : Fin 4, ∑ β : Fin 4,
          P₀ y x * (pauli4 α x.1 y.1 * pauli4 α i₁ k₁) * (pauli4 β x.2 y.2 * pauli4 β i₂ k₂)
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    rw [hrearr]
    simp_rw [pauli4_completeness]
    have hterm : ∀ x y : Q2,
        P₀ y x * (if x.1 = k₁ ∧ y.1 = i₁ then (2 : ℂ) else 0) *
          (if x.2 = k₂ ∧ y.2 = i₂ then (2 : ℂ) else 0) =
        if y = (i₁, i₂) then if x = (k₁, k₂) then 4 * P₀ y x else 0 else 0 := by
      intro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
      by_cases h1 : x₁ = k₁ <;> by_cases h2 : y₁ = i₁ <;>
        by_cases h3 : x₂ = k₂ <;> by_cases h4 : y₂ = i₂ <;>
        simp [h1, h2, h3, h4]
      ring
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hred : ∑ α : Fin 4, ∑ β : Fin 4,
      (kron (pauli4 α) (pauli4 β) * P₀).trace • kron (pauli4 α) (pauli4 β) =
      P₀.trace • (1 : M4) +
      ∑ j : Fin 3, ∑ k : Fin 3, (kron (pauli j) (pauli k) * P₀).trace • kron (pauli j) (pauli k) := by
    simp only [Fin.sum_univ_four, Fin.sum_univ_three, pauli4, kron_one, Matrix.one_mul,
      hL 0, hL 1, hL 2, hR 0, hR 1, hR 2, zero_smul, add_zero, zero_add]
    abel
  rw [hred] at hfull
  rw [hfull, smul_smul]
  norm_num

/-! #### Real 3×3 SVD in SO(3) and algebraic SU(2) → SO(3) lift -/

private abbrev R3 := Matrix (Fin 3) (Fin 3) ℝ

private def cross3 (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

private lemma cross3_dot_left (a b : Fin 3 → ℝ) : cross3 a b ⬝ᵥ a = 0 := by
  simp [dotProduct, cross3, Fin.sum_univ_three]; ring

private lemma cross3_dot_right (a b : Fin 3 → ℝ) : cross3 a b ⬝ᵥ b = 0 := by
  simp [dotProduct, cross3, Fin.sum_univ_three]; ring

private lemma cross3_norm_sq (a b : Fin 3 → ℝ) :
    cross3 a b ⬝ᵥ cross3 a b = (a ⬝ᵥ a) * (b ⬝ᵥ b) - (a ⬝ᵥ b) ^ 2 := by
  simp [dotProduct, cross3, Fin.sum_univ_three]; ring

private lemma det_cols_cross3 (a b : Fin 3 → ℝ) :
    (Matrix.of fun i (j : Fin 3) => match j with | 0 => a i | 1 => b i | 2 => cross3 a b i).det =
      cross3 a b ⬝ᵥ cross3 a b := by
  simp [Matrix.det_fin_three, dotProduct, cross3, Fin.sum_univ_three]; ring

private lemma exists_unit_perp (u : Fin 3 → ℝ) (_hu : u ⬝ᵥ u = 1) :
    ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ u ⬝ᵥ v = 0 := by
  by_cases h01 : u 0 ^ 2 + u 1 ^ 2 = 0
  · refine ⟨![1, 0, 0], by simp [dotProduct, Fin.sum_univ_three], ?_⟩
    have hu0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    simp [dotProduct, Fin.sum_univ_three, hu0]
  · have hpos : 0 < u 0 ^ 2 + u 1 ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm h01)
    let r := Real.sqrt (u 0 ^ 2 + u 1 ^ 2)
    have hr : r ^ 2 = u 0 ^ 2 + u 1 ^ 2 := Real.sq_sqrt (le_of_lt hpos)
    have hr_ne : r ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    refine ⟨![-u 1 / r, u 0 / r, 0], ?_, ?_⟩
    · simp [dotProduct, Fin.sum_univ_three]
      field_simp [hr_ne]
      linarith
    · simp [dotProduct, Fin.sum_univ_three]
      ring

private lemma exists_so3_of_orth_cols (w : Fin 3 → Fin 3 → ℝ)
    (horth : ∀ j k : Fin 3, j ≠ k → w j ⬝ᵥ w k = 0) :
    ∃ (O : R3) (d : Fin 3 → ℝ), Oᵀ * O = 1 ∧ O.det = 1 ∧
      ∀ k : Fin 3, w k = d k • (fun i => O i k) := by
  -- Helper: from an orthonormal triple u₀, u₁, u₂ with det = 1, build O
  have hmk : ∀ (u : Fin 3 → Fin 3 → ℝ),
      (∀ j k : Fin 3, u j ⬝ᵥ u k = if j = k then 1 else 0) →
      (Matrix.of fun i j => u j i).det = 1 →
      (∀ k : Fin 3, ∃ d : ℝ, w k = d • u k) →
      ∃ (O : R3) (d : Fin 3 → ℝ), Oᵀ * O = 1 ∧ O.det = 1 ∧
        ∀ k : Fin 3, w k = d k • (fun i => O i k) := by
    intro u hu hdet hd
    choose d hd using hd
    refine ⟨Matrix.of fun i j => u j i, d, ?_, hdet, hd⟩
    ext j k
    simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.one_apply] using hu j k
  -- Helper: if u₀, u₁, u₂ is an orthonormal basis, any x ⊥ u_a, u_b is a multiple of u_c
  have hspan : ∀ (u : Fin 3 → Fin 3 → ℝ),
      (∀ j k : Fin 3, u j ⬝ᵥ u k = if j = k then 1 else 0) →
      ∀ (x : Fin 3 → ℝ), x = (u 0 ⬝ᵥ x) • u 0 + (u 1 ⬝ᵥ x) • u 1 + (u 2 ⬝ᵥ x) • u 2 := by
    intro u hu x
    let Q : R3 := Matrix.of fun i j => u j i
    have hQ : Qᵀ * Q = 1 := by
      ext j k
      simpa [Q, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.one_apply] using hu j k
    have hQ' : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
    have hx : (Q * Qᵀ).mulVec x = x := by rw [hQ', Matrix.one_mulVec]
    ext i
    have hi := congrFun hx i
    simp only [Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Q,
      Matrix.of_apply, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith
  -- Helper: given unit a, b with a ⊥ b, build orthonormal triple with det = 1
  have hnorm_unit : ∀ (v : Fin 3 → ℝ), v ⬝ᵥ v ≠ 0 →
      ∃ (u : Fin 3 → ℝ) (r : ℝ), u ⬝ᵥ u = 1 ∧ v = r • u ∧ r ≠ 0 := by
    intro v hv
    have hpos : 0 < v ⬝ᵥ v := by
      have hge : 0 ≤ v ⬝ᵥ v := by
        simp only [dotProduct, Fin.sum_univ_three]
        nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
      exact lt_of_le_of_ne hge (Ne.symm hv)
    let r := Real.sqrt (v ⬝ᵥ v)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
    refine ⟨r⁻¹ • v, r, ?_, ?_, ne_of_gt hr_pos⟩
    · simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
      have hsq : r ^ 2 = v 0 * v 0 + v 1 * v 1 + v 2 * v 2 := by
        rw [show r ^ 2 = v ⬝ᵥ v from Real.sq_sqrt (le_of_lt hpos)]
        simp [dotProduct, Fin.sum_univ_three]
      field_simp [ne_of_gt hr_pos]
      linarith
    · ext i; simp only [Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hr_pos), one_mul]
  have hzero_vec : ∀ (v : Fin 3 → ℝ), v ⬝ᵥ v = 0 → v = 0 := by
    intro v hv
    simp only [dotProduct, Fin.sum_univ_three] at hv
    ext i; fin_cases i <;> simp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  -- Build a unit triple (u 0, u 1, u 2) by picking unit directions for nonzero w k
  by_cases h0 : w 0 ⬝ᵥ w 0 = 0
  · have hw0 : w 0 = 0 := hzero_vec _ h0
    by_cases h1 : w 1 ⬝ᵥ w 1 = 0
    · have hw1 : w 1 = 0 := hzero_vec _ h1
      by_cases h2 : w 2 ⬝ᵥ w 2 = 0
      · have hw2 : w 2 = 0 := hzero_vec _ h2
        refine ⟨1, 0, by simp, Matrix.det_one, fun k => ?_⟩
        fin_cases k <;> simp [hw0, hw1, hw2]
      · obtain ⟨u₂, r₂, hu₂, hw2, _⟩ := hnorm_unit (w 2) h2
        obtain ⟨u₀, hu₀, h02⟩ := exists_unit_perp u₂ hu₂
        let u₁ := cross3 u₂ u₀
        have hu₁ : u₁ ⬝ᵥ u₁ = 1 := by
          rw [cross3_norm_sq, hu₂, hu₀, h02]; norm_num
        have h12 : u₁ ⬝ᵥ u₂ = 0 := cross3_dot_left u₂ u₀
        have h10 : u₁ ⬝ᵥ u₀ = 0 := cross3_dot_right u₂ u₀
        have h21 : u₂ ⬝ᵥ u₁ = 0 := by rw [dotProduct_comm, h12]
        have h01 : u₀ ⬝ᵥ u₁ = 0 := by rw [dotProduct_comm, h10]
        have h20 : u₂ ⬝ᵥ u₀ = 0 := h02
        have h02' : u₀ ⬝ᵥ u₂ = 0 := by rw [dotProduct_comm, h02]
        apply hmk ![u₀, u₁, u₂]
        · intro j k; fin_cases j <;> fin_cases k <;>
            simp [hu₀, hu₁, hu₂, h01, h10, h02', h20, h12, h21]
        · have hdet := det_cols_cross3 u₂ u₀
          rw [show cross3 u₂ u₀ ⬝ᵥ cross3 u₂ u₀ = 1 from hu₁] at hdet
          rw [← hdet]
          simp [Matrix.det_fin_three, u₁]; ring
        · intro k; fin_cases k
          · exact ⟨0, by simp [hw0]⟩
          · exact ⟨0, by simp [hw1]⟩
          · exact ⟨r₂, by simpa using hw2⟩
    · obtain ⟨u₁, r₁, hu₁, hw1, hr1⟩ := hnorm_unit (w 1) h1
      by_cases h2 : w 2 ⬝ᵥ w 2 = 0
      · have hw2 : w 2 = 0 := hzero_vec _ h2
        obtain ⟨u₂, hu₂, h12⟩ := exists_unit_perp u₁ hu₁
        let u₀ := cross3 u₁ u₂
        have hu₀ : u₀ ⬝ᵥ u₀ = 1 := by rw [cross3_norm_sq, hu₁, hu₂, h12]; norm_num
        have h01 : u₀ ⬝ᵥ u₁ = 0 := cross3_dot_left u₁ u₂
        have h02 : u₀ ⬝ᵥ u₂ = 0 := cross3_dot_right u₁ u₂
        apply hmk ![u₀, u₁, u₂]
        · intro j k; fin_cases j <;> fin_cases k <;>
            simp [hu₀, hu₁, hu₂, h01, h02, h12, dotProduct_comm u₁ u₀, dotProduct_comm u₂ u₀,
              dotProduct_comm u₂ u₁]
        · have hdet := det_cols_cross3 u₁ u₂
          rw [show cross3 u₁ u₂ ⬝ᵥ cross3 u₁ u₂ = 1 from hu₀] at hdet
          rw [← hdet]
          simp [Matrix.det_fin_three, u₀]; ring
        · intro k; fin_cases k
          · exact ⟨0, by simp [hw0]⟩
          · exact ⟨r₁, by simpa using hw1⟩
          · exact ⟨0, by simp [hw2]⟩
      · obtain ⟨u₂, r₂, hu₂, hw2, hr2⟩ := hnorm_unit (w 2) h2
        have h12 : u₁ ⬝ᵥ u₂ = 0 := by
          have h := horth 1 2 (by decide)
          rw [hw1, hw2, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h
          rcases mul_eq_zero.mp h with h1' | h2'
          · exact absurd h1' hr1
          · exact (mul_eq_zero.mp h2').resolve_left hr2
        let u₀ := cross3 u₁ u₂
        have hu₀ : u₀ ⬝ᵥ u₀ = 1 := by rw [cross3_norm_sq, hu₁, hu₂, h12]; norm_num
        have h01 : u₀ ⬝ᵥ u₁ = 0 := cross3_dot_left u₁ u₂
        have h02 : u₀ ⬝ᵥ u₂ = 0 := cross3_dot_right u₁ u₂
        apply hmk ![u₀, u₁, u₂]
        · intro j k; fin_cases j <;> fin_cases k <;>
            simp [hu₀, hu₁, hu₂, h01, h02, h12, dotProduct_comm u₁ u₀, dotProduct_comm u₂ u₀,
              dotProduct_comm u₂ u₁]
        · have hdet := det_cols_cross3 u₁ u₂
          rw [show cross3 u₁ u₂ ⬝ᵥ cross3 u₁ u₂ = 1 from hu₀] at hdet
          rw [← hdet]
          simp [Matrix.det_fin_three, u₀]; ring
        · intro k; fin_cases k
          · exact ⟨0, by simp [hw0]⟩
          · exact ⟨r₁, by simpa using hw1⟩
          · exact ⟨r₂, by simpa using hw2⟩
  · obtain ⟨u₀, r₀, hu₀, hw0, hr0⟩ := hnorm_unit (w 0) h0
    by_cases h1 : w 1 ⬝ᵥ w 1 = 0
    · have hw1 : w 1 = 0 := hzero_vec _ h1
      by_cases h2 : w 2 ⬝ᵥ w 2 = 0
      · have hw2 : w 2 = 0 := hzero_vec _ h2
        obtain ⟨u₁, hu₁, h01⟩ := exists_unit_perp u₀ hu₀
        let u₂ := cross3 u₀ u₁
        have hu₂ : u₂ ⬝ᵥ u₂ = 1 := by rw [cross3_norm_sq, hu₀, hu₁, h01]; norm_num
        have h20 : u₂ ⬝ᵥ u₀ = 0 := cross3_dot_left u₀ u₁
        have h21 : u₂ ⬝ᵥ u₁ = 0 := cross3_dot_right u₀ u₁
        apply hmk ![u₀, u₁, u₂]
        · intro j k; fin_cases j <;> fin_cases k <;>
            simp [hu₀, hu₁, hu₂, h01, h20, h21, dotProduct_comm u₁ u₀, dotProduct_comm u₀ u₂,
              dotProduct_comm u₁ u₂]
        · have hdet := det_cols_cross3 u₀ u₁
          rw [show cross3 u₀ u₁ ⬝ᵥ cross3 u₀ u₁ = 1 from hu₂] at hdet
          rw [← hdet]
          simp [Matrix.det_fin_three, u₂]
        · intro k; fin_cases k
          · exact ⟨r₀, by simpa using hw0⟩
          · exact ⟨0, by simp [hw1]⟩
          · exact ⟨0, by simp [hw2]⟩
      · obtain ⟨u₂, r₂, hu₂, hw2, hr2⟩ := hnorm_unit (w 2) h2
        have h02 : u₀ ⬝ᵥ u₂ = 0 := by
          have h := horth 0 2 (by decide)
          rw [hw0, hw2, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h
          rcases mul_eq_zero.mp h with h1' | h2'
          · exact absurd h1' hr0
          · exact (mul_eq_zero.mp h2').resolve_left hr2
        let u₁ := cross3 u₂ u₀
        have hu₁ : u₁ ⬝ᵥ u₁ = 1 := by
          rw [cross3_norm_sq, hu₂, hu₀, dotProduct_comm, h02]; norm_num
        have h12 : u₁ ⬝ᵥ u₂ = 0 := cross3_dot_left u₂ u₀
        have h10 : u₁ ⬝ᵥ u₀ = 0 := cross3_dot_right u₂ u₀
        apply hmk ![u₀, u₁, u₂]
        · intro j k; fin_cases j <;> fin_cases k <;>
            simp [hu₀, hu₁, hu₂, h02, h10, h12, dotProduct_comm u₂ u₀, dotProduct_comm u₀ u₁,
              dotProduct_comm u₂ u₁]
        · have hdet := det_cols_cross3 u₂ u₀
          rw [show cross3 u₂ u₀ ⬝ᵥ cross3 u₂ u₀ = 1 from hu₁] at hdet
          rw [← hdet]
          simp [Matrix.det_fin_three, u₁]; ring
        · intro k; fin_cases k
          · exact ⟨r₀, by simpa using hw0⟩
          · exact ⟨0, by simp [hw1]⟩
          · exact ⟨r₂, by simpa using hw2⟩
    · obtain ⟨u₁, r₁, hu₁, hw1, hr1⟩ := hnorm_unit (w 1) h1
      have h01 : u₀ ⬝ᵥ u₁ = 0 := by
        have h := horth 0 1 (by decide)
        rw [hw0, hw1, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h
        rcases mul_eq_zero.mp h with h1' | h2'
        · exact absurd h1' hr0
        · exact (mul_eq_zero.mp h2').resolve_left hr1
      let u₂ := cross3 u₀ u₁
      have hu₂ : u₂ ⬝ᵥ u₂ = 1 := by rw [cross3_norm_sq, hu₀, hu₁, h01]; norm_num
      have h20 : u₂ ⬝ᵥ u₀ = 0 := cross3_dot_left u₀ u₁
      have h21 : u₂ ⬝ᵥ u₁ = 0 := cross3_dot_right u₀ u₁
      have horthonorm : ∀ j k : Fin 3, ![u₀, u₁, u₂] j ⬝ᵥ ![u₀, u₁, u₂] k = if j = k then 1 else 0 := by
        intro j k; fin_cases j <;> fin_cases k <;>
          simp [hu₀, hu₁, hu₂, h01, h20, h21, dotProduct_comm u₁ u₀, dotProduct_comm u₀ u₂,
            dotProduct_comm u₁ u₂]
      apply hmk ![u₀, u₁, u₂] horthonorm
      · have hdet := det_cols_cross3 u₀ u₁
        rw [show cross3 u₀ u₁ ⬝ᵥ cross3 u₀ u₁ = 1 from hu₂] at hdet
        rw [← hdet]
        simp [Matrix.det_fin_three, u₂]
      · intro k; fin_cases k
        · exact ⟨r₀, by simpa using hw0⟩
        · exact ⟨r₁, by simpa using hw1⟩
        · refine ⟨u₂ ⬝ᵥ w 2, ?_⟩
          have hsp := hspan ![u₀, u₁, u₂] horthonorm (w 2)
          have h0w2 : u₀ ⬝ᵥ w 2 = 0 := by
            have h := horth 0 2 (by decide)
            rw [hw0, smul_dotProduct, smul_eq_mul] at h
            exact (mul_eq_zero.mp h).resolve_left hr0
          have h1w2 : u₁ ⬝ᵥ w 2 = 0 := by
            have h := horth 1 2 (by decide)
            rw [hw1, smul_dotProduct, smul_eq_mul] at h
            exact (mul_eq_zero.mp h).resolve_left hr1
          simpa [h0w2, h1w2] using hsp

private lemma exists_so3_svd (T : R3) :
    ∃ (O₁ O₂ : R3) (d : Fin 3 → ℝ),
      O₁ᵀ * O₁ = 1 ∧ O₁.det = 1 ∧ O₂ᵀ * O₂ = 1 ∧ O₂.det = 1 ∧
      O₁ᵀ * T * O₂ = Matrix.diagonal d := by
  let S : R3 := Tᵀ * T
  have hS : S.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [S, Matrix.transpose_mul]
  let V : R3 := hS.eigenvectorUnitary
  have hV_orth : Vᵀ * V = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.mem_unitaryGroup_iff'.mp hS.eigenvectorUnitary.2
  have hV_det_sq : V.det * V.det = 1 := by
    have h := congrArg Matrix.det hV_orth
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    exact h
  let O₂ : R3 := if V.det = 1 then V else -V
  have hO₂_orth : O₂ᵀ * O₂ = 1 := by
    by_cases h : V.det = 1 <;> simp [O₂, h, hV_orth]
  have hO₂_det : O₂.det = 1 := by
    by_cases h : V.det = 1
    · simp [O₂, h]
    · simp only [O₂, h, ↓reduceIte, Matrix.det_neg, Fintype.card_fin]
      have hneg : V.det = -1 := by
        rcases eq_or_eq_neg_of_sq_eq_sq V.det 1 (by linarith) with h1 | h2
        · exact absurd h1 h
        · exact h2
      rw [hneg]; norm_num
  have hdiag : O₂ᵀ * (Tᵀ * T) * O₂ = Matrix.diagonal hS.eigenvalues := by
    have hV_diag : Vᵀ * S * V = Matrix.diagonal hS.eigenvalues := by
      have h1 : S = V * Matrix.diagonal hS.eigenvalues * Vᵀ := by
        simpa [V, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
          Matrix.mul_assoc] using hS.spectral_theorem
      calc Vᵀ * S * V
          = Vᵀ * (V * Matrix.diagonal hS.eigenvalues * Vᵀ) * V :=
            congrArg (fun M => Vᵀ * M * V) h1
        _ = (Vᵀ * V) * Matrix.diagonal hS.eigenvalues * (Vᵀ * V) := by simp [Matrix.mul_assoc]
        _ = Matrix.diagonal hS.eigenvalues := by rw [hV_orth, Matrix.one_mul, Matrix.mul_one]
    by_cases h : V.det = 1 <;> simp [O₂, h, S, hV_diag]
  let W : R3 := T * O₂
  let w : Fin 3 → Fin 3 → ℝ := fun k i => W i k
  have horth : ∀ j k : Fin 3, j ≠ k → w j ⬝ᵥ w k = 0 := by
    intro j k hjk
    have h1 : w j ⬝ᵥ w k = (Wᵀ * W) j k := by
      simp [w, Matrix.mul_apply, Matrix.transpose_apply, dotProduct]
    have h2 : Wᵀ * W = O₂ᵀ * (Tᵀ * T) * O₂ := by
      simp [W, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [h1, h2, hdiag, Matrix.diagonal_apply_ne _ hjk]
  obtain ⟨O₁, d, hO₁_orth, hO₁_det, hcols⟩ := exists_so3_of_orth_cols w horth
  refine ⟨O₁, O₂, d, hO₁_orth, hO₁_det, hO₂_orth, hO₂_det, ?_⟩
  have hW_eq : T * O₂ = O₁ * Matrix.diagonal d := by
    ext i k
    have hk := congrFun (hcols k) i
    simpa [W, w, Matrix.mul_diagonal, mul_comm] using hk
  rw [Matrix.mul_assoc, hW_eq, ← Matrix.mul_assoc, hO₁_orth, Matrix.one_mul]

private def su2Z (a b : ℝ) : M2 := !![(a : ℂ) - b * Complex.I, 0; 0, (a : ℂ) + b * Complex.I]
private def su2Y (a b : ℝ) : M2 := !![(a : ℂ), -(b : ℂ); (b : ℂ), (a : ℂ)]
private def so3Z (c s : ℝ) : R3 := !![c, -s, 0; s, c, 0; 0, 0, 1]
private def so3Y (c s : ℝ) : R3 := !![c, 0, s; 0, 1, 0; -s, 0, c]

private lemma su2Z_det {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) : (su2Z a b).det = 1 := by
  simp only [su2Z, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, sub_zero]
  have h' : ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) = 1 := by exact_mod_cast h
  linear_combination h' - (b : ℂ) ^ 2 * Complex.I_sq

private lemma su2Z_unitary {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) : (su2Z a b)ᴴ * su2Z a b = 1 := by
  have h' : ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) = 1 := by exact_mod_cast h
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [su2Z, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;>
    linear_combination h' - (b : ℂ) ^ 2 * Complex.I_sq

private lemma su2Y_det {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) : (su2Y a b).det = 1 := by
  simp only [su2Y, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have h' : ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) = 1 := by exact_mod_cast h
  linear_combination h'

private lemma su2Y_unitary {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) : (su2Y a b)ᴴ * su2Y a b = 1 := by
  have h' : ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) = 1 := by exact_mod_cast h
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [su2Y, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;>
    (first | linear_combination h' | ring)

private lemma su2Z_conj_pauli {a b c s : ℝ} (h1 : a ^ 2 + b ^ 2 = 1)
    (hc : a ^ 2 - b ^ 2 = c) (hs : 2 * a * b = s) (j : Fin 3) :
    su2Z a b * pauli j * (su2Z a b)ᴴ = ∑ k : Fin 3, (so3Z c s k j : ℂ) • pauli k := by
  have h1c : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast h1
  have hcc : (a : ℂ) ^ 2 - (b : ℂ) ^ 2 = c := by exact_mod_cast hc
  have hsc : 2 * (a : ℂ) * b = s := by exact_mod_cast hs
  fin_cases j <;> ext i l <;> fin_cases i <;> fin_cases l <;>
    simp [su2Z, so3Z, pauli, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Fin.sum_univ_three] <;>
    (first
      | linear_combination h1c - (b : ℂ) ^ 2 * Complex.I_sq
      | linear_combination -h1c + (b : ℂ) ^ 2 * Complex.I_sq
      | linear_combination hcc - Complex.I * hsc + (b : ℂ) ^ 2 * Complex.I_sq
      | linear_combination hcc + Complex.I * hsc + (b : ℂ) ^ 2 * Complex.I_sq
      | linear_combination -Complex.I * hcc - hsc +
          (2 * (a : ℂ) * b - (b : ℂ) ^ 2 * Complex.I) * Complex.I_sq
      | linear_combination Complex.I * hcc - hsc +
          (2 * (a : ℂ) * b + (b : ℂ) ^ 2 * Complex.I) * Complex.I_sq)

private lemma su2Y_conj_pauli {a b c s : ℝ} (h1 : a ^ 2 + b ^ 2 = 1)
    (hc : a ^ 2 - b ^ 2 = c) (hs : 2 * a * b = s) (j : Fin 3) :
    su2Y a b * pauli j * (su2Y a b)ᴴ = ∑ k : Fin 3, (so3Y c s k j : ℂ) • pauli k := by
  have h1c : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast h1
  have hcc : (a : ℂ) ^ 2 - (b : ℂ) ^ 2 = c := by exact_mod_cast hc
  have hsc : 2 * (a : ℂ) * b = s := by exact_mod_cast hs
  fin_cases j <;> ext i l <;> fin_cases i <;> fin_cases l <;>
    simp [su2Y, so3Y, pauli, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Fin.sum_univ_three] <;>
    (first
      | linear_combination hcc
      | linear_combination -hcc
      | linear_combination hsc
      | linear_combination -hsc
      | linear_combination Complex.I * h1c
      | linear_combination -Complex.I * h1c
      | ring)

private lemma exists_half_angle (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧ a ^ 2 - b ^ 2 = c ∧ 2 * a * b = s := by
  have hc_ge : -1 ≤ c := by nlinarith [sq_nonneg s]
  have hc_le : c ≤ 1 := by nlinarith [sq_nonneg s]
  let a := Real.sqrt ((1 + c) / 2)
  let b₀ := Real.sqrt ((1 - c) / 2)
  let b := if 0 ≤ s then b₀ else -b₀
  have ha2 : a ^ 2 = (1 + c) / 2 := Real.sq_sqrt (by linarith)
  have hb2 : b ^ 2 = (1 - c) / 2 := by
    by_cases hs : 0 ≤ s
    · simp only [b, hs, ↓reduceIte, b₀]; exact Real.sq_sqrt (by linarith)
    · simp only [b, hs, ↓reduceIte, neg_sq, b₀]; exact Real.sq_sqrt (by linarith)
  have hab2 : (2 * a * b) ^ 2 = s ^ 2 := by
    calc (2 * a * b) ^ 2 = 4 * a ^ 2 * b ^ 2 := by ring
      _ = 4 * ((1 + c) / 2) * ((1 - c) / 2) := by rw [ha2, hb2]
      _ = 1 - c ^ 2 := by ring
      _ = s ^ 2 := by linarith
  refine ⟨a, b, by linarith, by linarith, ?_⟩
  by_cases hs : 0 ≤ s
  · have hnn : 0 ≤ 2 * a * b := by
      simp only [b, hs, ↓reduceIte]; positivity
    nlinarith [sq_nonneg (2 * a * b - s)]
  · push Not at hs
    have hnp : 2 * a * b ≤ 0 := by
      simp only [b, not_le.mpr hs, ↓reduceIte, mul_neg, neg_nonpos]; positivity
    nlinarith [sq_nonneg (2 * a * b - s)]

private lemma exists_su2_lift (O : R3) (hO : Oᵀ * O = 1) (hdet : O.det = 1) :
    ∃ U : M2, U.det = 1 ∧ Uᴴ * U = 1 ∧
      ∀ j : Fin 3, U * pauli j * Uᴴ = ∑ k : Fin 3, (O k j : ℂ) • pauli k := by
  -- Helper: lift a single so3Z or so3Y
  have hliftZ : ∀ c s : ℝ, c ^ 2 + s ^ 2 = 1 →
      ∃ U : M2, U.det = 1 ∧ Uᴴ * U = 1 ∧
        ∀ j : Fin 3, U * pauli j * Uᴴ = ∑ k : Fin 3, (so3Z c s k j : ℂ) • pauli k := by
    intro c s hcs
    obtain ⟨a, b, h1, hc, hs⟩ := exists_half_angle c s hcs
    exact ⟨su2Z a b, su2Z_det h1, su2Z_unitary h1, su2Z_conj_pauli h1 hc hs⟩
  have hliftY : ∀ c s : ℝ, c ^ 2 + s ^ 2 = 1 →
      ∃ U : M2, U.det = 1 ∧ Uᴴ * U = 1 ∧
        ∀ j : Fin 3, U * pauli j * Uᴴ = ∑ k : Fin 3, (so3Y c s k j : ℂ) • pauli k := by
    intro c s hcs
    obtain ⟨a, b, h1, hc, hs⟩ := exists_half_angle c s hcs
    exact ⟨su2Y a b, su2Y_det h1, su2Y_unitary h1, su2Y_conj_pauli h1 hc hs⟩
  -- Helper: compose lifts
  have hcomp : ∀ (O₁ O₂ : R3) (U₁ U₂ : M2),
      U₁.det = 1 → U₁ᴴ * U₁ = 1 →
      (∀ j, U₁ * pauli j * U₁ᴴ = ∑ k, (O₁ k j : ℂ) • pauli k) →
      U₂.det = 1 → U₂ᴴ * U₂ = 1 →
      (∀ j, U₂ * pauli j * U₂ᴴ = ∑ k, (O₂ k j : ℂ) • pauli k) →
      (U₁ * U₂).det = 1 ∧ (U₁ * U₂)ᴴ * (U₁ * U₂) = 1 ∧
      (∀ j, (U₁ * U₂) * pauli j * (U₁ * U₂)ᴴ = ∑ k, ((O₁ * O₂) k j : ℂ) • pauli k) := by
    intro O₁ O₂ U₁ U₂ hd1 hu1 hc1 hd2 hu2 hc2
    refine ⟨by simp [Matrix.det_mul, hd1, hd2], ?_, fun j => ?_⟩
    · calc (U₁ * U₂)ᴴ * (U₁ * U₂) = U₂ᴴ * (U₁ᴴ * U₁) * U₂ := by
            simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hu1, Matrix.mul_one, hu2]
    · calc (U₁ * U₂) * pauli j * (U₁ * U₂)ᴴ
          = U₁ * (U₂ * pauli j * U₂ᴴ) * U₁ᴴ := by
            simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = U₁ * (∑ l : Fin 3, (O₂ l j : ℂ) • pauli l) * U₁ᴴ := by rw [hc2 j]
        _ = ∑ l : Fin 3, (O₂ l j : ℂ) • (U₁ * pauli l * U₁ᴴ) := by
            simp [Matrix.mul_sum, Matrix.sum_mul]
        _ = ∑ l : Fin 3, (O₂ l j : ℂ) • (∑ k : Fin 3, (O₁ k l : ℂ) • pauli k) := by
            simp_rw [hc1]
        _ = ∑ k : Fin 3, ((O₁ * O₂) k j : ℂ) • pauli k := by
            simp only [Finset.smul_sum, smul_smul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Finset.sum_smul]
            congr 1
            simp only [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
            refine Finset.sum_congr rfl fun l _ => mul_comm _ _
  -- Decompose O = so3Z c₁ s₁ * so3Y c₂ s₂ * so3Z c₃ s₃
  have hcol2 : O 0 2 ^ 2 + O 1 2 ^ 2 + O 2 2 ^ 2 = 1 := by
    have h := congrFun (congrFun hO 2) 2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
      Fin.sum_univ_three] at h
    linarith
  let r := Real.sqrt (O 0 2 ^ 2 + O 1 2 ^ 2)
  let c₁ : ℝ := if r = 0 then 1 else O 0 2 / r
  let s₁ : ℝ := if r = 0 then 0 else O 1 2 / r
  have hcs1 : c₁ ^ 2 + s₁ ^ 2 = 1 := by
    by_cases hr : r = 0
    · simp [c₁, s₁, hr]
    · simp only [c₁, s₁, hr, ↓reduceIte]
      have hr2 : r ^ 2 = O 0 2 ^ 2 + O 1 2 ^ 2 := Real.sq_sqrt (by positivity)
      field_simp [hr]; linarith
  have hR1_orth : (so3Z c₁ s₁)ᵀ * so3Z c₁ s₁ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [so3Z, Matrix.mul_apply, Fin.sum_univ_three] <;> linarith
  have hR1_det : (so3Z c₁ s₁).det = 1 := by
    simp [so3Z, Matrix.det_fin_three]; linarith
  let M₁ : R3 := (so3Z c₁ s₁)ᵀ * O
  have hM₁_orth : M₁ᵀ * M₁ = 1 := by
    have hR1' : so3Z c₁ s₁ * (so3Z c₁ s₁)ᵀ = 1 := mul_eq_one_comm.mp hR1_orth
    calc M₁ᵀ * M₁ = Oᵀ * (so3Z c₁ s₁ * (so3Z c₁ s₁)ᵀ) * O := by
          simp [M₁, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hR1', Matrix.mul_one, hO]
  have hM₁_det : M₁.det = 1 := by
    simp [M₁, Matrix.det_mul, Matrix.det_transpose, hR1_det, hdet]
  have hM₁_12 : M₁ 1 2 = 0 := by
    simp only [M₁, so3Z, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    by_cases hr : r = 0
    · have h0 : O 0 2 = 0 := by
        have := Real.sqrt_eq_zero'.mp hr; nlinarith [sq_nonneg (O 0 2), sq_nonneg (O 1 2)]
      have h1 : O 1 2 = 0 := by
        have := Real.sqrt_eq_zero'.mp hr; nlinarith [sq_nonneg (O 0 2), sq_nonneg (O 1 2)]
      simp [c₁, s₁, hr, h0, h1]
    · simp [c₁, s₁, hr]; field_simp [hr]; ring
  let c₂ : ℝ := M₁ 2 2
  let s₂ : ℝ := M₁ 0 2
  have hcs2 : c₂ ^ 2 + s₂ ^ 2 = 1 := by
    have h := congrFun (congrFun hM₁_orth 2) 2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
      Fin.sum_univ_three, hM₁_12] at h
    simp only [c₂, s₂]; linarith
  have hR2_orth : (so3Y c₂ s₂)ᵀ * so3Y c₂ s₂ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [so3Y, Matrix.mul_apply, Fin.sum_univ_three] <;> linarith
  have hR2_det : (so3Y c₂ s₂).det = 1 := by
    simp [so3Y, Matrix.det_fin_three]; linarith
  let M₂ : R3 := (so3Y c₂ s₂)ᵀ * M₁
  have hM₂_orth : M₂ᵀ * M₂ = 1 := by
    have hR2' : so3Y c₂ s₂ * (so3Y c₂ s₂)ᵀ = 1 := mul_eq_one_comm.mp hR2_orth
    calc M₂ᵀ * M₂ = M₁ᵀ * (so3Y c₂ s₂ * (so3Y c₂ s₂)ᵀ) * M₁ := by
          simp [M₂, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hR2', Matrix.mul_one, hM₁_orth]
  have hM₂_orth' : M₂ * M₂ᵀ = 1 := mul_eq_one_comm.mp hM₂_orth
  have hM₂_det : M₂.det = 1 := by
    simp [M₂, Matrix.det_mul, Matrix.det_transpose, hR2_det, hM₁_det]
  have hM₂_02 : M₂ 0 2 = 0 := by
    simp [M₂, so3Y, c₂, s₂, Matrix.mul_apply, Fin.sum_univ_three]; ring
  have hM₂_12 : M₂ 1 2 = 0 := by
    simp [M₂, so3Y, hM₁_12, Matrix.mul_apply, Fin.sum_univ_three]
  have hM₂_22 : M₂ 2 2 = 1 := by
    simp [M₂, so3Y, c₂, s₂, Matrix.mul_apply, Fin.sum_univ_three]
    linarith [hcs2]
  have hM₂_20 : M₂ 2 0 = 0 := by
    have h := congrFun (congrFun hM₂_orth' 2) 2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
      Fin.sum_univ_three, hM₂_22] at h
    nlinarith [sq_nonneg (M₂ 2 0), sq_nonneg (M₂ 2 1)]
  have hM₂_21 : M₂ 2 1 = 0 := by
    have h := congrFun (congrFun hM₂_orth' 2) 2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
      Fin.sum_univ_three, hM₂_22] at h
    nlinarith [sq_nonneg (M₂ 2 0), sq_nonneg (M₂ 2 1)]
  let c₃ : ℝ := M₂ 0 0
  let s₃ : ℝ := M₂ 1 0
  have hcs3 : c₃ ^ 2 + s₃ ^ 2 = 1 := by
    have h := congrFun (congrFun hM₂_orth 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
      Fin.sum_univ_three, hM₂_20] at h
    simp only [c₃, s₃]; linarith
  have hM₂_eq : M₂ = so3Z c₃ s₃ := by
    have h01 : M₂ 0 0 * M₂ 0 1 + M₂ 1 0 * M₂ 1 1 = 0 := by
      have h := congrFun (congrFun hM₂_orth 0) 1
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 1),
        Fin.sum_univ_three, hM₂_20, hM₂_21, mul_zero, add_zero] at h
      exact h
    have hdet2 : M₂ 0 0 * M₂ 1 1 - M₂ 0 1 * M₂ 1 0 = 1 := by
      simp only [Matrix.det_fin_three, hM₂_02, hM₂_12, hM₂_22, hM₂_20, hM₂_21] at hM₂_det
      linarith
    have h01_eq : M₂ 0 1 = -s₃ := by
      have : M₂ 0 1 * (c₃ ^ 2 + s₃ ^ 2) = -s₃ := by
        simp only [c₃, s₃]; linear_combination M₂ 0 0 * h01 - M₂ 1 0 * hdet2
      rw [hcs3, mul_one] at this; exact this
    have h11_eq : M₂ 1 1 = c₃ := by
      have : M₂ 1 1 * (c₃ ^ 2 + s₃ ^ 2) = c₃ := by
        simp only [c₃, s₃]; linear_combination M₂ 1 0 * h01 + M₂ 0 0 * hdet2
      rw [hcs3, mul_one] at this; exact this
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [so3Z, c₃, s₃, hM₂_02, hM₂_12, hM₂_22, hM₂_20, hM₂_21, h01_eq, h11_eq]
  have hO_eq : O = so3Z c₁ s₁ * (so3Y c₂ s₂ * so3Z c₃ s₃) := by
    have hR1' : so3Z c₁ s₁ * (so3Z c₁ s₁)ᵀ = 1 := mul_eq_one_comm.mp hR1_orth
    have hR2' : so3Y c₂ s₂ * (so3Y c₂ s₂)ᵀ = 1 := mul_eq_one_comm.mp hR2_orth
    calc O = (so3Z c₁ s₁ * (so3Z c₁ s₁)ᵀ) * O := by rw [hR1', Matrix.one_mul]
      _ = so3Z c₁ s₁ * M₁ := by simp [M₁, Matrix.mul_assoc]
      _ = so3Z c₁ s₁ * ((so3Y c₂ s₂ * (so3Y c₂ s₂)ᵀ) * M₁) := by rw [hR2', Matrix.one_mul]
      _ = so3Z c₁ s₁ * (so3Y c₂ s₂ * M₂) := by simp [M₂, Matrix.mul_assoc]
      _ = so3Z c₁ s₁ * (so3Y c₂ s₂ * so3Z c₃ s₃) := by rw [hM₂_eq]
  obtain ⟨U₁, hd1, hu1, hc1⟩ := hliftZ c₁ s₁ hcs1
  obtain ⟨U₂, hd2, hu2, hc2⟩ := hliftY c₂ s₂ hcs2
  obtain ⟨U₃, hd3, hu3, hc3⟩ := hliftZ c₃ s₃ hcs3
  obtain ⟨hd23, hu23, hc23⟩ := hcomp _ _ U₂ U₃ hd2 hu2 hc2 hd3 hu3 hc3
  obtain ⟨hd123, hu123, hc123⟩ := hcomp _ _ U₁ (U₂ * U₃) hd1 hu1 hc1 hd23 hu23 hc23
  refine ⟨U₁ * (U₂ * U₃), hd123, hu123, fun j => ?_⟩
  rw [hO_eq]; exact hc123 j

private lemma kron_pauli_00_bell :
    kron (pauli 0) (pauli 0) = -bellProj 0 + bellProj 1 - bellProj 2 + bellProj 3 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [kron, pauli, bellProj, bell, Matrix.vecMulVec_apply, star_invSqrt2] <;>
    (first | linear_combination 2 * invSqrt2_sq | linear_combination -2 * invSqrt2_sq)

private lemma kron_pauli_11_bell :
    kron (pauli 1) (pauli 1) = -bellProj 0 + bellProj 1 + bellProj 2 - bellProj 3 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [kron, pauli, bellProj, bell, Matrix.vecMulVec_apply, star_invSqrt2] <;>
    (first | linear_combination 2 * invSqrt2_sq | linear_combination -2 * invSqrt2_sq)

private lemma kron_pauli_22_bell :
    kron (pauli 2) (pauli 2) = -bellProj 0 - bellProj 1 + bellProj 2 + bellProj 3 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [kron, pauli, bellProj, bell, Matrix.vecMulVec_apply, star_invSqrt2] <;>
    (first | linear_combination 2 * invSqrt2_sq | linear_combination -2 * invSqrt2_sq)

private lemma star_vecMul_eq_star_mulVec (M : M4) (v : Q2 → ℂ) :
    star v ᵥ* M = star (Mᴴ.mulVec v) := by
  ext i
  simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    star_sum, star_mul', mul_comm]

private lemma conj_invSqrt2 : (starRingEnd ℂ) invSqrt2 = invSqrt2 := by
  simpa [Complex.star_def] using star_invSqrt2

private lemma bell_norm_sq (i : Fin 4) : star (bell i) ⬝ᵥ bell i = 1 := by
  fin_cases i <;>
    simp [dotProduct, bell, Fintype.sum_prod_type, Fin.sum_univ_two, conj_invSqrt2] <;>
    linear_combination 2 * invSqrt2_sq

private lemma conj_bellProj_of_mulVec {U : M4} {k l : Fin 4} {c : ℂ}
    (hc : c * star c = 1) (h : U.mulVec (bell k) = c • bell l) :
    U * bellProj k * Uᴴ = bellProj l := by
  have h1 : U * bellProj k * Uᴴ =
      Matrix.vecMulVec (U.mulVec (bell k)) (star (U.mulVec (bell k))) := by
    ext i j
    simp only [bellProj, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
      Matrix.conjTranspose_apply, Pi.star_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [h1, h]
  ext i j
  simp only [bellProj, Matrix.vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul']
  calc c * bell l i * (star c * star (bell l j))
      = (c * star c) * (bell l i * star (bell l j)) := by ring
    _ = bell l i * star (bell l j) := by rw [hc, one_mul]

private lemma bell_conj_i_pauli0 (k : Fin 4) :
    kron (Complex.I • pauli 0) 1 * bellProj k * (kron (Complex.I • pauli 0) 1)ᴴ =
      bellProj (match k with | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1) := by
  fin_cases k
  · refine conj_bellProj_of_mulVec (c := -Complex.I) (by simp) ?_
    ext ⟨i₁, i₂⟩; fin_cases i₁ <;> fin_cases i₂ <;>
      simp [kron, pauli, bell, Matrix.mulVec, dotProduct, Matrix.one_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two]
  · refine conj_bellProj_of_mulVec (c := Complex.I) (by simp) ?_
    ext ⟨i₁, i₂⟩; fin_cases i₁ <;> fin_cases i₂ <;>
      simp [kron, pauli, bell, Matrix.mulVec, dotProduct, Matrix.one_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two]
  · refine conj_bellProj_of_mulVec (c := -Complex.I) (by simp) ?_
    ext ⟨i₁, i₂⟩; fin_cases i₁ <;> fin_cases i₂ <;>
      simp [kron, pauli, bell, Matrix.mulVec, dotProduct, Matrix.one_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two]
  · refine conj_bellProj_of_mulVec (c := Complex.I) (by simp) ?_
    ext ⟨i₁, i₂⟩; fin_cases i₁ <;> fin_cases i₂ <;>
      simp [kron, pauli, bell, Matrix.mulVec, dotProduct, Matrix.one_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two]

private lemma bell_conj_i_pauli1 (k : Fin 4) :
    kron (Complex.I • pauli 1) 1 * bellProj k * (kron (Complex.I • pauli 1) 1)ᴴ =
      bellProj (match k with | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0) := by
  fin_cases k
  · refine conj_bellProj_of_mulVec (c := -1) (by simp) ?_
    ext ⟨i₁, i₂⟩; fin_cases i₁ <;> fin_cases i₂ <;>
      simp [kron, pauli, bell, Matrix.mulVec, dotProduct, Matrix.one_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two]
  · refine conj_bellProj_of_mulVec (c := 1) (by simp) ?_
    ext ⟨i₁, i₂⟩; fin_cases i₁ <;> fin_cases i₂ <;>
      simp [kron, pauli, bell, Matrix.mulVec, dotProduct, Matrix.one_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two]
  · refine conj_bellProj_of_mulVec (c := -1) (by simp) ?_
    ext ⟨i₁, i₂⟩; fin_cases i₁ <;> fin_cases i₂ <;>
      simp [kron, pauli, bell, Matrix.mulVec, dotProduct, Matrix.one_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two]
  · refine conj_bellProj_of_mulVec (c := 1) (by simp) ?_
    ext ⟨i₁, i₂⟩; fin_cases i₁ <;> fin_cases i₂ <;>
      simp [kron, pauli, bell, Matrix.mulVec, dotProduct, Matrix.one_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two]

private lemma bell_conj_i_pauli2 (k : Fin 4) :
    kron (Complex.I • pauli 2) 1 * bellProj k * (kron (Complex.I • pauli 2) 1)ᴴ =
      bellProj (match k with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2) := by
  fin_cases k
  · refine conj_bellProj_of_mulVec (c := Complex.I) (by simp) ?_
    ext ⟨i₁, i₂⟩; fin_cases i₁ <;> fin_cases i₂ <;>
      simp [kron, pauli, bell, Matrix.mulVec, dotProduct, Matrix.one_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two]
  · refine conj_bellProj_of_mulVec (c := Complex.I) (by simp) ?_
    ext ⟨i₁, i₂⟩; fin_cases i₁ <;> fin_cases i₂ <;>
      simp [kron, pauli, bell, Matrix.mulVec, dotProduct, Matrix.one_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two]
  · refine conj_bellProj_of_mulVec (c := Complex.I) (by simp) ?_
    ext ⟨i₁, i₂⟩; fin_cases i₁ <;> fin_cases i₂ <;>
      simp [kron, pauli, bell, Matrix.mulVec, dotProduct, Matrix.one_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two]
  · refine conj_bellProj_of_mulVec (c := Complex.I) (by simp) ?_
    ext ⟨i₁, i₂⟩; fin_cases i₁ <;> fin_cases i₂ <;>
      simp [kron, pauli, bell, Matrix.mulVec, dotProduct, Matrix.one_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two]

private noncomputable def bellSwap01A : M2 := su2Z (Real.sqrt 2)⁻¹ (Real.sqrt 2)⁻¹
private noncomputable def bellSwap01B : M2 := su2Z (Real.sqrt 2)⁻¹ (-(Real.sqrt 2)⁻¹)
private noncomputable def bellSwap12M : M2 := su2Y (Real.sqrt 2)⁻¹ (Real.sqrt 2)⁻¹

private lemma invSqrt2_real_sq : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 + ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 1 := by
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

private lemma bellSwap01A_det : bellSwap01A.det = 1 := su2Z_det invSqrt2_real_sq
private lemma bellSwap01B_det : bellSwap01B.det = 1 := by
  apply su2Z_det; rw [neg_sq]; exact invSqrt2_real_sq
private lemma bellSwap12M_det : bellSwap12M.det = 1 := su2Y_det invSqrt2_real_sq

private lemma bell_conj_swap01 (k : Fin 4) :
    kron bellSwap01A bellSwap01B * bellProj k * (kron bellSwap01A bellSwap01B)ᴴ =
      bellProj (match k with | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 3) := by
  have hs : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = invSqrt2 := rfl
  fin_cases k
  · refine conj_bellProj_of_mulVec (c := -Complex.I) (by simp) ?_
    ext ⟨i₁, i₂⟩; fin_cases i₁ <;> fin_cases i₂ <;>
      simp [bellSwap01A, bellSwap01B, su2Z, kron, bell, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Fin.sum_univ_two, hs] <;>
      (first
        | (left; linear_combination (invSqrt2 ^ 2) * Complex.I_sq + 2 * Complex.I * invSqrt2_sq)
        | linear_combination (invSqrt2 ^ 3) * Complex.I_sq - 2 * Complex.I * invSqrt2 * invSqrt2_sq)
  · refine conj_bellProj_of_mulVec (c := -Complex.I) (by simp) ?_
    ext ⟨i₁, i₂⟩; fin_cases i₁ <;> fin_cases i₂ <;>
      simp [bellSwap01A, bellSwap01B, su2Z, kron, bell, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Fin.sum_univ_two, hs] <;>
      (first
        | (left; linear_combination (invSqrt2 ^ 2) * Complex.I_sq + 2 * Complex.I * invSqrt2_sq)
        | linear_combination (invSqrt2 ^ 3) * Complex.I_sq - 2 * Complex.I * invSqrt2 * invSqrt2_sq)
  · refine conj_bellProj_of_mulVec (c := 1) (by simp) ?_
    ext ⟨i₁, i₂⟩; fin_cases i₁ <;> fin_cases i₂ <;>
      simp [bellSwap01A, bellSwap01B, su2Z, kron, bell, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Fin.sum_univ_two, hs] <;>
      linear_combination -(invSqrt2 ^ 3) * Complex.I_sq + 2 * invSqrt2 * invSqrt2_sq
  · refine conj_bellProj_of_mulVec (c := 1) (by simp) ?_
    ext ⟨i₁, i₂⟩; fin_cases i₁ <;> fin_cases i₂ <;>
      simp [bellSwap01A, bellSwap01B, su2Z, kron, bell, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Fin.sum_univ_two, hs] <;>
      linear_combination -(invSqrt2 ^ 3) * Complex.I_sq + 2 * invSqrt2 * invSqrt2_sq

private lemma bell_conj_swap12 (k : Fin 4) :
    kron bellSwap12M bellSwap12M * bellProj k * (kron bellSwap12M bellSwap12M)ᴴ =
      bellProj (match k with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3) := by
  have hs : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = invSqrt2 := rfl
  fin_cases k
  · refine conj_bellProj_of_mulVec (c := 1) (by simp) ?_
    ext ⟨i₁, i₂⟩; fin_cases i₁ <;> fin_cases i₂ <;>
      simp [bellSwap12M, su2Y, kron, bell, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Fin.sum_univ_two, hs] <;>
      (first
        | linear_combination 2 * invSqrt2 * invSqrt2_sq
        | linear_combination -2 * invSqrt2 * invSqrt2_sq)
  · refine conj_bellProj_of_mulVec (c := -1) (by simp) ?_
    ext ⟨i₁, i₂⟩; fin_cases i₁ <;> fin_cases i₂ <;>
      simp [bellSwap12M, su2Y, kron, bell, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Fin.sum_univ_two, hs] <;>
      (first
        | linear_combination 2 * invSqrt2 * invSqrt2_sq
        | linear_combination -2 * invSqrt2 * invSqrt2_sq)
  · refine conj_bellProj_of_mulVec (c := 1) (by simp) ?_
    ext ⟨i₁, i₂⟩; fin_cases i₁ <;> fin_cases i₂ <;>
      simp [bellSwap12M, su2Y, kron, bell, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Fin.sum_univ_two, hs] <;>
      linear_combination 2 * invSqrt2 * invSqrt2_sq
  · refine conj_bellProj_of_mulVec (c := 1) (by simp) ?_
    ext ⟨i₁, i₂⟩; fin_cases i₁ <;> fin_cases i₂ <;>
      simp [bellSwap12M, su2Y, kron, bell, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Fin.sum_univ_two, hs] <;>
      linear_combination 2 * invSqrt2 * invSqrt2_sq

private lemma bell_quad_bellProj (i j : Fin 4) :
    star (bell i) ⬝ᵥ (bellProj j).mulVec (bell i) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [dotProduct, Matrix.mulVec, bellProj, bell, Matrix.vecMulVec_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, conj_invSqrt2] <;>
    linear_combination (4 * invSqrt2 ^ 2 + 2) * invSqrt2_sq

private lemma rank3_normal_form {P : M4} (hP : P.PosSemidef)
    {ψ : Q2 → ℂ} (hψ_norm : ∑ k : Q2, ‖ψ k‖ ^ 2 = 1)
    (hP_ker : ∀ v : Q2 → ℂ, star v ⬝ᵥ P.mulVec v = 0 ↔ ∃ c : ℂ, v = c • ψ)
    (hψ_ent : ∀ u v : Fin 2 → ℂ, ψ ≠ fun p => u p.1 * v p.2) :
    ∃ (A B : M2) (p : Fin 3 → ℝ) (N : ℝ),
      A.det = 1 ∧ B.det = 1 ∧ 0 < N ∧
      p 1 ≤ p 0 ∧ p 2 ≤ p 1 ∧ 0 < p 2 ∧ p 0 + p 1 + p 2 = 1 ∧
      P = (N : ℂ) • ∑ i : Fin 3, (p i : ℂ) • (kron A B * bellProj i.castSucc * (kron A B)ᴴ) ∧
      Matrix.vecMulVec ψ (star ψ) =
        (((∑ k : Q2, ‖(kron (tildeM A) (tildeM B)).mulVec (bell 3) k‖ ^ 2)⁻¹ : ℝ) : ℂ) •
          (kron (tildeM A) (tildeM B) * bellProj 3 * (kron (tildeM A) (tildeM B))ᴴ) := by
  -- Step 1: Minimize trace over SL(2, ℂ)²
  obtain ⟨A₀, B₀, hA₀, hB₀, hmin⟩ := exists_min_trace_sl2 hP hP_ker hψ_ent
  let P₀ : M4 := kron A₀ B₀ * P * (kron A₀ B₀)ᴴ
  have hP₀_psd : P₀.PosSemidef := by
    simpa [P₀, Matrix.conjTranspose_conjTranspose] using hP.mul_mul_conjTranspose_same (kron A₀ B₀)
  have hP₀_min : ∀ A B : M2, A.det = 1 → B.det = 1 →
      P₀.trace.re ≤ (kron A B * P₀ * (kron A B)ᴴ).trace.re := by
    intro A B hA hB
    have hmul : kron A B * P₀ * (kron A B)ᴴ =
        kron (A * A₀) (B * B₀) * P * (kron (A * A₀) (B * B₀))ᴴ := by
      simp only [P₀, Matrix.mul_assoc, ← kron_mul, ← Matrix.conjTranspose_mul]
    rw [hmul]
    exact hmin (A * A₀) (B * B₀) (by simp [Matrix.det_mul, hA, hA₀])
      (by simp [Matrix.det_mul, hB, hB₀])
  obtain ⟨hL, hR⟩ := zero_local_traces_of_min hP₀_psd.isHermitian hP₀_min
  -- Step 2: Pauli expansion and SO(3) SVD
  let T : R3 := fun j k => (kron (pauli j) (pauli k) * P₀).trace.re
  have hP₀_exp : P₀ = (1 / 4 : ℂ) • ((P₀.trace.re : ℂ) • (1 : M4) +
      ∑ j : Fin 3, ∑ k : Fin 3, (T j k : ℂ) • kron (pauli j) (pauli k)) :=
    pauli_expansion hP₀_psd.isHermitian hL hR
  obtain ⟨O₁, O₂, d, hO₁_orth, hO₁_det, hO₂_orth, hO₂_det, hSVD⟩ := exists_so3_svd T
  obtain ⟨U₁, hU₁_det, hU₁_unit, hU₁_pauli⟩ := exists_su2_lift O₁ hO₁_orth hO₁_det
  obtain ⟨U₂, hU₂_det, hU₂_unit, hU₂_pauli⟩ := exists_su2_lift O₂ hO₂_orth hO₂_det
  have hU₁_conj_pauli : ∀ j : Fin 3, U₁ᴴ * pauli j * U₁ = ∑ l : Fin 3, (O₁ j l : ℂ) • pauli l := by
    intro j
    have hO₁' : O₁ * O₁ᵀ = 1 := mul_eq_one_comm.mp hO₁_orth
    have hU₁' : U₁ * U₁ᴴ = 1 := mul_eq_one_comm.mp hU₁_unit
    have hlin : ∑ l : Fin 3, (O₁ j l : ℂ) • (U₁ * pauli l * U₁ᴴ) = pauli j := by
      simp_rw [hU₁_pauli]
      simp only [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      have hcoeff : ∀ k : Fin 3, ∑ l : Fin 3, (O₁ j l : ℂ) * (O₁ k l : ℂ) = if j = k then 1 else 0 := by
        intro k
        have h := congrFun (congrFun hO₁' j) k
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
        have h' : ((∑ l : Fin 3, O₁ j l * O₁ k l : ℝ) : ℂ) = ((if j = k then (1 : ℝ) else 0 : ℝ) : ℂ) :=
          congrArg Complex.ofReal h
        simpa [Complex.ofReal_sum, Complex.ofReal_mul, apply_ite Complex.ofReal] using h'
      trans ∑ k : Fin 3, (if j = k then (1 : ℂ) else 0) • pauli k
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_smul, hcoeff k]
      · simp
    calc U₁ᴴ * pauli j * U₁
        = U₁ᴴ * (∑ l : Fin 3, (O₁ j l : ℂ) • (U₁ * pauli l * U₁ᴴ)) * U₁ := by rw [hlin]
      _ = ∑ l : Fin 3, (O₁ j l : ℂ) • ((U₁ᴴ * U₁) * pauli l * (U₁ᴴ * U₁)) := by
          simp [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
      _ = ∑ l : Fin 3, (O₁ j l : ℂ) • pauli l := by
          simp [hU₁_unit]
  have hU₂_conj_pauli : ∀ k : Fin 3, U₂ᴴ * pauli k * U₂ = ∑ m : Fin 3, (O₂ k m : ℂ) • pauli m := by
    intro k
    have hO₂' : O₂ * O₂ᵀ = 1 := mul_eq_one_comm.mp hO₂_orth
    have hlin : ∑ m : Fin 3, (O₂ k m : ℂ) • (U₂ * pauli m * U₂ᴴ) = pauli k := by
      simp_rw [hU₂_pauli]
      simp only [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      have hcoeff : ∀ l : Fin 3, ∑ m : Fin 3, (O₂ k m : ℂ) * (O₂ l m : ℂ) = if k = l then 1 else 0 := by
        intro l
        have h := congrFun (congrFun hO₂' k) l
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
        have h' : ((∑ m : Fin 3, O₂ k m * O₂ l m : ℝ) : ℂ) = ((if k = l then (1 : ℝ) else 0 : ℝ) : ℂ) :=
          congrArg Complex.ofReal h
        simpa [Complex.ofReal_sum, Complex.ofReal_mul, apply_ite Complex.ofReal] using h'
      trans ∑ l : Fin 3, (if k = l then (1 : ℂ) else 0) • pauli l
      · refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.sum_smul, hcoeff l]
      · simp
    calc U₂ᴴ * pauli k * U₂
        = U₂ᴴ * (∑ m : Fin 3, (O₂ k m : ℂ) • (U₂ * pauli m * U₂ᴴ)) * U₂ := by rw [hlin]
      _ = ∑ m : Fin 3, (O₂ k m : ℂ) • ((U₂ᴴ * U₂) * pauli m * (U₂ᴴ * U₂)) := by
          simp [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
      _ = ∑ m : Fin 3, (O₂ k m : ℂ) • pauli m := by
          simp [hU₂_unit]
  -- Step 3: Conjugate P₀ by U₁ᴴ ⊗ U₂ᴴ to get Bell-diagonal P₁
  let A₁ : M2 := U₁ᴴ * A₀
  let B₁ : M2 := U₂ᴴ * B₀
  have hA₁_det : A₁.det = 1 := by
    simp [A₁, Matrix.det_mul, Matrix.det_conjTranspose, hU₁_det, hA₀]
  have hB₁_det : B₁.det = 1 := by
    simp [B₁, Matrix.det_mul, Matrix.det_conjTranspose, hU₂_det, hB₀]
  let P₁ : M4 := kron A₁ B₁ * P * (kron A₁ B₁)ᴴ
  have hP₁_eq_conj : P₁ = kron U₁ᴴ U₂ᴴ * P₀ * (kron U₁ᴴ U₂ᴴ)ᴴ := by
    simp only [P₁, P₀, A₁, B₁, Matrix.mul_assoc, ← kron_mul, ← Matrix.conjTranspose_mul]
  have hP₁_diag : P₁ = (1 / 4 : ℂ) • ((P₀.trace.re : ℂ) • (1 : M4) +
      ∑ l : Fin 3, (d l : ℂ) • kron (pauli l) (pauli l)) := by
    conv_lhs => rw [hP₁_eq_conj, hP₀_exp]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, Matrix.mul_sum, Matrix.sum_mul]
    congr 1
    have h1 : kron U₁ᴴ U₂ᴴ * (kron U₁ᴴ U₂ᴴ)ᴴ = 1 := by
      rw [kron_conjTranspose, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose,
        kron_mul, hU₁_unit, hU₂_unit, kron_one]
    rw [h1]
    congr 1
    have hconj_jk : ∀ j k : Fin 3,
        kron U₁ᴴ U₂ᴴ * kron (pauli j) (pauli k) * (kron U₁ᴴ U₂ᴴ)ᴴ =
        ∑ l : Fin 3, ∑ m : Fin 3, ((O₁ j l * O₂ k m : ℝ) : ℂ) • kron (pauli l) (pauli m) := by
      intro j k
      rw [kron_conjTranspose, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose,
        kron_mul, kron_mul, hU₁_conj_pauli j, hU₂_conj_pauli k]
      ext ⟨i₁, i₂⟩ ⟨k₁, k₂⟩
      simp only [kron, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    -- Swap sums so l, m are outer and j, k are inner
    trans ∑ l : Fin 3, ∑ m : Fin 3,
        (((O₁ᵀ * T * O₂) l m : ℝ) : ℂ) • kron (pauli l) (pauli m)
    · calc ∑ j : Fin 3, ∑ k : Fin 3,
            (T j k : ℂ) • (kron U₁ᴴ U₂ᴴ * kron (pauli j) (pauli k) * (kron U₁ᴴ U₂ᴴ)ᴴ)
          = ∑ j : Fin 3, ∑ k : Fin 3,
              (T j k : ℂ) • ∑ l : Fin 3, ∑ m : Fin 3,
                ((O₁ j l * O₂ k m : ℝ) : ℂ) • kron (pauli l) (pauli m) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
            rw [hconj_jk j k]
        _ = ∑ l : Fin 3, ∑ m : Fin 3,
              (((O₁ᵀ * T * O₂) l m : ℝ) : ℂ) • kron (pauli l) (pauli m) := by
            ext a b
            simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
              Matrix.mul_apply, Matrix.transpose_apply, Complex.ofReal_add,
              Complex.ofReal_mul, Fin.sum_univ_three]
            ring
    · rw [hSVD]
      simp only [Matrix.diagonal_apply, apply_ite Complex.ofReal, Complex.ofReal_zero,
        ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  -- Convert P₁ to ∑ i : Fin 4, q i • bellProj i
  let c₀ : ℝ := P₀.trace.re
  let q : Fin 4 → ℝ := ![
    (c₀ - d 0 - d 1 - d 2) / 4,
    (c₀ + d 0 + d 1 - d 2) / 4,
    (c₀ - d 0 + d 1 + d 2) / 4,
    (c₀ + d 0 - d 1 + d 2) / 4]
  have hP₁_bell : P₁ = ∑ i : Fin 4, (q i : ℂ) • bellProj i := by
    rw [hP₁_diag]
    simp only [Fin.sum_univ_three, Fin.sum_univ_four, kron_pauli_00_bell, kron_pauli_11_bell,
      kron_pauli_22_bell, ← bellProj_sum_eq_one]
    ext a b
    simp [q, c₀, smul_eq_mul]
    ring
  -- Step 4: Exactly one q i is 0 and the other three are > 0!
  have hP₁_psd : P₁.PosSemidef := by
    simpa [P₁, Matrix.conjTranspose_conjTranspose] using hP.mul_mul_conjTranspose_same (kron A₁ B₁)
  have hq_nonneg : ∀ i : Fin 4, 0 ≤ q i := by
    intro i
    have h := (posSemidef_iff_re.mp hP₁_psd).2 (bell i)
    rw [hP₁_bell] at h
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
      smul_eq_mul, bell_quad_bellProj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Complex.ofReal_re] at h
    exact h
  have hP₁_ker : ∀ v : Q2 → ℂ, star v ⬝ᵥ P₁.mulVec v = 0 ↔
      ∃ c : ℂ, v = c • (kron (tildeM A₁) (tildeM B₁)).mulVec ψ := by
    intro v
    have hquad : star v ⬝ᵥ P₁.mulVec v =
        star ((kron A₁ B₁)ᴴ.mulVec v) ⬝ᵥ P.mulVec ((kron A₁ B₁)ᴴ.mulVec v) := by
      simp only [P₁, Matrix.mul_assoc]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        star_vecMul_eq_star_mulVec]
    rw [hquad, hP_ker]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨c, ?_⟩
      have hmul := congrArg (kron (tildeM A₁) (tildeM B₁)).mulVec hc
      rw [Matrix.mulVec_mulVec, kron_conjTranspose, kron_mul,
        mul_eq_one_comm.mp (conjTranspose_mul_tildeM hA₁_det),
        mul_eq_one_comm.mp (conjTranspose_mul_tildeM hB₁_det),
        kron_one, Matrix.one_mulVec, Matrix.mulVec_smul] at hmul
      exact hmul
    · rintro ⟨c, rfl⟩
      refine ⟨c, ?_⟩
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, kron_conjTranspose, kron_mul,
        conjTranspose_mul_tildeM hA₁_det, conjTranspose_mul_tildeM hB₁_det, kron_one,
        Matrix.one_mulVec]
  -- At least one q i is 0 (because ψ' := (tildeM A₁ ⊗ tildeM B₁) ψ ≠ 0 is in ker P₁)
  have hq_exists_zero : ∃ i₀ : Fin 4, q i₀ = 0 := by
    by_contra hall; push Not at hall
    have hpos : ∀ i : Fin 4, 0 < q i := fun i => lt_of_le_of_ne (hq_nonneg i) (Ne.symm (hall i))
    let ψ₁ : Q2 → ℂ := (kron (tildeM A₁) (tildeM B₁)).mulVec ψ
    have hψ₁_ker : star ψ₁ ⬝ᵥ P₁.mulVec ψ₁ = 0 := (hP₁_ker ψ₁).mpr ⟨1, by simp [ψ₁]⟩
    have hψ₁_ne : ψ₁ ≠ 0 := by
      intro hzero
      have hmul := congrArg (kron A₁ᴴ B₁ᴴ).mulVec hzero
      rw [Matrix.mulVec_mulVec, kron_mul, conjTranspose_mul_tildeM hA₁_det,
        conjTranspose_mul_tildeM hB₁_det, kron_one, Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
      have : ∑ k : Q2, ‖ψ k‖ ^ 2 = 0 := by simp [hmul]
      linarith [hψ_norm]
    have hre := congrArg Complex.re hψ₁_ker
    rw [hP₁_bell, Complex.zero_re] at hre
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
      smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hre
    have hterm_ge : ∀ i : Fin 4, 0 ≤ q i * (star ψ₁ ⬝ᵥ (bellProj i).mulVec ψ₁).re := fun i =>
      mul_nonneg (hq_nonneg i) ((posSemidef_iff_re.mp (vecMulVec_posSemidef (bell i))).2 ψ₁)
    have hsum_eq : ∑ i : Fin 4, (star ψ₁ ⬝ᵥ (bellProj i).mulVec ψ₁).re = ∑ k : Q2, ‖ψ₁ k‖ ^ 2 := by
      have h1 : ∑ i : Fin 4, star ψ₁ ⬝ᵥ (bellProj i).mulVec ψ₁ = star ψ₁ ⬝ᵥ ψ₁ := by
        rw [← dotProduct_sum, ← Matrix.sum_mulVec, Fin.sum_univ_four, bellProj_sum_eq_one,
          Matrix.one_mulVec]
      have h2 := congrArg Complex.re h1
      rw [Complex.re_sum] at h2
      rw [h2]
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hmin_q : 0 < min (min (q 0) (q 1)) (min (q 2) (q 3)) := by
      simp [lt_min_iff, hpos 0, hpos 1, hpos 2, hpos 3]
    have hge_lb : min (min (q 0) (q 1)) (min (q 2) (q 3)) * (∑ k : Q2, ‖ψ₁ k‖ ^ 2) ≤
        ∑ i : Fin 4, q i * (star ψ₁ ⬝ᵥ (bellProj i).mulVec ψ₁).re := by
      rw [← hsum_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      refine mul_le_mul_of_nonneg_right ?_ ((posSemidef_iff_re.mp (vecMulVec_posSemidef (bell i))).2 ψ₁)
      fin_cases i <;> simp [min_le_iff]
    have hψ₁_norm_pos : 0 < ∑ k : Q2, ‖ψ₁ k‖ ^ 2 := by
      obtain ⟨k, hk⟩ : ∃ k, ψ₁ k ≠ 0 := by
        by_contra h; push Not at h; exact hψ₁_ne (funext h)
      exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hk))
        (Finset.single_le_sum (f := fun j => ‖ψ₁ j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ k))
    have : 0 < min (min (q 0) (q 1)) (min (q 2) (q 3)) * (∑ k : Q2, ‖ψ₁ k‖ ^ 2) :=
      mul_pos hmin_q hψ₁_norm_pos
    linarith
  -- At most one q i is 0 (if two were 0, two orthogonal Bell vectors would be in the 1D kernel!)
  obtain ⟨i₀, hi₀⟩ := hq_exists_zero
  have hq_other_pos : ∀ i : Fin 4, i ≠ i₀ → 0 < q i := by
    intro i hi
    rcases lt_or_eq_of_le (hq_nonneg i) with hlt | heq
    · exact hlt
    · exfalso
      have hbell_ker : ∀ j : Fin 4, q j = 0 → star (bell j) ⬝ᵥ P₁.mulVec (bell j) = 0 := by
        intro j hj
        rw [hP₁_bell]
        simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
          smul_eq_mul, bell_quad_bellProj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte, hj, Complex.ofReal_zero]
      obtain ⟨c₁, hc₁⟩ := (hP₁_ker (bell i₀)).mp (hbell_ker i₀ hi₀)
      obtain ⟨c₂, hc₂⟩ := (hP₁_ker (bell i)).mp (hbell_ker i heq.symm)
      have hc₁_ne : c₁ ≠ 0 := by
        intro h0; subst h0; rw [zero_smul] at hc₁
        have h1 : star (bell i₀) ⬝ᵥ bell i₀ = 1 := bell_norm_sq i₀
        rw [hc₁, star_zero, zero_dotProduct] at h1; exact zero_ne_one h1
      have hdep : bell i = (c₂ * c₁⁻¹) • bell i₀ := by
        rw [hc₂, hc₁, smul_smul, mul_assoc, inv_mul_cancel₀ hc₁_ne, mul_one]
      have horth : star (bell i₀) ⬝ᵥ (bellProj i).mulVec (bell i₀) = 0 := by
        rw [bell_quad_bellProj, ite_eq_right_iff]; intro h; exact absurd h.symm hi
      have hinner : star (bell i₀) ⬝ᵥ bell i = 0 := by
        have h0 : star (bell i₀) ⬝ᵥ (bellProj i).mulVec (bell i₀) =
            (star (bell i₀) ⬝ᵥ bell i) * (star (bell i) ⬝ᵥ bell i₀) := by
          simp [bellProj, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum,
            mul_left_comm, mul_comm]
        rw [h0] at horth
        rcases mul_eq_zero.mp horth with h1 | h2
        · exact h1
        · have hstar : star (star (bell i) ⬝ᵥ bell i₀) = star (bell i₀) ⬝ᵥ bell i := by
            simp [dotProduct, star_sum, star_mul', mul_comm]
          rw [← hstar, h2, star_zero]
      have hnorm0 : star (bell i₀) ⬝ᵥ bell i₀ = 1 := bell_norm_sq i₀
      rw [hdep, dotProduct_smul, hnorm0, smul_eq_mul, mul_one] at hinner
      have hc₂0 : c₂ = 0 := by
        rcases mul_eq_zero.mp hinner with h | h
        · exact h
        · exact absurd h (inv_ne_zero hc₁_ne)
      rw [hc₂0, zero_mul, zero_smul] at hdep
      have hnormi : star (bell i) ⬝ᵥ bell i = 1 := bell_norm_sq i
      rw [hdep, star_zero, zero_dotProduct] at hnormi
      exact zero_ne_one hnormi
  -- Step 5: Move i₀ to index 3 via SU(2) × {1}, then bubble-sort {0, 1, 2} via swap01 & swap12!
  have hmove3 : ∃ (W : M2) (r : Fin 3 → ℝ),
      W.det = 1 ∧ (∀ i : Fin 3, 0 < r i) ∧
      kron W 1 * P₁ * (kron W 1)ᴴ = ∑ i : Fin 3, (r i : ℂ) • bellProj i.castSucc := by
    fin_cases i₀
    · have hi0 : q 0 = 0 := hi₀
      refine ⟨Complex.I • pauli 1, ![q 3, q 2, q 1], ?_, ?_, ?_⟩
      · simp [pauli, Matrix.det_fin_two]
      · intro i; fin_cases i
        · exact hq_other_pos 3 (by decide)
        · exact hq_other_pos 2 (by decide)
        · exact hq_other_pos 1 (by decide)
      · rw [hP₁_bell]
        simp only [Fin.sum_univ_four, Fin.sum_univ_three, hi0, Complex.ofReal_zero, zero_smul,
          zero_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          bell_conj_i_pauli1]
        simp [Fin.castSucc_zero, Fin.castSucc_one, show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl]
        abel
    · have hi1 : q 1 = 0 := hi₀
      refine ⟨Complex.I • pauli 0, ![q 2, q 3, q 0], ?_, ?_, ?_⟩
      · simp [pauli, Matrix.det_fin_two]
      · intro i; fin_cases i
        · exact hq_other_pos 2 (by decide)
        · exact hq_other_pos 3 (by decide)
        · exact hq_other_pos 0 (by decide)
      · rw [hP₁_bell]
        simp only [Fin.sum_univ_four, Fin.sum_univ_three, hi1, Complex.ofReal_zero, zero_smul,
          add_zero, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          bell_conj_i_pauli0]
        simp [Fin.castSucc_zero, Fin.castSucc_one, show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl]
        abel
    · have hi2 : q 2 = 0 := hi₀
      refine ⟨Complex.I • pauli 2, ![q 1, q 0, q 3], ?_, ?_, ?_⟩
      · simp [pauli, Matrix.det_fin_two]
      · intro i; fin_cases i
        · exact hq_other_pos 1 (by decide)
        · exact hq_other_pos 0 (by decide)
        · exact hq_other_pos 3 (by decide)
      · rw [hP₁_bell]
        simp only [Fin.sum_univ_four, Fin.sum_univ_three, hi2, Complex.ofReal_zero, zero_smul,
          add_zero, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          bell_conj_i_pauli2]
        simp [Fin.castSucc_zero, Fin.castSucc_one, show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl]
        abel
    · have hi3 : q 3 = 0 := hi₀
      refine ⟨1, ![q 0, q 1, q 2], Matrix.det_one, ?_, ?_⟩
      · intro i; fin_cases i
        · exact hq_other_pos 0 (by decide)
        · exact hq_other_pos 1 (by decide)
        · exact hq_other_pos 2 (by decide)
      · rw [hP₁_bell, kron_one, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
        simp only [Fin.sum_univ_four, Fin.sum_univ_three, hi3, Complex.ofReal_zero, zero_smul,
          add_zero]
        simp [Fin.castSucc_zero, Fin.castSucc_one, show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl]
  obtain ⟨W, r, hW_det, hr_pos, hP₂_eq⟩ := hmove3
  -- Bubble sort (r 0, r 1, r 2) into r' 0 ≥ r' 1 ≥ r' 2 > 0 via swap01 and swap12
  have hswap01_step : ∀ (x y z : ℝ),
      ∃ (S₁ S₂ : M2), S₁.det = 1 ∧ S₂.det = 1 ∧
        kron S₁ S₂ * ((x : ℂ) • bellProj 0 + (y : ℂ) • bellProj 1 + (z : ℂ) • bellProj 2) *
          (kron S₁ S₂)ᴴ =
        ((max x y : ℝ) : ℂ) • bellProj 0 + ((min x y : ℝ) : ℂ) • bellProj 1 + (z : ℂ) • bellProj 2 := by
    intro x y z
    by_cases h : y ≤ x
    · refine ⟨1, 1, Matrix.det_one, Matrix.det_one, ?_⟩
      simp [kron_one, max_eq_left h, min_eq_right h]
    · refine ⟨bellSwap01A, bellSwap01B, bellSwap01A_det, bellSwap01B_det, ?_⟩
      have hlt : x ≤ y := le_of_not_ge h
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, bell_conj_swap01,
        max_eq_right hlt, min_eq_left hlt]
      abel
  have hswap12_step : ∀ (x y z : ℝ),
      ∃ (S₁ S₂ : M2), S₁.det = 1 ∧ S₂.det = 1 ∧
        kron S₁ S₂ * ((x : ℂ) • bellProj 0 + (y : ℂ) • bellProj 1 + (z : ℂ) • bellProj 2) *
          (kron S₁ S₂)ᴴ =
        (x : ℂ) • bellProj 0 + ((max y z : ℝ) : ℂ) • bellProj 1 + ((min y z : ℝ) : ℂ) • bellProj 2 := by
    intro x y z
    by_cases h : z ≤ y
    · refine ⟨1, 1, Matrix.det_one, Matrix.det_one, ?_⟩
      simp [kron_one, max_eq_left h, min_eq_right h]
    · refine ⟨bellSwap12M, bellSwap12M, bellSwap12M_det, bellSwap12M_det, ?_⟩
      have hlt : y ≤ z := le_of_not_ge h
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, bell_conj_swap12,
        max_eq_right hlt, min_eq_left hlt]
      abel
  obtain ⟨S1a, S1b, hS1a, hS1b, heq1⟩ := hswap01_step (r 0) (r 1) (r 2)
  set a1 := max (r 0) (r 1)
  set b1 := min (r 0) (r 1)
  set c1 := r 2
  obtain ⟨S2a, S2b, hS2a, hS2b, heq2⟩ := hswap12_step a1 b1 c1
  set a2 := a1
  set b2 := max b1 c1
  set c2 := min b1 c1
  obtain ⟨S3a, S3b, hS3a, hS3b, heq3⟩ := hswap01_step a2 b2 c2
  set a3 := max a2 b2
  set b3 := min a2 b2
  set c3 := c2
  have hb3_le_a3 : b3 ≤ a3 := min_le_max
  have hc3_le_b3 : c3 ≤ b3 := by
    refine le_min ?_ (min_le_max)
    exact le_trans (min_le_left b1 c1) (min_le_max)
  have hc3_pos : 0 < c3 := lt_min (lt_min (hr_pos 0) (hr_pos 1)) (hr_pos 2)
  -- Combine all SL(2, ℂ) matrices: L_a = S3a * S2a * S1a * W * A₁, L_b = S3b * S2b * S1b * B₁
  let La : M2 := S3a * (S2a * (S1a * (W * A₁)))
  let Lb : M2 := S3b * (S2b * (S1b * B₁))
  have hLa_det : La.det = 1 := by
    simp [La, Matrix.det_mul, hS3a, hS2a, hS1a, hW_det, hA₁_det]
  have hLb_det : Lb.det = 1 := by
    simp [Lb, Matrix.det_mul, hS3b, hS2b, hS1b, hB₁_det]
  have hLP_eq : kron La Lb * P * (kron La Lb)ᴴ =
      (a3 : ℂ) • bellProj 0 + (b3 : ℂ) • bellProj 1 + (c3 : ℂ) • bellProj 2 := by
    have hP₂' : kron W 1 * P₁ * (kron W 1)ᴴ =
        (r 0 : ℂ) • bellProj 0 + (r 1 : ℂ) • bellProj 1 + (r 2 : ℂ) • bellProj 2 := by
      simpa [Fin.sum_univ_three, Fin.castSucc_zero, Fin.castSucc_one,
        show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl] using hP₂_eq
    have hL : kron La Lb =
        kron S3a S3b * (kron S2a S2b * (kron S1a S1b * (kron W 1 * kron A₁ B₁))) := by
      simp only [La, Lb, kron_mul, Matrix.one_mul]
    calc kron La Lb * P * (kron La Lb)ᴴ
        = kron S3a S3b * (kron S2a S2b * (kron S1a S1b * (kron W 1 * P₁ * (kron W 1)ᴴ) *
            (kron S1a S1b)ᴴ) * (kron S2a S2b)ᴴ) * (kron S3a S3b)ᴴ := by
          rw [hL]
          simp only [P₁, Matrix.mul_assoc, Matrix.conjTranspose_mul]
      _ = kron S3a S3b * (kron S2a S2b * (kron S1a S1b *
            ((r 0 : ℂ) • bellProj 0 + (r 1 : ℂ) • bellProj 1 + (r 2 : ℂ) • bellProj 2) *
            (kron S1a S1b)ᴴ) * (kron S2a S2b)ᴴ) * (kron S3a S3b)ᴴ := by rw [hP₂']
      _ = kron S3a S3b * (kron S2a S2b *
            ((a1 : ℂ) • bellProj 0 + (b1 : ℂ) • bellProj 1 + (c1 : ℂ) • bellProj 2) *
            (kron S2a S2b)ᴴ) * (kron S3a S3b)ᴴ := by rw [heq1]
      _ = kron S3a S3b *
            ((a2 : ℂ) • bellProj 0 + (b2 : ℂ) • bellProj 1 + (c2 : ℂ) • bellProj 2) *
            (kron S3a S3b)ᴴ := by rw [heq2]
      _ = (a3 : ℂ) • bellProj 0 + (b3 : ℂ) • bellProj 1 + (c3 : ℂ) • bellProj 2 := heq3
  -- Invert (La, Lb) to get A := (tildeM La)ᴴ, B := (tildeM Lb)ᴴ
  let A : M2 := (tildeM La)ᴴ
  let B : M2 := (tildeM Lb)ᴴ
  have hA_det : A.det = 1 := by simp [A, Matrix.det_conjTranspose, tildeM_det hLa_det]
  have hB_det : B.det = 1 := by simp [B, Matrix.det_conjTranspose, tildeM_det hLb_det]
  have hA_La : A * La = 1 := tildeM_conjTranspose_mul hLa_det
  have hB_Lb : B * Lb = 1 := tildeM_conjTranspose_mul hLb_det
  have hN_pos : 0 < a3 + b3 + c3 := by linarith
  let N : ℝ := a3 + b3 + c3
  let p : Fin 3 → ℝ := ![a3 / N, b3 / N, c3 / N]
  have hp1 : p 1 ≤ p 0 := div_le_div_of_nonneg_right hb3_le_a3 (le_of_lt hN_pos)
  have hp2 : p 2 ≤ p 1 := div_le_div_of_nonneg_right hc3_le_b3 (le_of_lt hN_pos)
  have hp2_pos : 0 < p 2 := div_pos hc3_pos hN_pos
  have hpsum : p 0 + p 1 + p 2 = 1 := by
    have hN0 : a3 + b3 + c3 ≠ 0 := ne_of_gt hN_pos
    simp [p, N]; field_simp [hN0]
  have hP_final : P = (N : ℂ) • ∑ i : Fin 3, (p i : ℂ) • (kron A B * bellProj i.castSucc * (kron A B)ᴴ) := by
    have hinv : kron A B * (kron La Lb * P * (kron La Lb)ᴴ) * (kron A B)ᴴ = P := by
      have h1 : kron A B * kron La Lb = 1 := by rw [kron_mul, hA_La, hB_Lb, kron_one]
      have h2 : (kron La Lb)ᴴ * (kron A B)ᴴ = 1 := by
        rw [← Matrix.conjTranspose_mul, h1, Matrix.conjTranspose_one]
      calc kron A B * (kron La Lb * P * (kron La Lb)ᴴ) * (kron A B)ᴴ
          = (kron A B * kron La Lb) * P * ((kron La Lb)ᴴ * (kron A B)ᴴ) := by
            simp only [Matrix.mul_assoc]
        _ = P := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
    rw [← hinv, hLP_eq]
    simp only [Fin.sum_univ_three, Fin.castSucc_zero, Fin.castSucc_one,
      show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul]
    have hp0_eq : p 0 = a3 / N := rfl
    have hp1_eq : p 1 = b3 / N := rfl
    have hp2_eq : p 2 = c3 / N := rfl
    rw [hp0_eq, hp1_eq, hp2_eq]
    have hN_ne : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hN_pos)
    have h0 : (N : ℂ) * ((a3 / N : ℝ) : ℂ) = (a3 : ℂ) := by push_cast; field_simp [hN_ne]
    have h1 : (N : ℂ) * ((b3 / N : ℝ) : ℂ) = (b3 : ℂ) := by push_cast; field_simp [hN_ne]
    have h2 : (N : ℂ) * ((c3 / N : ℝ) : ℂ) = (c3 : ℂ) := by push_cast; field_simp [hN_ne]
    rw [h0, h1, h2]
  -- Finally, prove ψ_proj = M⁻¹ • (tildeM A ⊗ tildeM B) * bellProj 3 * (tildeM A ⊗ tildeM B)ᴴ
  have hψ_final : Matrix.vecMulVec ψ (star ψ) =
      (((∑ k : Q2, ‖(kron (tildeM A) (tildeM B)).mulVec (bell 3) k‖ ^ 2)⁻¹ : ℝ) : ℂ) •
        (kron (tildeM A) (tildeM B) * bellProj 3 * (kron (tildeM A) (tildeM B))ᴴ) := by
    set φ : Q2 → ℂ := (kron (tildeM A) (tildeM B)).mulVec (bell 3)
    have hφ_ker : star φ ⬝ᵥ P.mulVec φ = 0 := by
      rw [hP_final]
      have hconj_φ : (kron A B)ᴴ.mulVec φ = bell 3 := by
        simp only [φ, Matrix.mulVec_mulVec, kron_conjTranspose, kron_mul,
          conjTranspose_mul_tildeM hA_det, conjTranspose_mul_tildeM hB_det, kron_one,
          Matrix.one_mulVec]
      simp only [Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul, Fin.sum_univ_three, Fin.castSucc_zero, Fin.castSucc_one,
        show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl, Matrix.add_mulVec, dotProduct_add]
      have hterm : ∀ j : Fin 3,
          star φ ⬝ᵥ (kron A B * bellProj j.castSucc * (kron A B)ᴴ).mulVec φ = 0 := by
        intro j
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hconj_φ,
          Matrix.dotProduct_mulVec, star_vecMul_eq_star_mulVec, hconj_φ, bell_quad_bellProj]
        fin_cases j <;> simp
      have h0 := hterm 0; have h1 := hterm 1; have h2 := hterm 2
      simp only [Fin.castSucc_zero, Fin.castSucc_one,
        show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl] at h0 h1 h2
      rw [h0, h1, h2]; simp
    obtain ⟨c, hc⟩ := (hP_ker φ).mp hφ_ker
    have hnorm_φ : ∑ k : Q2, ‖φ k‖ ^ 2 = ‖c‖ ^ 2 := by
      simp only [hc, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum,
        hψ_norm, mul_one]
    have hc_ne : c ≠ 0 := by
      intro h0; subst h0; rw [zero_smul] at hc
      have hconj_φ : (kron A B)ᴴ.mulVec φ = bell 3 := by
        simp only [φ, Matrix.mulVec_mulVec, kron_conjTranspose, kron_mul,
          conjTranspose_mul_tildeM hA_det, conjTranspose_mul_tildeM hB_det, kron_one,
          Matrix.one_mulVec]
      rw [hc, Matrix.mulVec_zero] at hconj_φ
      have h00 := congrFun hconj_φ (0, 0)
      simp only [Pi.zero_apply, bell, invSqrt2] at h00
      have h00' : (Real.sqrt 2)⁻¹ = 0 := Complex.ofReal_eq_zero.mp h00.symm
      rw [inv_eq_zero] at h00'
      linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
    have hproj_eq : kron (tildeM A) (tildeM B) * bellProj 3 * (kron (tildeM A) (tildeM B))ᴴ =
        Matrix.vecMulVec φ (star φ) := by
      ext i j
      simp only [φ, bellProj, Matrix.mul_apply, Matrix.mulVec, dotProduct,
        Matrix.vecMulVec_apply, Matrix.conjTranspose_apply, Pi.star_apply, star_sum, star_mul']
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hproj_eq, hnorm_φ, hc]
    ext i j
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, Pi.star_apply,
      smul_eq_mul, star_mul']
    have hcc : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hnorm_ne : ((‖c‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hc_ne)))
    calc ψ i * star (ψ j)
        = (((‖c‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) * ((‖c‖ ^ 2 : ℝ) : ℂ) * (ψ i * star (ψ j)) := by
          push_cast; field_simp [hnorm_ne]
      _ = (((‖c‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) * (c * star c) * (ψ i * star (ψ j)) := by rw [hcc]
      _ = (((‖c‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) * (c * ψ i * (star c * star (ψ j))) := by ring
  exact ⟨A, B, p, N, hA_det, hB_det, hN_pos, hp1, hp2, hp2_pos, hpsum, hP_final, hψ_final⟩

end Helpers

/-- **Open Quantum Problem 18.** For every two-qubit state $\sigma$, the bi-negativity
$\lvert \sigma^{T_2} \rvert^{T_2}$ is positive semidefinite. This was proved by Ishizaka [Is04]. -/
theorem qubit_binegativity :
    ∀ σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, IsDensityMatrix σ →
      (partialTranspose (cfc (fun x : ℝ => |x|) (partialTranspose σ))).PosSemidef := by
  intro σ ⟨hσ_psd, _⟩
  let A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := partialTranspose σ
  have hA : A.IsHermitian := isHermitian_partialTranspose hσ_psd.isHermitian
  let U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := hA.eigenvectorUnitary
  let ev : Fin 2 × Fin 2 → ℝ := hA.eigenvalues
  have hU_unit : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
  have hU_unit' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
  have hA_spec : A = U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ := by
    simpa [U, ev, Matrix.star_eq_conjTranspose, Matrix.mul_assoc, Function.comp_def] using
      hA.spectral_theorem
  have hcfc_spec : cfc (fun x : ℝ => |x|) A = U * Matrix.diagonal (fun i => ((|ev i| : ℝ) : ℂ)) * Uᴴ := by
    rw [hA.cfc_eq]
    simp [U, ev, Matrix.IsHermitian.cfc, Matrix.star_eq_conjTranspose, Matrix.mul_assoc,
      Function.comp_def]
  by_cases hall : ∀ i : Fin 2 × Fin 2, 0 ≤ ev i
  · -- Case 1: σ^{T₂} ≥ 0, so |σ^{T₂}| = σ^{T₂} and |σ^{T₂}|^{T₂} = σ ≥ 0
    have heq : cfc (fun x : ℝ => |x|) A = A := by
      rw [hcfc_spec, hA_spec]
      congr 2; ext i j
      by_cases hij : i = j
      · subst hij; simp [abs_of_nonneg (hall i)]
      · simp [hij]
    rw [heq]
    simpa [A, partialTranspose_partialTranspose] using hσ_psd
  · -- Case 2: Exactly one negative eigenvalue ev i₀ < 0
    push Not at hall
    obtain ⟨i₀, hi₀_neg⟩ := hall
    have hother_nn : ∀ i : Fin 2 × Fin 2, i ≠ i₀ → 0 ≤ ev i := by
      intro i hi
      by_contra hlt; push Not at hlt
      exact hi (at_most_one_neg_eigenvalue hσ_psd hi₀_neg hlt).symm
    let μ : ℝ := -ev i₀
    have hμ_pos : 0 < μ := by simp [μ]; linarith
    let ψ : Fin 2 × Fin 2 → ℂ := fun k => U k i₀
    have hψ_norm : ∑ k : Fin 2 × Fin 2, ‖ψ k‖ ^ 2 = 1 := by
      have h := congrFun (congrFun hU_unit' i₀) i₀
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
      have hre := congrArg Complex.re h
      rw [Complex.re_sum, Complex.one_re] at hre
      rw [← hre]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [ψ, Complex.star_def]
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    let dP : Fin 2 × Fin 2 → ℝ := fun i => if i = i₀ then 0 else ev i
    let P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      U * Matrix.diagonal (fun i => (dP i : ℂ)) * Uᴴ
    have hψ_proj : Matrix.vecMulVec ψ (star ψ) =
        U * Matrix.diagonal (fun i => if i = i₀ then (1 : ℂ) else 0) * Uᴴ := by
      ext a b
      simp only [ψ, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.conjTranspose_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hA_decomp : A = P - (μ : ℂ) • Matrix.vecMulVec ψ (star ψ) := by
      rw [hA_spec, hψ_proj]
      have hsmul : (μ : ℂ) • (U * Matrix.diagonal (fun i => if i = i₀ then (1 : ℂ) else 0) * Uᴴ) =
          U * ((μ : ℂ) • Matrix.diagonal (fun i => if i = i₀ then (1 : ℂ) else 0)) * Uᴴ := by
        rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      rw [hsmul]
      have hsub : P - U * ((μ : ℂ) • Matrix.diagonal (fun i => if i = i₀ then (1 : ℂ) else 0)) * Uᴴ =
          U * (Matrix.diagonal (fun i => (dP i : ℂ)) -
            (μ : ℂ) • Matrix.diagonal (fun i => if i = i₀ then (1 : ℂ) else 0)) * Uᴴ := by
        simp only [P, Matrix.sub_mul, Matrix.mul_sub]
      rw [hsub]
      congr 2; ext i j
      by_cases hij : i = j
      · subst hij
        by_cases h : i = i₀ <;> simp [dP, μ, h]
      · simp [hij]
    have hcfc_decomp : cfc (fun x : ℝ => |x|) A = P + (μ : ℂ) • Matrix.vecMulVec ψ (star ψ) := by
      rw [hcfc_spec, hψ_proj]
      have hsmul : (μ : ℂ) • (U * Matrix.diagonal (fun i => if i = i₀ then (1 : ℂ) else 0) * Uᴴ) =
          U * ((μ : ℂ) • Matrix.diagonal (fun i => if i = i₀ then (1 : ℂ) else 0)) * Uᴴ := by
        rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      rw [hsmul]
      have hadd : P + U * ((μ : ℂ) • Matrix.diagonal (fun i => if i = i₀ then (1 : ℂ) else 0)) * Uᴴ =
          U * (Matrix.diagonal (fun i => (dP i : ℂ)) +
            (μ : ℂ) • Matrix.diagonal (fun i => if i = i₀ then (1 : ℂ) else 0)) * Uᴴ := by
        simp only [P, Matrix.add_mul, Matrix.mul_add]
      rw [hadd]
      congr 2; ext i j
      by_cases hij : i = j
      · subst hij
        by_cases h : i = i₀
        · subst h; simp [dP, μ, abs_of_neg hi₀_neg]
        · simp [dP, h, abs_of_nonneg (hother_nn i h)]
      · simp [hij]
    have hσ_decomp : σ = partialTranspose P - (μ : ℂ) • partialTranspose (Matrix.vecMulVec ψ (star ψ)) := by
      have h := congrArg partialTranspose hA_decomp
      rw [partialTranspose_sub, partialTranspose_smul] at h
      simpa [A, partialTranspose_partialTranspose] using h
    -- ψ is entangled (cannot be a product vector, otherwise ⟨u ⊗ v* | σ | u ⊗ v*⟩ = -μ < 0)
    have hψ_ent : ∀ u v : Fin 2 → ℂ, ψ ≠ fun p => u p.1 * v p.2 := by
      intro u v huv
      have hquad_nn := quad_partialTranspose_prod_nonneg hσ_psd u v
      rw [← huv] at hquad_nn
      have hAψ : star ψ ⬝ᵥ A.mulVec ψ = -(μ : ℂ) := by
        have hUψ : Uᴴ.mulVec ψ = Pi.single i₀ 1 := by
          ext j
          have h := congrFun (congrFun hU_unit' j) i₀
          simpa [ψ, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply,
            Pi.single_apply, eq_comm] using h
        rw [hA_spec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUψ,
          Matrix.dotProduct_mulVec, star_vecMul_eq_star_mulVec, hUψ]
        simp [dotProduct, Matrix.mulVec, Matrix.diagonal_apply, Pi.single_apply, μ]
      have hquad_re : 0 ≤ (star ψ ⬝ᵥ A.mulVec ψ).re := (Complex.le_def.mp hquad_nn).1
      rw [hAψ] at hquad_re
      simp only [Complex.neg_re, Complex.ofReal_re] at hquad_re
      linarith
    -- Perturb P by ε (I - |ψ⟩⟨ψ|) for every ε > 0 to obtain a rank-3 operator Pε
    have hpert : ∀ ε : ℝ, 0 < ε →
        (partialTranspose P + (μ : ℂ) • partialTranspose (Matrix.vecMulVec ψ (star ψ)) +
          (ε : ℂ) • (1 - partialTranspose (Matrix.vecMulVec ψ (star ψ)))).PosSemidef := by
      intro ε hε
      let Pε : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
        P + (ε : ℂ) • (1 - Matrix.vecMulVec ψ (star ψ))
      have hPε_spec : Pε = U * Matrix.diagonal (fun i => ((if i = i₀ then 0 else ev i + ε : ℝ) : ℂ)) * Uᴴ := by
        have h1 : (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) = U * (1 : Matrix _ _ ℂ) * Uᴴ := by
          rw [Matrix.mul_one, hU_unit]
        have hcomb : Pε = U * (Matrix.diagonal (fun i => (dP i : ℂ)) +
            (ε : ℂ) • ((1 : Matrix _ _ ℂ) - Matrix.diagonal (fun i => if i = i₀ then (1 : ℂ) else 0))) * Uᴴ := by
          simp only [Pε, P, hψ_proj, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
            Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, ← h1]
        rw [hcomb]
        congr 2; ext i j
        by_cases hij : i = j
        · subst hij
          by_cases h : i = i₀ <;> simp [dP, h]
        · simp [hij]
      have hPε_psd : Pε.PosSemidef := by
        rw [hPε_spec]
        have hD_psd : (Matrix.diagonal (fun i => ((if i = i₀ then 0 else ev i + ε : ℝ) : ℂ))).PosSemidef := by
          rw [posSemidef_iff_re]
          refine ⟨?_, fun v => ?_⟩
          · ext i j
            by_cases hij : i = j
            · subst hij; simp [Matrix.conjTranspose_apply]
            · simp [Matrix.conjTranspose_apply, hij, Ne.symm hij]
          · simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
            refine Finset.sum_nonneg fun i _ => ?_
            have hnn : 0 ≤ (if i = i₀ then (0 : ℝ) else ev i + ε) := by
              by_cases h : i = i₀
              · simp [h]
              · simp [h]; linarith [hother_nn i h]
            have hterm : (star (v i) * ((if i = i₀ then (0 : ℝ) else ev i + ε : ℝ) : ℂ) * v i).re =
                (if i = i₀ then (0 : ℝ) else ev i + ε) * ‖v i‖ ^ 2 := by
              have : star (v i) * ((if i = i₀ then (0 : ℝ) else ev i + ε : ℝ) : ℂ) * v i =
                  (((if i = i₀ then (0 : ℝ) else ev i + ε : ℝ) : ℂ)) * (v i * star (v i)) := by ring
              rw [this, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
              simp [Complex.mul_re, -Complex.ofReal_pow, Complex.ofReal_re]
            simpa [mul_assoc] using (show 0 ≤ (if i = i₀ then (0 : ℝ) else ev i + ε) * ‖v i‖ ^ 2 from
              mul_nonneg hnn (sq_nonneg _)) |>.trans_eq hterm.symm
        simpa [Matrix.conjTranspose_conjTranspose] using hD_psd.mul_mul_conjTranspose_same U
      have hPε_ker : ∀ v : Fin 2 × Fin 2 → ℂ, star v ⬝ᵥ Pε.mulVec v = 0 ↔ ∃ c : ℂ, v = c • ψ := by
        intro v
        let w : Fin 2 × Fin 2 → ℂ := Uᴴ.mulVec v
        have hquad : (star v ⬝ᵥ Pε.mulVec v).re =
            ∑ i : Fin 2 × Fin 2, (if i = i₀ then (0 : ℝ) else ev i + ε) * ‖w i‖ ^ 2 := by
          have h1 : star v ⬝ᵥ Pε.mulVec v =
              star w ⬝ᵥ (Matrix.diagonal (fun i => ((if i = i₀ then 0 else ev i + ε : ℝ) : ℂ))).mulVec w := by
            rw [hPε_spec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
              Matrix.dotProduct_mulVec, star_vecMul_eq_star_mulVec]
          rw [h1]
          simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have : star (w i) * (((if i = i₀ then 0 else ev i + ε : ℝ) : ℂ) * w i) =
              ((if i = i₀ then 0 else ev i + ε : ℝ) : ℂ) * (w i * star (w i)) := by ring
          rw [this, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          simp [Complex.mul_re, -Complex.ofReal_pow, Complex.ofReal_re]
        constructor
        · intro hzero
          have hre := congrArg Complex.re hzero
          rw [hquad, Complex.zero_re] at hre
          have hw_zero : ∀ i : Fin 2 × Fin 2, i ≠ i₀ → w i = 0 := by
            intro i hi
            have hle : (ev i + ε) * ‖w i‖ ^ 2 ≤
                ∑ j : Fin 2 × Fin 2, (if j = i₀ then (0 : ℝ) else ev j + ε) * ‖w j‖ ^ 2 := by
              have hterm_eq : (if i = i₀ then (0 : ℝ) else ev i + ε) * ‖w i‖ ^ 2 =
                  (ev i + ε) * ‖w i‖ ^ 2 := by simp [hi]
              rw [← hterm_eq]
              refine Finset.single_le_sum
                (f := fun j => (if j = i₀ then (0 : ℝ) else ev j + ε) * ‖w j‖ ^ 2)
                (fun j _ => mul_nonneg (by by_cases h : j = i₀ <;> simp [h]; linarith [hother_nn j h])
                  (sq_nonneg _)) (Finset.mem_univ i)
            have hpos : 0 < ev i + ε := by linarith [hother_nn i hi]
            have hnorm0 : ‖w i‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖w i‖]
            exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
          refine ⟨w i₀, ?_⟩
          have hv : v = U.mulVec w := by
            simp only [w, Matrix.mulVec_mulVec, hU_unit, Matrix.one_mulVec]
          rw [hv]
          ext k
          simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, ψ]
          rw [Finset.sum_eq_single i₀]
          · ring
          · intro j _ hj; simp [hw_zero j hj]
          · intro h; exact absurd (Finset.mem_univ i₀) h
        · rintro ⟨c, rfl⟩
          have hw : w = Pi.single i₀ c := by
            ext j
            simp only [w, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
            have h := congrFun (congrFun hU_unit' j) i₀
            have hmul : Uᴴ.mulVec ψ j = if j = i₀ then 1 else 0 := by
              simpa [ψ, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply] using h
            rw [hmul]; split_ifs <;> simp
          have hre0 : (star (c • ψ) ⬝ᵥ Pε.mulVec (c • ψ)).re = 0 := by
            rw [hquad]
            refine Finset.sum_eq_zero fun i _ => ?_
            by_cases hi : i = i₀
            · simp [hi]
            · simp [hi, hw]
          exact Complex.ext hre0 (quad_hermitian_im hPε_psd.isHermitian _)
      have hσε_psd : (partialTranspose Pε - (μ : ℂ) • partialTranspose (Matrix.vecMulVec ψ (star ψ))).PosSemidef := by
        have hdecomp : partialTranspose Pε - (μ : ℂ) • partialTranspose (Matrix.vecMulVec ψ (star ψ)) =
            σ + (ε : ℂ) • (1 - partialTranspose (Matrix.vecMulVec ψ (star ψ))) := by
          simp only [Pε, partialTranspose_add, partialTranspose_smul,
            partialTranspose_sub, partialTranspose_one, hσ_decomp]
          abel
        rw [hdecomp]
        exact hσ_psd.add (posSemidef_smul_real (le_of_lt hε)
          (one_sub_pt_rankOne_posSemidef ψ hψ_norm))
      obtain ⟨A', B', p, N, hA', hB', hN', hp1, hp2, hp2_pos, hpsum, hPε_nf, hψ_nf⟩ :=
        rank3_normal_form hPε_psd hψ_norm hPε_ker hψ_ent
      have hres := normal_form_binegativity A' B' p N μ hA' hB' hN' hμ_pos hp1 hp2 hp2_pos
        hpsum Pε hPε_nf (Matrix.vecMulVec ψ (star ψ)) hψ_nf hσε_psd
      have heq_res : partialTranspose Pε + (μ : ℂ) • partialTranspose (Matrix.vecMulVec ψ (star ψ)) =
          partialTranspose P + (μ : ℂ) • partialTranspose (Matrix.vecMulVec ψ (star ψ)) +
            (ε : ℂ) • (1 - partialTranspose (Matrix.vecMulVec ψ (star ψ))) := by
        simp only [Pε, partialTranspose_add, partialTranspose_smul,
          partialTranspose_sub, partialTranspose_one]
        abel
      rwa [heq_res] at hres
    -- Take ε → 0⁺ pointwise on quadratic forms!
    rw [hcfc_decomp, partialTranspose_add, partialTranspose_smul]
    rw [posSemidef_iff_re]
    refine ⟨?_, fun v => ?_⟩
    · have hcfc_herm : (cfc (fun x : ℝ => |x|) A).IsHermitian := by
        rw [hcfc_spec]
        change (U * Matrix.diagonal (fun i => ((|ev i| : ℝ) : ℂ)) * Uᴴ)ᴴ = _
        have hD_herm : (Matrix.diagonal (fun i => ((|ev i| : ℝ) : ℂ)))ᴴ =
            Matrix.diagonal (fun i => ((|ev i| : ℝ) : ℂ)) := by
          ext i j
          by_cases hij : i = j
          · subst hij; simp [Matrix.conjTranspose_apply]
          · simp [Matrix.conjTranspose_apply, hij, Ne.symm hij]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          hD_herm, Matrix.mul_assoc]
      have h1 := isHermitian_partialTranspose hcfc_herm
      rw [hcfc_decomp, partialTranspose_add, partialTranspose_smul] at h1
      exact h1
    · by_contra hlt; push Not at hlt
      let qv : ℝ := (star v ⬝ᵥ (partialTranspose P +
        (μ : ℂ) • partialTranspose (Matrix.vecMulVec ψ (star ψ))).mulVec v).re
      let rv : ℝ := (star v ⬝ᵥ (1 - partialTranspose (Matrix.vecMulVec ψ (star ψ))).mulVec v).re
      have hrv_nn : 0 ≤ rv :=
        (posSemidef_iff_re.mp (one_sub_pt_rankOne_posSemidef ψ hψ_norm)).2 v
      let ε : ℝ := (-qv) / (2 * (rv + 1))
      have hε_pos : 0 < ε := div_pos (by linarith) (by positivity)
      have hnn := (posSemidef_iff_re.mp (hpert ε hε_pos)).2 v
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero] at hnn
      have hqv_eq : qv = (star v ⬝ᵥ (partialTranspose P).mulVec v).re +
          μ * (star v ⬝ᵥ (partialTranspose (Matrix.vecMulVec ψ (star ψ))).mulVec v).re := by
        simp [qv, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]
      have hcancel : ε * (rv + 1) = (-qv) / 2 := by
        simp only [ε]; field_simp [show (2 : ℝ) * (rv + 1) ≠ 0 by positivity]
      have hle : ε * rv ≤ ε * (rv + 1) := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hε_pos)
      linarith

end OpenQuantumProblem18
