import Target
import OkadaFactors

open Finset Polynomial DensePolynomial
open scoped BigOperators Polynomial

theorem wishpool_solution : wishpool_target_prop := by
  intro μ a b hfit hμ ρ hρ
  obtain ⟨ha, hb, hcross⟩ := hfit
  let f (i : Fin μ) := (gaussian (b i) (a i)).comp (X ^ ρ) * baseFactor (b i - a i) ρ
  let d (i : Fin μ) :=
    let r := b i - a i
    ρ * a i * r + (ρ - 1) * r * (r + 1) / 2
  have hf (i : Fin μ) : Dense (f i) (d i) :=
    OkadaFactors.factor_dense (b i) (a i) ρ (hcross i i) (by omega)
  let i₀ : Fin μ := ⟨0, by omega⟩
  let i₁ : Fin μ := ⟨1, by omega⟩
  let i₂ : Fin μ := ⟨2, by omega⟩
  have hpositive (i : Fin μ) (hi : i₀ < i) : 0 < d i := by
    have h₁ : a i₀ < a i := ha hi
    have h₂ : b i₀ < b i := hb hi
    have h₃ : a i ≤ b i₀ := hcross i i₀
    have hpos := Nat.mul_pos (Nat.mul_pos (by omega : 0 < ρ) (by omega : 0 < a i))
      (by omega : 0 < b i - a i)
    dsimp [d]
    omega
  have hd₁ : 0 < d i₁ := hpositive i₁ (by change 0 < (1 : ℕ); omega)
  have hd₂ : 0 < d i₂ := hpositive i₂ (by change 0 < (2 : ℕ); omega)
  let s : Finset (Fin μ) := (univ.erase i₁).erase i₂
  have hm₁ : i₁ ∈ (univ : Finset (Fin μ)) := Finset.mem_univ _
  have hm₂ : i₂ ∈ (univ : Finset (Fin μ)).erase i₁ :=
    Finset.mem_erase.mpr ⟨fun h => by have hval := congrArg Fin.val h; change (2 : ℕ) = 1 at hval; omega,
      Finset.mem_univ _⟩
  change (∏ i, f i).natDegree = ∑ i, d i ∧ (∏ i, f i).coeff 0 = 1 ∧
    (∏ i, f i).coeff (∑ i, d i) = 1 ∧
    ∀ j, 1 ≤ j → j < (∑ i, d i) → 2 ≤ (∏ i, f i).coeff j
  have hdense := dense_prod univ (fun i _ => hf i)
  refine ⟨hdense.degree, hdense.first, hdense.last, ?_⟩
  have hprod : (∏ i, f i) = (f i₁ * f i₂) * ∏ i ∈ s, f i := by
    rw [← Finset.mul_prod_erase univ f hm₁, ← Finset.mul_prod_erase _ f hm₂]
    exact (mul_assoc (f i₁) (f i₂) (∏ i ∈ s, f i)).symm
  have hsum : (∑ i, d i) = (d i₁ + d i₂) + ∑ i ∈ s, d i := by
    rw [← Finset.add_sum_erase univ d hm₁, ← Finset.add_sum_erase _ d hm₂]
    exact (add_assoc (d i₁) (d i₂) (∑ i ∈ s, d i)).symm
  rw [hprod, hsum]
  intro j hj htop
  exact two_preserved (dense_mul (hf i₁) (hf i₂)) (dense_prod s (fun i _ => hf i))
    (by omega) (fun _ => two_of_mul (hf i₁) (hf i₂) hd₁ hd₂) (by omega) htop
