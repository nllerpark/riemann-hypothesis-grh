import OrbitalMasses.Arithmetic.DensitySelector

noncomputable section
namespace TrackA36.Density
open Finset Nat Real New TrackA34 TrackA35
open scoped Classical

/-- The specialization of Heath-Brown, Corollary 3 to prime conductors. The same
coefficients must be used at every prime. A subset of [1,N] is allowed by zero extension. -/
def primeQuadraticSieve (δ C : ℝ) : Prop :=
  ∀ (V N : ℕ) (D : Finset Nat.Primes) (I : Finset ℕ) (c : ℕ → ℂ) (A : ℝ),
    1 ≤ V → 1 ≤ N → 0 ≤ A → (∀ d ∈ D, d.val ≤ V ∧ d.val ≠ 2) →
    (∀ n ∈ I, 1 ≤ n ∧ n ≤ N ∧ ‖c n‖ ≤ A) →
    (∑ d ∈ D, ‖∑ n ∈ I, c n*(legendreSym d.val n : ℂ)‖^2) ≤
      C*(V:ℝ)^δ*(N:ℝ)^(1+δ)*(V+N:ℕ)*A^2

/-- The signed, complex, imprimitive mixed-character coefficient is absorbed into the
prime-independent coefficient. Only the primitive real factor uses the quadratic sieve.
Real parts and heights may vary over all members of the family. -/
theorem sieve_witness_moment {δ C : ℝ} (hS : primeQuadraticSieve δ C)
    {q V J : ℕ} (ξ : DirichletCharacter ℂ q) (D : Finset Nat.Primes)
    (b : ℕ → ℂ) (s : Nat.Primes → ℂ) {σ H A : ℝ}
    (hV : 1 ≤ V) (hJ : 1 ≤ J) (hσ : 0 < σ) (hA : 0 ≤ A)
    (hD : ∀ d ∈ D, d.val ≤ V ∧ d.val ≠ 2)
    (hs : ∀ d ∈ D, σ ≤ (s d).re ∧ ‖s d‖ ≤ H)
    (hb : ∀ n ∈ Ioc J (2*J), ‖b n‖ ≤ A) :
    (∑ d ∈ D, ‖∑ i ∈ range J, ((J+1+i:ℕ):ℂ)^(-s d) *
      (b (J+1+i)*ξ (J+1+i:ℕ)*(legendreSym d.val (J+1+i:ℕ):ℂ))‖^2) ≤
      2*(1+H^2)*(J:ℝ)^(-2*σ)*(C*(V:ℝ)^δ*(2*J:ℕ)^(1+δ)*(V+2*J:ℕ)*A^2) := by
  apply dyadic_witness_family D hJ le_rfl _ s hσ hs
  intro i hi
  let f := fun j : ℕ ↦ J+1+j
  have hinj : Function.Injective f := fun _ _ hh ↦ Nat.add_left_cancel hh
  have h := hS V (2*J) D ((range i).image f) (fun n ↦ b n*ξ n) A hV (by omega) hA hD
    (fun n hn ↦ by
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
      have hji := mem_range.mp hj
      have hmem : f j ∈ Ioc J (2*J) := mem_Ioc.mpr (by dsimp [f]; omega)
      refine ⟨by dsimp [f]; omega,(mem_Ioc.mp hmem).2,?_⟩
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (ξ.norm_le_one _)).trans (hb _ hmem))
  simpa [sum_image hinj.injOn,f] using h

/-- A sharp-PV finite bound for the selector's very same discard observable. This is
a conditional implication from the external *ordinary real-character* sieve only. -/
theorem sieve_progression_discard {δ η C : ℝ} (hS : primeQuadraticSieve δ C)
    (hη : 0 < η) {q L X k V : ℕ} [NeZero q] (a : ZMod q) (I : Finset ℕ)
    {σ H : ℝ} (hV : 1 ≤ V) (hX : 1 ≤ X) (hXL : X ≤ L) (hL : L ≤ 2^k)
    (hσ : 0 < σ) (hσ' : σ < 1)
    (hD : ∀ d ∈ candidates a I, d.val ≤ V ∧ d.val ≠ 2 ∧ q.Coprime d.val)
    (hprice : ((1+H)*(4*Real.sqrt ((q:ℝ)*V)*(1+Real.log ((q:ℝ)*V))) *
      (L:ℝ)^(-σ)/σ)*((X:ℝ)^(1-σ)/(1-σ)) ≤ 1/2) :
    let J := fun j : ℕ ↦ X*2^j
    ((∑ n ∈ I, discarded q a σ H n:ℕ):ℝ) ≤
      Fintype.card (DirichletCharacter ℂ q) * (4*k * ∑ j ∈ range k,
        2*(1+(1+H)^2)*(J j:ℝ)^(-2*σ)*
          (C*(V:ℝ)^δ*(2*J j:ℕ)^(1+δ)*(V+2*J j:ℕ)*(divisorConstant η*(2*J j:ℕ)^η)^2)) := by
  intro J
  rw [discarded_eq_card]
  apply le_trans (Nat.cast_le.mpr (union_bad_prime_count (q:=q) (candidates a I) σ H))
  rw [Nat.cast_sum]
  let P (j : ℕ) := 2*(1+(1+H)^2)*(J j:ℝ)^(-2*σ)*
    (C*(V:ℝ)^δ*(2*J j:ℕ)^(1+δ)*(V+2*J j:ℕ)*(divisorConstant η*(2*J j:ℕ)^η)^2)
  let Z := 4*(k:ℝ)* ∑ j ∈ range k, P j
  change _ ≤ (Fintype.card (DirichletCharacter ℂ q):ℝ)*Z
  rw [show (Fintype.card (DirichletCharacter ℂ q):ℝ)*Z = ∑ _ξ : DirichletCharacter ℂ q, Z by simp]
  apply sum_le_sum
  intro ξ _
  let T := badPrimes ξ (candidates a I) σ H
  have ht d (hd : d ∈ T) := mem_filter.mp hd
  let s (d : Nat.Primes) := if hd : d ∈ T then (ht d hd).2.choose else 0
  have hs d (hd : d ∈ T) : s d ∈ twistRectangle σ H ∧ entireL (quadTwist ξ d) (s d) = 0 := by
    simpa only [s,dite_eq_left hd] using (ht d hd).2.choose_spec
  refine count_from_shells ξ T s hX hXL hL hσ hσ' ?_ hs ?_ P ?_
  · intro d hd
    exact (hD _ (ht d hd).1).2
  · intro d hd
    apply le_trans _ hprice
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact cutoff_price (hD _ (ht d hd).1).1 (hX.trans hXL) hσ (hs d hd).1
  · intro j _
    have hJ : 1 ≤ J j := (Nat.le_mul_of_pos_right X (by positivity)).trans' hX
    have hA := detector_shell_subpower hη (J j)
    apply sieve_witness_moment hS ξ T _ s hV hJ hσ (le_trans (Nat.cast_nonneg _) hA)
    · intro d hd
      exact ⟨(hD _ (ht d hd).1).1,(hD _ (ht d hd).1).2.1⟩
    · intro d hd
      have hz := (hs d hd).1
      refine ⟨hz.1.1,(Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
      rw [abs_of_nonneg (hσ.le.trans hz.1.1)]
      exact add_le_add hz.1.2 (abs_le.mpr hz.2)
    · intro n hn
      apply (norm_detectorCoeff ..).trans (le_trans _ hA)
      exact_mod_cast Finset.le_sup (f:=fun n : ℕ ↦ n.divisors.card) hn

end TrackA36.Density
