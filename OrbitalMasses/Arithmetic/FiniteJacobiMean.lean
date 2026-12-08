-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Arithmetic.SquareSieve

noncomputable section
open Nat Finset Real NumberTheorySymbols jacobiSym TrackA36.Density
open scoped Classical
namespace TrackA43.FiniteJacobi

/-- An odd-part square has one of just two possible square classes. -/
theorem square_or_double {t : ℕ} (h : IsSquare (ordCompl[2] t)) :
    IsSquare t ∨ IsSquare (2*t) := by
  obtain ⟨l,hl⟩ := h
  have ht : 2^t.factorization 2*(l*l)=t := by rw [←hl, ordProj_mul_ordCompl_eq_self]
  obtain ⟨k,hk | hk⟩ := (t.factorization 2).even_or_odd'
  · left
    rw [hk,pow_mul'] at ht
    exact ⟨2^k*l, by rw [←ht];ring⟩
  · right
    rw [hk,pow_succ,pow_mul'] at ht
    exact ⟨2^(k+1)*l, by rw [←ht,pow_succ];ring⟩

private def bad (I : Finset ℕ+) := (I ×ˢ I).filter fun p => IsSquare (ordCompl[2] (p.1*p.2:ℕ))

private theorem square_card {δ : ℝ} (hδ : 0<δ) (N : ℕ) :
    ((TrackA37.Sieve.pairs (Icc 1 N)).card:ℝ) ≤ divisorConstant (δ/2)*(N:ℝ)^(1+δ) := by
  have h := TrackA37.Sieve.square_charge (s:=δ/2) (A:=1) (half_pos hδ) (Icc 1 N)
    (fun _ => (1:ℂ)) (Subset.rfl) (by simp)
  simpa [show δ/2+δ/2=δ by ring] using h

private theorem constant_nonneg {δ : ℝ} (hδ : 0<δ) : 0 ≤ divisorConstant (δ/2) := by
  have h := sub_pos.2 (Real.one_lt_rpow (by norm_num : (1:ℝ)<2) (half_pos hδ))
  unfold divisorConstant
  positivity

/-- The ordinary and doubled rectangles are counted separately. In the first the side
length is N; only the second needs the bound 2N. -/
theorem exceptional_card {δ : ℝ} (hδ : 0<δ) {N : ℕ} (I : Finset ℕ+)
    (hI : ∀ n∈I, n.val≤N) :
    ((bad I).card:ℝ) ≤ ((1+(2:ℝ)^(1+δ))*divisorConstant (δ/2))*(N:ℝ)^(1+δ) := by
  let sq (p : ℕ+ × ℕ+) := IsSquare (p.1*p.2:ℕ)
  have pieces : ((bad I).filter sq).card + ((bad I).filter fun p => ¬sq p).card = (bad I).card :=
    card_filter_add_card_filter_not ..
  have mems {p : ℕ+ × ℕ+} (hp : p∈bad I) :
      p.1.val≤N ∧ p.2.val≤N ∧ IsSquare (ordCompl[2] (p.1*p.2:ℕ)) := by
    obtain ⟨hij,hs⟩ := mem_filter.mp hp
    exact ⟨hI _ (mem_product.mp hij).1,hI _ (mem_product.mp hij).2,hs⟩
  have ordinary : ((bad I).filter sq).card ≤ (TrackA37.Sieve.pairs (Icc 1 N)).card := by
    apply card_le_card_of_injOn (fun p : ℕ+ × ℕ+ => (p.1.val,p.2.val))
    · intro p hp
      obtain ⟨hb,hs⟩ := mem_filter.mp hp
      obtain ⟨hn,hm,-⟩ := mems hb
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨p.1.pos,hn⟩,mem_Icc.mpr ⟨p.2.pos,hm⟩⟩,hs⟩
    · intro p _ q _ h
      exact Prod.ext (PNat.eq (congrArg Prod.fst h)) (PNat.eq (congrArg Prod.snd h))
  have doubled : ((bad I).filter fun p => ¬sq p).card ≤ (TrackA37.Sieve.pairs (Icc 1 (2*N))).card := by
    apply card_le_card_of_injOn (fun p : ℕ+ × ℕ+ => (2*p.1.val,p.2.val))
    · intro p hp
      obtain ⟨hb,hs⟩ := mem_filter.mp hp
      obtain ⟨hn,hm,hodd⟩ := mems hb
      change (2*p.1.val,p.2.val) ∈ TrackA37.Sieve.pairs (Icc 1 (2*N))
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨by have := p.1.pos;omega, by omega⟩,
        mem_Icc.mpr ⟨p.2.pos,by omega⟩⟩,?_⟩
      simpa only [mul_assoc] using (square_or_double hodd).resolve_left hs
    · intro p _ q _ h
      have h1 : 2*p.1.val=2*q.1.val := congrArg Prod.fst h
      exact Prod.ext (PNat.eq (by omega)) (PNat.eq (congrArg Prod.snd h))
  have h₁ := (show (((bad I).filter sq).card:ℝ) ≤ _ by exact_mod_cast ordinary).trans (square_card hδ N)
  have h₂ := (show (((bad I).filter fun p => ¬sq p).card:ℝ) ≤ _ by exact_mod_cast doubled).trans
    (square_card hδ (2*N))
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num : (0:ℝ)≤2) (Nat.cast_nonneg N)] at h₂
  rw [←pieces,Nat.cast_add]
  linarith only [h₁,h₂]

/-- Finite Jacobi moment with the exact A33 shape and an explicit diagonal constant. -/
theorem dyadic {δ : ℝ} (hδ : 0<δ) :
    ∃ C : ℝ, 0≤C ∧ ∀ (X N : ℕ) (I : Finset ℕ+) (a : ℕ+→ℂ) (A : ℝ),
      0<N → 0≤A → (∀ n∈I, n.val≤N ∧ ‖a n‖≤A) →
      ∑ v ∈ Ioc 0 X, ‖∑ n ∈ I, a n*(J(-v | ordCompl[2] (n:ℕ)):ℂ)‖^2 ≤
       A^2*(C*X*(N:ℝ)^(1+δ)+2*(1+2/δ)*(N:ℝ)^(3+δ)) := by
  let C := (1+(2:ℝ)^(1+δ))*divisorConstant (δ/2)
  refine ⟨C, mul_nonneg (by positivity) (constant_nonneg hδ),?_⟩
  intro X N I a A hN hA hall
  let P := I ×ˢ I
  let K := 2*(1+2/δ)
  let Q := (N:ℝ)^(1+δ)
  have hp : 0<(N:ℝ) := by exact_mod_cast hN
  have hk : 0≤K := by dsimp [K];positivity
  have hq : 0≤Q := Real.rpow_nonneg hp.le _
  have hI : ∀ n∈I,n.val≤N := fun n hn => (hall n hn).1
  have hcard : I.card≤N := by
    have h : I.image PNat.val ⊆ Icc 1 N := by
      rintro x hx
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
      exact mem_Icc.mpr ⟨n.pos,hI n hn⟩
    simpa [card_image_of_injective _ PNat.coe_injective] using card_le_card h
  have budget (p : ℕ+ × ℕ+) (h : p∈P) :
      ‖a p.1‖*‖a p.2‖*(if IsSquare (ordCompl[2] (p.1*p.2:ℕ))
        then (X:ℝ) else K*((p.1*p.2:ℕ):ℝ)^(1/2+δ/2:ℝ)) ≤
      A^2*((if IsSquare (ordCompl[2] (p.1*p.2:ℕ)) then (X:ℝ) else 0) + K*Q) := by
    obtain ⟨hn,hm⟩ := mem_product.mp h
    apply mul_le_mul _ _ (by split <;> positivity) (sq_nonneg _)
    · rw [sq]
      exact mul_le_mul (hall _ hn).2 (hall _ hm).2 (norm_nonneg _) hA
    · split
      · exact le_add_of_nonneg_right (mul_nonneg hk hq)
      · rw [zero_add]
        apply mul_le_mul_of_nonneg_left _ hk
        have hnm : ((p.1*p.2:ℕ):ℝ) ≤ (N:ℝ)^2 := by
          rw [Nat.cast_mul,sq]
          gcongr <;> exact_mod_cast (by first | exact hI _ hn | exact hI _ hm)
        calc _ ≤ ((N:ℝ)^2)^(1/2+δ/2:ℝ) :=
                  Real.rpow_le_rpow (by positivity) hnm (by positivity)
             _ = _ := by
               rw [←rpow_natCast_mul hp.le]
               dsimp [Q]
               congr 1
               ring
  have hdiag : (∑ p∈P, if IsSquare (ordCompl[2] (p.1*p.2:ℕ)) then (X:ℝ) else 0)
      = (bad I).card*X := by rw [←sum_filter]; simp [bad,P]
  have hP : (P.card:ℝ) ≤ (N:ℝ)^2 := by
    dsimp [P]
    rw [card_product,Nat.cast_mul,sq]
    gcongr
  have hbad : ((bad I).card:ℝ) ≤ C*Q := exceptional_card hδ I hI
  have hsum := sum_le_sum budget
  have hshape : (∑ p∈P, A^2*((if IsSquare (ordCompl[2] (p.1*p.2:ℕ)) then (X:ℝ) else 0)+K*Q)) =
      A^2*((bad I).card*X+P.card*(K*Q)) := by
    rw [←mul_sum,sum_add_distrib,hdiag,sum_const,nsmul_eq_mul]
  rw [hshape] at hsum
  apply (TrackA33.jacobi_polynomial_second_moment X I a hδ).trans
  rw [←sum_product']
  refine hsum.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  calc (bad I).card*(X:ℝ)+P.card*(K*Q) ≤ C*Q*X+(N:ℝ)^2*(K*Q) := by gcongr
       _ = _ := by
         rw [show (3+δ:ℝ)=2+(1+δ) by ring, rpow_add hp (2:ℝ) (1+δ),rpow_two]
         dsimp [Q,K]
         ring

end TrackA43.FiniteJacobi
