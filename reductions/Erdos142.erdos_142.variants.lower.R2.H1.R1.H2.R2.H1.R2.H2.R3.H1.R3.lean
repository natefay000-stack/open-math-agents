import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Absolute progression bounds for minimizing subsets

In a sufficiently large prime field, omit an initial even interval of density
between 2/7 and 1/3. The three coordinates in a random affine progression are
pairwise uniform. A count with same-parity endpoints in the omitted interval
bounds its progression density below by half the square of its density.
The complement has a smaller progression density than the cube of its vertex
density. The minimizing-set inequality and Jensen then give at most 20
positive-step progressions per point and at most 62 incident progressions per
point in each minimizing set.

The two remaining cases retain the small and large sumset distinction of
@cbastean's PR 51046 and add these absolute progression bounds. The affine
sampling code is from @cbastean's commit f78b6310ecea4e8d5f1d89af3751fcce2f05cd42,
which implements @archodev's minimizing-set argument in that pull request.
The complementary interval count and moment calculation were developed with
GPT-6.2 Astra. The sparse case and final glue adapt PR 51046.
-/

open scoped BigOperators

namespace OMA.PrimeMask142

section FiniteField

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private def endpoints (two : (2 : F) ≠ 0) : F × F ≃ F × F where
  toFun p := (p.1, 2 * p.2 - p.1)
  invFun p := (p.1, (p.2 + p.1) / 2)
  left_inv := by
    intro p
    apply Prod.ext
    · rfl
    · dsimp
      field_simp
      ring
  right_inv := by
    intro p
    apply Prod.ext
    · rfl
    · dsimp
      field_simp
      ring

private def midpointAndEnd : F × F ≃ F × F where
  toFun p := (p.2, 2 * p.2 - p.1)
  invFun p := (2 * p.1 - p.2, p.1)
  left_inv := by
    intro p
    apply Prod.ext
    · dsimp; ring
    · rfl
  right_inv := by
    intro p
    apply Prod.ext
    · rfl
    · dsimp; ring

omit [Field F] in
private theorem count_pair (e : F × F ≃ F × F) (G H : Finset F) :
    (Finset.univ.filter (fun p => (e p).1 ∈ G ∧ (e p).2 ∈ H)).card = G.card * H.card := by
  rw [← Finset.card_product]
  apply Finset.card_equiv e
  intro p
  simp [Finset.mem_product]

/-- Ordered pairs of a start and midpoint whose full progression lies in S. -/
private def progressions (S : Finset F) : Finset (F × F) :=
  Finset.univ.filter (fun p => p.1 ∈ S ∧ p.2 ∈ S ∧ 2 * p.2 - p.1 ∈ S)

/-- Pairwise independence gives the exact count for an omitted mask and its
complement, using the start, midpoint and end of a random affine progression. -/
theorem complement_count (G : Finset F) (two : (2 : F) ≠ 0) :
    (progressions (Finset.univ \ G)).card + 3 * Fintype.card F * G.card + (progressions G).card =
      Fintype.card F ^ 2 + 3 * G.card ^ 2 := by
  let U : Finset (F × F) := Finset.univ
  let A (p : F × F) := p.1 ∈ G
  let B (p : F × F) := p.2 ∈ G
  let C (p : F × F) := 2 * p.2 - p.1 ∈ G
  let bit (r : Prop) [Decidable r] : ℕ := if r then 1 else 0
  have pt (p : F × F) :
      bit (¬A p ∧ ¬B p ∧ ¬C p) + bit (A p) + bit (B p) + bit (C p) + bit (A p ∧ B p ∧ C p) =
      1 + bit (A p ∧ B p) + bit (A p ∧ C p) + bit (B p ∧ C p) := by
    by_cases ha : A p <;> by_cases hb : B p <;> by_cases hc : C p <;> simp [bit, ha, hb, hc]
  have get (r : F × F → Prop) [DecidablePred r] : (∑ x ∈ U, bit (r x)) = (U.filter r).card := by
    change (∑ x ∈ U, if r x then (1 : ℕ) else 0) = _
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, Nat.mul_one] <;> rfl
  have total := Finset.sum_congr (rfl : U = U) (fun p _ => pt p)
  simp only [Finset.sum_add_distrib, get, Finset.sum_const, nsmul_eq_mul, Nat.mul_one, Nat.cast_id] at total
  have a : (U.filter A).card = G.card * Fintype.card F := by
    simpa [U, A] using count_pair (Equiv.refl (F × F)) G Finset.univ
  have b : (U.filter B).card = G.card * Fintype.card F := by
    simpa [U, B] using count_pair (Equiv.prodComm F F) G Finset.univ
  have c : (U.filter C).card = Fintype.card F * G.card := by
    simpa [U, C, endpoints] using count_pair (endpoints two) Finset.univ G
  have ab : (U.filter fun p => A p ∧ B p).card = G.card * G.card := by
    rw [← Finset.card_product]
    apply Finset.card_equiv (Equiv.refl (F × F))
    intro p
    simp [U, A, B, Finset.mem_product]
  have ac : (U.filter fun p => A p ∧ C p).card = G.card * G.card :=
    count_pair (endpoints two) G G
  have bc : (U.filter fun p => B p ∧ C p).card = G.card * G.card :=
    count_pair midpointAndEnd G G
  have hf : (U.filter fun p => ¬A p ∧ ¬B p ∧ ¬C p) = progressions (Finset.univ \ G) := by
    ext p
    simp [U, A, B, C, progressions]
  have hg : (U.filter fun p => A p ∧ B p ∧ C p) = progressions G := rfl
  have hn : U.card = Fintype.card F * Fintype.card F := by simp [U]
  rw [hf, hg, a, b, c, ab, ac, bc, hn, Nat.mul_comm G.card (Fintype.card F)] at total
  rw [pow_two, pow_two, Nat.mul_assoc]
  omega

end FiniteField

/-- The omitted mask consisting of the initial m residues. -/
private def initial (p m : ℕ) [NeZero p] : Finset (ZMod p) :=
  Finset.univ.filter fun z => z.val < m

theorem initial_card {p m : ℕ} [NeZero p] (hm : m ≤ p) : (initial p m).card = m := by
  calc
    (initial p m).card = (Finset.range m).card := by
      apply Finset.card_nbij' ZMod.val (fun x : ℕ => (x : ZMod p))
      · intro z hz
        exact Finset.mem_range.mpr ((Finset.mem_filter.mp hz).2)
      · intro x hx
        have hx' := Finset.mem_range.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [ZMod.val_natCast_of_lt (hx'.trans_le hm)]; exact hx'⟩
      · intro z _
        exact ZMod.natCast_zmod_val z
      · intro x hx
        exact ZMod.val_natCast_of_lt ((Finset.mem_range.mp hx).trans_le hm)
    _ = m := Finset.card_range _

/-- For an initial interval of even cardinality, count same-parity endpoints.
This lower bound is enough for the complement estimate and has no rounding loss. -/
theorem initial_progressions {p k : ℕ} [Fact p.Prime] (h : 2 * k ≤ p) :
    2 * k ^ 2 ≤ (progressions (initial p (2*k))).card := by
  classical
  let domain := (Finset.range 2).product ((Finset.range k).product (Finset.range k))
  let f (x : ℕ × ℕ × ℕ) : ZMod p × ZMod p :=
    ((2*x.2.1+x.1 : ℕ), (x.2.1+x.2.2+x.1 : ℕ))
  have hcard : domain.card = 2*k^2 := by simp [domain, Finset.card_product, pow_two]
  rw [← hcard]
  apply Finset.card_le_card_of_injOn f
  · intro x hx
    have hx' := Finset.mem_product.mp hx
    have e := Finset.mem_range.mp hx'.1
    have ex := Finset.mem_range.mp (Finset.mem_product.mp hx'.2).1
    have ey := Finset.mem_range.mp (Finset.mem_product.mp hx'.2).2
    have v₁ : 2*x.2.1+x.1 < 2*k := by omega
    have v₂ : x.2.1+x.2.2+x.1 < 2*k := by omega
    have v₃ : 2*x.2.2+x.1 < 2*k := by omega
    have third : 2 * (f x).2 - (f x).1 = (2*x.2.2+x.1 : ℕ) := by
      simp only [f, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      ring
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [initial, Finset.mem_filter, Finset.mem_univ, true_and, third]
    change (((2*x.2.1+x.1 : ℕ) : ZMod p).val < 2*k) ∧
      (((x.2.1+x.2.2+x.1 : ℕ) : ZMod p).val < 2*k) ∧
      (((2*x.2.2+x.1 : ℕ) : ZMod p).val < 2*k)
    rw [ZMod.val_natCast_of_lt (v₁.trans_le h), ZMod.val_natCast_of_lt (v₂.trans_le h),
      ZMod.val_natCast_of_lt (v₃.trans_le h)]
    exact ⟨v₁,v₂,v₃⟩
  · intro x hx y hy e
    have vals {z : ℕ × ℕ × ℕ} (hz : z ∈ domain) : z.1 < 2 ∧ z.2.1 < k ∧ z.2.2 < k := by
      simpa [domain, Finset.mem_product] using hz
    obtain ⟨x₀,x₁,x₂⟩ := vals hx
    obtain ⟨y₀,y₁,y₂⟩ := vals hy
    have first := congrArg (fun z : ZMod p × ZMod p => z.1.val) e
    have second := congrArg (fun z : ZMod p × ZMod p => z.2.val) e
    simp only [f, ZMod.val_natCast_of_lt (by omega : 2*x.2.1+x.1 < p),
      ZMod.val_natCast_of_lt (by omega : 2*y.2.1+y.1 < p)] at first
    simp only [f, ZMod.val_natCast_of_lt (by omega : x.2.1+x.2.2+x.1 < p),
      ZMod.val_natCast_of_lt (by omega : y.2.1+y.2.2+y.1 < p)] at second
    have h₀ : x.1 = y.1 := by omega
    have h₁ : x.2.1 = y.2.1 := by omega
    have h₂ : x.2.2 = y.2.2 := by omega
    exact Prod.ext h₀ (Prod.ext h₁ h₂)

end OMA.PrimeMask142


/-! Finite affine sampling for Albert (@archodev)'s argument on Erdős #142,
PR 51046. The sampled sets and ordered positive-step triples are exactly the
ones counted in the two branches of that reduction. -/

namespace AlbertAffine
open Finset

private abbrev line (p : ℕ) := ZMod p × ZMod p

private def triples (N : ℕ) (S : Finset ℕ) :=
  (S ×ˢ Icc 1 N).filter (fun w => w.1+w.2 ∈ S ∧ w.1+2*w.2 ∈ S)

variable {p : ℕ} [Fact p.Prime]

private def sample (F : Finset (ZMod p)) (S : Finset ℕ) (w : line p) :=
  S.filter fun x : ℕ => w.1*(x:ZMod p)+w.2 ∈ F

private def good (F : Finset (ZMod p)) : Finset (line p) :=
  univ.filter fun z => z.1 ∈ F ∧ z.1+z.2 ∈ F ∧ z.1+2*z.2 ∈ F

private def coords (x d : ZMod p) (hd : d≠0) : line p ≃ line p where
  toFun w := (w.1*x+w.2,w.1*d)
  invFun z := (z.2/d,z.1-(z.2/d)*x)
  left_inv w := by ext <;> simp [hd]
  right_inv z := by ext <;> simp [hd]

private lemma double_count {α β : Type*} (A : Finset α) (B : Finset β)
    (R : α → β → Prop) [∀ a, DecidablePred (R a)] [∀ b, DecidablePred (fun a => R a b)] :
    ∑ a ∈ A, (B.filter (R a)).card = ∑ b ∈ B, (A.filter fun a => R a b).card := by
  classical
  simp_rw [card_filter]
  exact sum_comm

private lemma good_preimage (F : Finset (ZMod p)) (x d : ZMod p) (hd : d≠0) :
    (univ.filter fun w : line p => w.1*x+w.2 ∈ F ∧ w.1*(x+d)+w.2 ∈ F ∧
      w.1*(x+2*d)+w.2 ∈ F).card = (good F).card := by
  classical
  apply card_bij' (fun w _ => coords x d hd w) (fun z _ => (coords x d hd).symm z)
  · intro w hw
    obtain ⟨h₁,h₂,h₃⟩ := (mem_filter.mp hw).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,h₁,?_,?_⟩
    · convert h₂ using 1; dsimp [coords]; ring
    · convert h₃ using 1; dsimp [coords]; ring
  · intro z hz
    let w := (coords x d hd).symm z
    have e := (coords x d hd).apply_symm_apply z
    have ex : w.1*x+w.2 = z.1 := congrArg Prod.fst e
    have ed : w.1*d = z.2 := congrArg Prod.snd e
    obtain ⟨h₁,h₂,h₃⟩ := (mem_filter.mp hz).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,ex ▸ h₁,?_,?_⟩
    · change w.1*(x+d)+w.2 ∈ F
      rwa [show w.1*(x+d)+w.2=(w.1*x+w.2)+w.1*d by ring, ex, ed]
    · change w.1*(x+2*d)+w.2 ∈ F
      rwa [show w.1*(x+2*d)+w.2=(w.1*x+w.2)+2*(w.1*d) by ring, ex, ed]
  · intro w _; exact (coords x d hd).symm_apply_apply w
  · intro z _; exact (coords x d hd).apply_symm_apply z

private lemma single_preimage (F : Finset (ZMod p)) (x : ZMod p) :
    (univ.filter fun w : line p => w.1*x+w.2 ∈ F).card = F.card*p := by
  classical
  let e := coords x 1 (one_ne_zero : (1:ZMod p)≠0)
  have hh : (univ.filter fun w : line p => w.1*x+w.2 ∈ F).card =
      (F ×ˢ (univ : Finset (ZMod p))).card := by
    apply card_bij' (fun w _ => e w) (fun z _ => e.symm z)
    · intro w hw; exact mem_product.mpr ⟨(mem_filter.mp hw).2,mem_univ _⟩
    · intro z hz
      have he := congrArg Prod.fst (e.apply_symm_apply z)
      change (e.symm z).1*x+(e.symm z).2=z.1 at he
      exact mem_filter.mpr ⟨mem_univ _,he ▸ (mem_product.mp hz).1⟩
    · intro w _; exact e.symm_apply_apply w
    · intro z _; exact e.apply_symm_apply z
  simpa using hh

theorem vertex_total (F : Finset (ZMod p)) (S : Finset ℕ) :
    ∑ w : line p, (sample F S w).card = S.card*(F.card*p) := by
  unfold sample
  rw [double_count]
  simp [single_preimage]

theorem triple_total {N : ℕ} (hN : N<p) (F : Finset (ZMod p)) (S : Finset ℕ) :
    ∑ w : line p, (triples N (sample F S w)).card = (triples N S).card*(good F).card := by
  classical
  let R (w : line p) (z : ℕ × ℕ) : Prop := w.1*(z.1:ZMod p)+w.2 ∈ F ∧
    w.1*((z.1:ZMod p)+z.2)+w.2 ∈ F ∧ w.1*((z.1:ZMod p)+2*z.2)+w.2 ∈ F
  let : ∀ w, DecidablePred (R w) := fun _ => Classical.decPred _
  have eqF (w : line p) : triples N (sample F S w) = (triples N S).filter (R w) := by
    ext z
    simp [triples,sample,R,and_assoc,and_left_comm,and_comm]
  simp_rw [eqF]
  rw [double_count]
  calc ∑ z ∈ triples N S, (univ.filter fun w : line p => R w z).card =
        ∑ _z ∈ triples N S, (good F).card := by
          refine sum_congr rfl fun z hz => ?_
          have hd := mem_Icc.mp (mem_product.mp (mem_filter.mp hz).1).2
          have hn : (z.2:ZMod p) ≠ 0 := by
            intro h
            have hh := (ZMod.natCast_eq_zero_iff z.2 p).mp h
            have := Nat.le_of_dvd (by omega : 0<z.2) hh
            omega
          rw [← good_preimage F (z.1:ZMod p) (z.2:ZMod p) hn]
          congr 1
          ext w
          simp only [mem_filter,mem_univ,true_and,R]
       _ = _ := by simp

end AlbertAffine

namespace OMA.AdaptiveProgAffine

/-- Identify @cbastean's (start, difference) convention with the finite-mask
count in (start, midpoint) coordinates. -/
theorem good_as_start_mid {p : ℕ} [Fact p.Prime] (F : Finset (ZMod p)) :
    (AlbertAffine.good F).card =
      (Finset.univ.filter (fun u : ZMod p × ZMod p =>
        u.1 ∈ F ∧ u.2 ∈ F ∧ 2*u.2-u.1 ∈ F)).card := by
  let e : AlbertAffine.line p ≃ AlbertAffine.line p :=
    { toFun := fun w => (w.1, w.1+w.2)
      invFun := fun z => (z.1,z.2-z.1)
      left_inv := by intro w; ext <;> simp
      right_inv := by intro w; ext <;> simp }
  apply Finset.card_equiv e
  intro w
  simp only [AlbertAffine.good, Finset.mem_filter, Finset.mem_univ, true_and]
  change (w.1 ∈ F ∧ w.1+w.2 ∈ F ∧ w.1+2*w.2 ∈ F) ↔
    (w.1 ∈ F ∧ w.1+w.2 ∈ F ∧ 2*(w.1+w.2)-w.1 ∈ F)
  rw [show 2*(w.1+w.2)-w.1=w.1+2*w.2 by ring]

end OMA.AdaptiveProgAffine

/-!
The finite moment argument adapts @archodev's PR 51046 comment and @cbastean's
AlbertMoment proof (commit f78b6310ecea4e8d5f1d89af3751fcce2f05cd42).
The general survival parameter and the complementary interval estimates below
give stronger bounds for the positive-step triple count of a minimizing set.
-/

open Finset

namespace OMA.ComplementMaskMoment

/-- First and third moments suffice for arbitrary vertex and triple survival
parameters, with no restriction on their ratio. -/
theorem moment_budget {ι : Type*} (I : Finset ι) (X Y : ι → ℝ) {s t ρ τ : ℝ}
    (hs : 0 < s) (ht : 0 ≤ t) (hI : I.Nonempty)
    (hX : ∀ i ∈ I, 0 ≤ X i)
    (hmin : ∀ i ∈ I, (s+t) * (X i)^3 ≤ s^3 * (X i + Y i))
    (hsize : (∑ i ∈ I, X i) / I.card = ρ*s)
    (hcount : (∑ i ∈ I, Y i) / I.card ≤ τ*t) :
    (ρ^3-τ)*t ≤ (ρ-ρ^3)*s := by
  have hc : (0 : ℝ) < I.card := by exact_mod_cast card_pos.mpr hI
  have hj : (ρ*s)^3 ≤ (∑ i ∈ I, (X i)^3) / I.card := by
    rw [← hsize, div_pow]
    apply (div_le_div_iff₀ (pow_pos hc 3) hc).mpr
    have h : (∑ i ∈ I, X i)^3 ≤ (I.card : ℝ)^2 * ∑ i ∈ I, (X i)^3 :=
      pow_sum_le_card_mul_sum_pow hX 2
    nlinarith only [mul_le_mul_of_nonneg_right h hc.le]
  have hh := sum_le_sum hmin
  rw [← mul_sum, ← mul_sum, sum_add_distrib] at hh
  have hraw : (s+t)*(ρ*s)^3 ≤ s^3*(ρ*s + τ*t) := calc
    _ ≤ (s+t)*((∑ i ∈ I, (X i)^3)/I.card) :=
      mul_le_mul_of_nonneg_left hj (add_nonneg hs.le ht)
    _ = ((s+t)*(∑ i ∈ I, (X i)^3))/I.card := by ring
    _ ≤ (s^3*((∑ i ∈ I, X i)+(∑ i ∈ I, Y i)))/I.card :=
      div_le_div_of_nonneg_right hh hc.le
    _ = s^3*((∑ i ∈ I, X i)/I.card + (∑ i ∈ I, Y i)/I.card) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hsize.le hcount) (by positivity)
  apply (mul_le_mul_iff_left₀ (pow_pos hs 3)).mp
  nlinarith only [hraw]

/-- For an omitted set of density g whose triple survival is at least g²/2,
inclusion-exclusion bounds the retained triple density by 1-3g+5g²/2. -/
theorem complement_budget {ι : Type*} (I : Finset ι) (X Y : ι → ℝ) {s t g : ℝ}
    (hs : 0 < s) (ht : 0 ≤ t) (hI : I.Nonempty)
    (hX : ∀ i ∈ I, 0 ≤ X i)
    (hmin : ∀ i ∈ I, (s+t)*(X i)^3 ≤ s^3*(X i+Y i))
    (hsize : (∑ i ∈ I, X i) / I.card = (1-g)*s)
    (hcount : (∑ i ∈ I, Y i) / I.card ≤ (1-3*g+5*g^2/2)*t) :
    g^2*(1/2-g)*t ≤ ((1-g)-(1-g)^3)*s := by
  have h := moment_budget I X Y hs ht hI hX hmin hsize hcount
  nlinarith only [h]

/-- A whole interval of rational mask densities gives a bound of twenty. -/
theorem twenty_of_budget {s t g : ℝ} (hs : 0 ≤ s)
    (hg₀ : 2/7 ≤ g) (hg₁ : g ≤ 1/3)
    (h : g^2*(1/2-g)*t ≤ ((1-g)-(1-g)^3)*s) : t ≤ 20*s := by
  have hg : 0 < g := by linarith
  have hgap : 0 < g^2*(1/2-g) := mul_pos (pow_pos hg _) (by linarith)
  have hfactor : (1-g)-(1-g)^3 ≤ 20*(g^2*(1/2-g)) := by
    have hp := mul_nonneg (mul_nonneg hg.le (by linarith : 0 ≤ 7*g-2))
      (by linarith : 0 ≤ 1-3*g)
    nlinarith only [hp]
  apply (mul_le_mul_iff_right₀ hgap).mp
  calc
    _ ≤ ((1-g)-(1-g)^3)*s := h
    _ ≤ (20*(g^2*(1/2-g)))*s := mul_le_mul_of_nonneg_right hfactor hs
    _ = _ := by ring

theorem rational_budget {s t : ℝ}
    (h : (5/16:ℝ)^2*(1/2-5/16)*t ≤ ((1-5/16)-(1-5/16)^3)*s) :
    5*t ≤ 99*s := by
  norm_num at h
  linarith only [h]

end OMA.ComplementMaskMoment

namespace OMA.PrimeMinimizer142

open Finset AlbertAffine OMA.PrimeMask142 OMA.ComplementMaskMoment

/-- The complement of an initial even interval in a sufficiently large prime
field bounds the average number of progressions in every minimizing subset. -/
theorem few_progressions {N : ℕ} {A S : Finset ℕ} (hSA : S ⊆ A) (hs : S.Nonempty)
    (hmin : ∀ B ⊆ A, B.Nonempty →
      (S.card + (triples N S).card) * B.card ^ 3 ≤ (B.card + (triples N B).card) * S.card ^ 3) :
    (triples N S).card ≤ 20 * S.card := by
  classical
  obtain ⟨p, hlarge, hp⟩ := Nat.exists_infinite_primes (max (N + 1) 42)
  letI : Fact p.Prime := ⟨hp⟩
  have hNp : N < p := (Nat.lt_succ_self _).trans_le ((le_max_left _ _).trans hlarge)
  have h42 : 42 ≤ p := (le_max_right _ _).trans hlarge
  let k := p / 6
  let m := 2*k
  have hm : m ≤ p := by dsimp [m, k]; omega
  have two : (2 : ZMod p) ≠ 0 := by
    intro e
    have et := congrArg ZMod.val e
    change (((2 : ℕ) : ZMod p).val) = (0 : ZMod p).val at et
    rw [ZMod.val_natCast_of_lt (by omega : 2 < p), ZMod.val_zero] at et
    omega
  let G := initial p m
  let R : Finset (ZMod p) := univ \ G
  let g : ℝ := (m : ℝ) / p
  let I : Finset (line p) := univ
  let X (w : line p) : ℝ := (sample R S w).card
  let Y (w : line p) : ℝ := (triples N (sample R S w)).card
  have ppos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hg₀ : (2/7 : ℝ) ≤ g := by
    have h : 2 * p ≤ 7 * m := by dsimp [m, k]; omega
    apply (le_div_iff₀ ppos).mpr
    have hr : 2 * (p : ℝ) ≤ 7 * (m : ℝ) := by exact_mod_cast h
    linarith only [hr]
  have hg₁ : g ≤ 1/3 := by
    have h : 3 * m ≤ p := by dsimp [m,k]; omega
    apply (div_le_iff₀ ppos).mpr
    have hr : 3 * (m : ℝ) ≤ (p : ℝ) := by exact_mod_cast h
    linarith only [hr]
  have gc : G.card = m := initial_card hm
  have rc : (R.card : ℝ) + (m : ℝ) = (p : ℝ) := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ G)
    rw [gc, Finset.card_univ, ZMod.card] at h
    exact_mod_cast h
  have hc : (I.card : ℝ) = (p : ℝ)^2 := by simp [I, line, pow_two]
  have vx : (∑ w ∈ I, X w) = (S.card : ℝ) * (R.card * p) := by
    dsimp [I, X]
    exact_mod_cast vertex_total R S
  have tx : (∑ w ∈ I, Y w) = ((triples N S).card : ℝ) * (good R).card := by
    dsimp [I, Y]
    exact_mod_cast triple_total hNp R S
  have hsize : (∑ w ∈ I, X w) / I.card = (1-g) * S.card := by
    rw [hc, vx]
    dsimp [g]
    field_simp
    linarith only [rc]
  have low : (m : ℝ)^2 / 2 ≤ ((progressions G).card : ℝ) := by
    have hl : (2 : ℝ) * (k : ℝ)^2 ≤ ((progressions G).card : ℝ) := by
      exact_mod_cast initial_progressions (p := p) (k := k) hm
    dsimp [m]
    push_cast
    nlinarith only [hl]
  have complement := complement_count G two
  change (progressions R).card + 3 * Fintype.card (ZMod p) * G.card + (progressions G).card = _ at complement
  rw [ZMod.card, gc] at complement
  have co : ((progressions R).card : ℝ) + 3 * (p : ℝ) * (m : ℝ) + ((progressions G).card : ℝ) =
      (p : ℝ)^2 + 3 * (m : ℝ)^2 := by exact_mod_cast complement
  have identified : (good R).card = (progressions R).card := OMA.AdaptiveProgAffine.good_as_start_mid R
  have frac : ((good R).card : ℝ) / (p : ℝ)^2 ≤ 1 - 3*g + 5*g^2/2 := by
    rw [identified]
    apply (div_le_iff₀ (pow_pos ppos _)).mpr
    calc
      _ ≤ (p : ℝ)^2 - 3*(p : ℝ)*(m : ℝ) + 5*(m : ℝ)^2/2 := by linarith only [co, low]
      _ = _ := by dsimp [g]; field_simp <;> ring
  have hcount : (∑ w ∈ I, Y w) / I.card ≤ (1-3*g+5*g^2/2) * (triples N S).card := by
    rw [tx, hc, mul_div_assoc, mul_comm (1-3*g+5*g^2/2)]
    exact mul_le_mul_of_nonneg_left frac (by positivity)
  have opt (w : line p) (_ : w ∈ I) :
      ((S.card : ℝ) + (triples N S).card) * (X w)^3 ≤ (S.card : ℝ)^3 * (X w + Y w) := by
    let B := sample R S w
    have sub : B ⊆ A := (filter_subset _ _).trans hSA
    change ((S.card : ℝ) + (triples N S).card) * (B.card : ℝ)^3 ≤
      (S.card : ℝ)^3 * ((B.card : ℝ) + (triples N B).card)
    rcases B.eq_empty_or_nonempty with h | h
    · rw [h]
      simp [triples]
    · rw [mul_comm ((S.card : ℝ)^3)]
      exact_mod_cast hmin B sub h
  have hs' : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hs
  have bound := complement_budget I X Y hs' (by positivity) (by simp [I])
    (fun w _ => by dsimp [X]; positivity) opt hsize hcount
  exact_mod_cast twenty_of_budget hs'.le hg₀ hg₁ bound

end OMA.PrimeMinimizer142

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R3

open Finset

def H1 : Prop :=
  ∃ K : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Finset.Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N * (A ∩ Finset.Icc (t + 1) (t + M)).card ^ 3 < M * A.card ^ 3) →
    N < A.card ^ 3 →
    4 * N < ((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card →
    N * A.card < ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 →
    N ^ 2 ≤ 4 * A.card ^ 3 →
    (rothNumberNat N)^2 < A.card*N →
    (N : ℝ) * Real.exp (-8*Real.sqrt (Real.log N)) < (A.card : ℝ) →
    let P (U : Finset ℕ) := (U ×ˢ Finset.Icc 1 N).filter (fun w => w.1+w.2 ∈ U ∧ w.1+2*w.2 ∈ U)
    ∀ S ⊆ A, S.Nonempty →
      (∀ T ⊆ A, T.Nonempty → (S.card+(P S).card)*T.card^3 ≤ (T.card+(P T).card)*S.card^3) →
      (∀ x ∈ S, S.card*((P S).filter (fun w => x=w.1 ∨ x=w.1+w.2 ∨ x=w.1+2*w.2)).card
        ≤ 3*(P S).card+2*S.card) →
      (P S).card ≤ 20*S.card →
      (∀ x ∈ S, ((P S).filter (fun w => x=w.1 ∨ x=w.1+w.2 ∨ x=w.1+2*w.2)).card ≤ 62) →
      ((S ×ˢ S).image (fun w => w.1+w.2)).card^2 ≤ N*S.card →
      ∃ U ⊆ S, U.Nonempty ∧ ThreeAPFree (U : Set ℕ) ∧ A.card^3 ≤ K*N*U.card^2

def H2 : Prop :=
  ∃ K : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Finset.Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N * (A ∩ Finset.Icc (t + 1) (t + M)).card ^ 3 < M * A.card ^ 3) →
    N < A.card ^ 3 →
    4 * N < ((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card →
    N * A.card < ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 →
    N ^ 2 ≤ 4 * A.card ^ 3 →
    (rothNumberNat N)^2 < A.card*N →
    (N : ℝ) * Real.exp (-8*Real.sqrt (Real.log N)) < (A.card : ℝ) →
    let P (U : Finset ℕ) := (U ×ˢ Finset.Icc 1 N).filter (fun w => w.1+w.2 ∈ U ∧ w.1+2*w.2 ∈ U)
    ∀ S ⊆ A, S.Nonempty →
      (∀ T ⊆ A, T.Nonempty → (S.card+(P S).card)*T.card^3 ≤ (T.card+(P T).card)*S.card^3) →
      (∀ x ∈ S, S.card*((P S).filter (fun w => x=w.1 ∨ x=w.1+w.2 ∨ x=w.1+2*w.2)).card
        ≤ 3*(P S).card+2*S.card) →
      (P S).card ≤ 20*S.card →
      (∀ x ∈ S, ((P S).filter (fun w => x=w.1 ∨ x=w.1+w.2 ∨ x=w.1+2*w.2)).card ≤ 62) →
      N*S.card < ((S ×ˢ S).image (fun w => w.1+w.2)).card^2 →
      A.card^3*(S.card+(P S).card) ≤ K*N*S.card^3

/-- On a fixed sum fibre, the first-coordinate projection is injective and its image
is a reflection of a subset of D. -/
theorem average_on_sumset (A D : Finset ℕ) (hD : ThreeAPFree (D : Set ℕ)) :
    A.card * D.card ≤ ((A ×ˢ D).image (fun p => p.1+p.2)).card * addRothNumber A := by
  let f := fun p : ℕ × ℕ => p.1+p.2
  let F := fun t => (A ×ˢ D).filter (fun p => f p = t)
  have upper (t : ℕ) : (F t).card ≤ addRothNumber A := by
    let B := (F t).image Prod.fst
    have memB {x : ℕ} (hx : x ∈ B) : x ∈ A ∧ ∃ d ∈ D, x+d=t := by
      obtain ⟨⟨a,d⟩,had,rfl⟩ := mem_image.mp hx
      obtain ⟨ham,hs⟩ := mem_filter.mp had
      obtain ⟨ha,hd⟩ := mem_product.mp ham
      exact ⟨ha,d,hd,hs⟩
    have hfree : ThreeAPFree (B : Set ℕ) := by
      intro x hx y hy z hz he
      obtain ⟨dx,hdx,ex⟩ := (memB hx).2
      obtain ⟨dy,hdy,ey⟩ := (memB hy).2
      obtain ⟨dz,hdz,ez⟩ := (memB hz).2
      have hd := hD hdx hdy hdz (by omega)
      omega
    have hinj : Set.InjOn Prod.fst (F t : Set (ℕ × ℕ)) := by
      rintro ⟨x,d⟩ hx ⟨y,e⟩ hy he
      have hx' : x+d=t := (mem_filter.mp hx).2
      have hy' : y+e=t := (mem_filter.mp hy).2
      change x=y at he
      exact Prod.ext he (by omega)
    calc (F t).card = B.card := (card_image_of_injOn hinj).symm
         _ ≤ addRothNumber A := hfree.le_addRothNumber (fun _ hx => (memB hx).1)
  calc A.card * D.card = (A ×ˢ D).card := by rw [card_product]
       _ = ∑ t ∈ (A ×ˢ D).image f, (F t).card := card_eq_sum_card_image f _
       _ ≤ ∑ _t ∈ (A ×ˢ D).image f, addRothNumber A := sum_le_sum fun t _ => upper t
       _ = _ := by simp [f]

/-- An extremal set in range N leaves at most 2N−1 possible translates meeting A. -/
theorem extract {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 N) :
    ∃ B ⊆ A, ThreeAPFree (B : Set ℕ) ∧
      A.card * rothNumberNat N ≤ (2*N-1) * B.card := by
  obtain ⟨D,hsub,hcard,hfree⟩ := rothNumberNat_spec N
  obtain ⟨B,hBA,hBC,hB⟩ := addRothNumber_spec A
  refine ⟨B,hBA,hB,?_⟩
  have sumset : (A ×ˢ D).image (fun p => p.1+p.2) ⊆ Icc 1 (2*N-1) := by
    intro s hs
    obtain ⟨⟨a,d⟩,had,rfl⟩ := mem_image.mp hs
    obtain ⟨ha,hd⟩ := mem_product.mp had
    obtain ⟨ha1,haN⟩ := mem_Icc.mp (hA ha)
    have hdN := mem_range.mp (hsub hd)
    apply mem_Icc.mpr
    dsimp
    omega
  have hsum := card_le_card sumset
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hsum
  rw [← hcard, hBC]
  exact (average_on_sumset A D hfree).trans (Nat.mul_le_mul_right _ hsum)

/-- The size estimate required by the one-colour chart. -/
theorem sized_subset {N : ℕ} {A : Finset ℕ} (hN : 0 < N) (hA : A ⊆ Icc 1 N)
    (hpos : A.Nonempty) (hs : A.card*N ≤ (rothNumberNat N)^2) :
    ∃ B ⊆ A, B.Nonempty ∧ ThreeAPFree (B : Set ℕ) ∧ A.card^3 ≤ 4*N*B.card^2 := by
  obtain ⟨B,hBA,hB,hsize⟩ := extract hA
  have ha := card_pos.mpr hpos
  have hr : 0 < rothNumberNat N := by
    by_contra! h
    have hz : rothNumberNat N = 0 := by omega
    rw [hz, zero_pow (by decide)] at hs
    exact (not_lt_of_ge hs) (Nat.mul_pos ha hN)
  have hb : 0 < B.card := by
    by_contra! h
    have hz : B.card = 0 := by omega
    rw [hz,mul_zero] at hsize
    exact (not_lt_of_ge hsize) (Nat.mul_pos ha hr)
  have hm : A.card * rothNumberNat N ≤ 2*N*B.card :=
    hsize.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have h3 : A.card^3 ≤ 4*N*B.card^2 := by
    apply Nat.le_of_mul_le_mul_left _ hN
    calc N*A.card^3 = A.card^2*(A.card*N) := by ring
         _ ≤ A.card^2*(rothNumberNat N)^2 := Nat.mul_le_mul_left _ hs
         _ = (A.card*rothNumberNat N)^2 := by ring
         _ ≤ (2*N*B.card)^2 := Nat.pow_le_pow_left hm 2
         _ = N*(4*N*B.card^2) := by ring
  exact ⟨B,hBA,card_pos.mp hb,hB,h3⟩
theorem sparse_of_behrend {N a : ℕ}
    (ha : (a : ℝ) ≤ (N : ℝ) * Real.exp (-8 * Real.sqrt (Real.log N))) :
    a*N ≤ (rothNumberNat N)^2 := by
  let x := Real.sqrt (Real.log N)
  have hb : (N : ℝ)*Real.exp (-4*x) ≤ rothNumberNat N := Behrend.roth_lower_bound
  have he : Real.exp (-8*x) = Real.exp (-4*x)^2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hreal : (a : ℝ) * N ≤ (rothNumberNat N : ℝ)^2 := by
    calc (a : ℝ)*N ≤ ((N : ℝ)*Real.exp (-8*x))*N := mul_le_mul_of_nonneg_right ha (by positivity)
         _ = ((N : ℝ)*Real.exp (-4*x))^2 := by rw [he]; ring
         _ ≤ (rothNumberNat N : ℝ)^2 := pow_le_pow_left₀ (by positivity) hb 2
  exact_mod_cast hreal



/-- An optimal uncoloured subset exists, and comparison with every nonempty subset uses only naturals. -/
theorem exists_min_subset (P : Finset ℕ → Finset (ℕ × ℕ)) {A : Finset ℕ} (hne : A.Nonempty) :
    ∃ S ⊆ A, S.Nonempty ∧ ∀ T ⊆ A, T.Nonempty →
      (S.card+(P S).card)*T.card^3 ≤ (T.card+(P T).card)*S.card^3 := by
  classical
  let choices := A.powerset.erase ∅
  have hin : A ∈ choices := mem_erase.mpr ⟨hne.ne_empty, mem_powerset.mpr Subset.rfl⟩
  let cost (T : Finset ℕ) : ℚ := ((T.card+(P T).card : ℕ) : ℚ)/((T.card:ℚ)^3)
  obtain ⟨S,hS,hmin⟩ := exists_min_image choices cost ⟨A,hin⟩
  obtain ⟨ns,sub⟩ := mem_erase.mp hS
  have hp : 0 < S.card := card_pos.mpr (nonempty_iff_ne_empty.mpr ns)
  refine ⟨S,mem_powerset.mp sub,nonempty_iff_ne_empty.mpr ns,?_⟩
  intro T hT ht
  have h0 := hmin T (mem_erase.mpr ⟨ht.ne_empty,mem_powerset.mpr hT⟩)
  have htpos : 0 < T.card := card_pos.mpr ht
  have hs' : (0:ℚ) < S.card := by exact_mod_cast hp
  have ht' : (0:ℚ) < T.card := by exact_mod_cast htpos
  have hcross := (div_le_div_iff₀ (pow_pos hs' 3) (pow_pos ht' 3)).mp h0
  exact_mod_cast hcross

private theorem delete_arith {s t e f d : ℕ} (hs : t+1=s) (he : f+d=e)
    (hmin : (s+e)*t^3 ≤ (t+f)*s^3) : s*d ≤ 3*e+2*s := by
  subst s e
  have more : (t+1)^3 ≤ t^3+3*(t+1)^2 := by nlinarith only [Nat.zero_le t]
  have mult := Nat.mul_le_mul_left (t+1+(f+d)) more
  have bound : (t+1)*d * ((t+1)^2) ≤ (3*(f+d)+2*(t+1))*((t+1)^2) := by
    nlinarith only [hmin,mult]
  exact Nat.le_of_mul_le_mul_right bound (by positivity)

/-- The deletion inequality is independent of how the hyperedges are represented. -/
theorem degree_of_min (P : Finset ℕ → Finset (ℕ × ℕ)) {A S : Finset ℕ} (hS : S ⊆ A)
    (hsize : 2 ≤ S.card) (opt : ∀ T ⊆ A, T.Nonempty →
      (S.card+(P S).card)*T.card^3 ≤ (T.card+(P T).card)*S.card^3)
    {x : ℕ} (hx : x ∈ S) (hit : ℕ × ℕ → Prop) [DecidablePred hit]
    (herase : P (S.erase x) = (P S).filter (fun w => ¬hit w)) :
    S.card*((P S).filter hit).card ≤ 3*(P S).card+2*S.card := by
  have hcount : (S.erase x).card+1=S.card := card_erase_add_one hx
  have hne : (S.erase x).Nonempty := card_pos.mp (by omega)
  have he : (P (S.erase x)).card + ((P S).filter hit).card = (P S).card := by
    rw [herase,add_comm]
    exact card_filter_add_card_filter_not hit
  exact delete_arith hcount he (opt (S.erase x) ((erase_subset _ _).trans hS) hne)


theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3.H1 := by
  classical
  rintro ⟨K₁,h₁⟩ ⟨K₂,h₂⟩
  let K := max 4 (max K₁ K₂)
  have hk4 : 4 ≤ K := le_max_left _ _
  have hk1 : K₁ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hk2 : K₂ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K,?_⟩
  intro N A hN hA hfree hflat hsize htA hsum hdens
  have hne : A.Nonempty := by
    by_contra! h
    simp [h] at hsize
  have independent (U : Finset ℕ) (hU : U ⊆ A) (hu : U.Nonempty) (h3 : ThreeAPFree (U : Set ℕ))
      (cost : A.card^3 ≤ K*N*U.card^2) := OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3.three_free_chart hU hu
        (fun a t ht h0 h1 h2 => by have he := h3 h0 h1 h2 (by omega); omega) cost
  by_cases hsparse : A.card*N ≤ (rothNumberNat N)^2
  · obtain ⟨U,hU,hu,h3,cost⟩ := sized_subset hN hA hne hsparse
    exact independent U hU hu h3 (cost.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk4)))
  have hgap := lt_of_not_ge hsparse
  have hreal : (N : ℝ) * Real.exp (-8*Real.sqrt (Real.log N)) < A.card :=
    lt_of_not_ge (fun h => hsparse (sparse_of_behrend h))
  let P (U : Finset ℕ) := (U ×ˢ Icc 1 N).filter (fun w => w.1+w.2 ∈ U ∧ w.1+2*w.2 ∈ U)
  obtain ⟨S,hS,ns,opt⟩ := exists_min_subset P hne
  have reg (x : ℕ) (hx : x ∈ S) :
      S.card*((P S).filter (fun w => x=w.1 ∨ x=w.1+w.2 ∨ x=w.1+2*w.2)).card ≤ 3*(P S).card+2*S.card := by
    by_cases two : 2 ≤ S.card
    · apply degree_of_min P hS two opt hx
      ext w
      simp only [P,mem_filter,mem_product,mem_erase]
      grind
    · have hle := Finset.card_le_card (Finset.filter_subset (fun w : ℕ × ℕ => x=w.1 ∨ x=w.1+w.2 ∨ x=w.1+2*w.2) (P S))
      have hone : S.card = 1 := by have := card_pos.mpr ns; omega
      rw [hone,one_mul]
      omega
  have mean : (P S).card ≤ 20*S.card := OMA.PrimeMinimizer142.few_progressions hS ns opt
  have degree62 (x : ℕ) (hx : x ∈ S) :
      ((P S).filter (fun w => x=w.1 ∨ x=w.1+w.2 ∨ x=w.1+2*w.2)).card ≤ 62 := by
    apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr ns)
    calc
      _ ≤ 3*(P S).card+2*S.card := reg x hx
      _ ≤ 3*(20*S.card)+2*S.card := Nat.add_le_add_right (Nat.mul_le_mul_left 3 mean) _
      _ = S.card*62 := by ring
  by_cases dbl : ((S ×ˢ S).image (fun w => w.1+w.2)).card^2 ≤ N*S.card
  · obtain ⟨U,hU,hu,h3,cost⟩ := h₁ N A hN hA hfree hflat hsize htA hsum hdens hgap hreal S hS ns opt reg mean degree62 dbl
    exact independent U (hU.trans hS) hu h3 (cost.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk1)))
  · have cost := h₂ N A hN hA hfree hflat hsize htA hsum hdens hgap hreal S hS ns opt reg mean degree62 (lt_of_not_ge dbl)
    refine ⟨S,hS,ns,1,(fun _ => 0),P S,?_,?_⟩
    · intro a t ht ha hm hl _ _
      exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,mem_Icc.mpr ⟨ht,by have := (mem_Icc.mp (hA (hS hm))).2; omega⟩⟩,hm,hl⟩
    · simpa using cost.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk2))


end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R3
