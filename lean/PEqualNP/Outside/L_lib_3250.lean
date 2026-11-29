import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3250_aux
open Finset
open scoped Classical
variable {D Z : Type} [Fintype Z]
noncomputable def mixed (P : Z → D → Prop) (A B : Finset D) : ℚ :=
  (univ.filter fun z => (∀ i∈A,¬P z i) ∧ ∀ j∈B,P z j).card
theorem splitMixed (P : Z → D → Prop) (A B : Finset D) (k : D) :
    mixed P A B=mixed P (insert k A) B+mixed P A (insert k B) := by
  classical
  let S := univ.filter fun z => (∀ i∈A,¬P z i) ∧ ∀ j∈B,P z j
  have yes : S.filter (fun z => P z k)=univ.filter (fun z => (∀ i∈A,¬P z i) ∧ ∀ j∈insert k B,P z j) := by
    ext z;simp [S];tauto
  have no : S.filter (fun z => ¬P z k)=univ.filter (fun z => (∀ i∈insert k A,¬P z i) ∧ ∀ j∈B,P z j) := by
    ext z;simp [S];tauto
  have eq := Finset.card_filter_add_card_filter_not (s := S) (p := fun z => P z k)
  rw [yes,no,add_comm] at eq
  unfold mixed
  dsimp only [S] at eq
  exact_mod_cast eq.symm
theorem avoidFromMoments {t : ℕ} (b : ℚ) (P : Z → D → Prop) (I : Finset D) (it : I.card ≤ t)
    (mom : ∀ J ⊆ I,mixed P ∅ J=(Fintype.card Z:ℚ)*b^J.card) :
    mixed P I ∅=(Fintype.card Z:ℚ)*(1-b)^I.card := by
  classical
  have full (A : Finset D) : ∀ B : Finset D,A∪B⊆I → Disjoint A B →
      mixed P A B=(Fintype.card Z:ℚ)*(1-b)^A.card*b^B.card := by
    induction A using Finset.induction_on with
    | empty =>
      intro B sub _
      simpa using mom B (by simpa using sub)
    | @insert k A hk ih =>
      intro B sub dis
      have nb : k∉B := fun kb => (Finset.disjoint_left.mp dis (mem_insert_self k A)) kb
      have d : Disjoint A B := dis.mono_left (subset_insert k A)
      have base := ih B ((Finset.union_subset_union (subset_insert k A) (Finset.Subset.refl B)).trans sub) d
      have signed := ih (insert k B) (by simpa [union_insert,insert_union] using sub) (disjoint_insert_right.mpr ⟨hk,d⟩)
      have sum := splitMixed P A B k
      rw [base,signed,card_insert_of_notMem nb,pow_succ] at sum
      rw [card_insert_of_notMem hk,pow_succ]
      linarith
  simpa using full I ∅ (by simp) (by simp)
end PEqualNP.Outside.L_lib_3250_aux

namespace PEqualNP.Outside.L_lib_3250_aux
open Finset
open scoped Classical
abbrev Alphabet (m : ℕ) := Fin m → Bool
abbrev Input (d m : ℕ) := Fin d → Alphabet m
variable {d m s K t : ℕ}
abbrev Sender (d m s K : ℕ) := Fin K → Input d m → Fin (2^(d*s))
noncomputable def cell (send : Sender d m s K) (z : Fin K) (q : Fin (2^(d*s))) : Finset (Input d m) :=
  univ.filter (fun v => send z v=q)
noncomputable def side (send : Sender d m s K) (z : Fin K) (q : Fin (2^(d*s))) (i : Fin d) :=
  (cell send z q).image (fun v => v i)
noncomputable def proj (send : Sender d m s K) (z : Fin K) (x : Input d m) := side send z (send z x)
theorem self_mem (send : Sender d m s K) (z : Fin K) (x : Input d m) (i : Fin d) : x i∈proj send z x i :=
  mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
def Feasible (send : Sender d m s K) (t : ℕ) (p : ℚ) :=
  ∃ read : Fin K → Fin (2^(d*s)) → Input d m → Fin d → Bool,
    (∀ z x y i,x i=y i → read z (send z x) y i=true) ∧
    ∀ x y (T : Finset (Fin d)), T.card=t → p*K ≤
      ((univ.filter (fun z => ∀ i∈T,read z (send z x) y i=decide (x i=y i))).card : ℚ)
def hits (send : Sender d m s K) (x y : Input d m) (z : Fin K) (i : Fin d) := y i∈proj send z x i
noncomputable def avoids (send : Sender d m s K) (x y : Input d m) (T : Finset (Fin d)) := mixed (hits send x y) T ∅
noncomputable def allHits (send : Sender d m s K) (x y : Input d m) (T : Finset (Fin d)) := mixed (hits send x y) ∅ T
theorem force {send : Sender d m s K} (read : Fin K → Fin (2^(d*s)) → Input d m → Fin d → Bool)
    (one : ∀ z x y i,x i=y i → read z (send z x) y i=true) (x y : Input d m) (z : Fin K) (i : Fin d)
    (hit : hits send x y z i) : read z (send z x) y i=true := by
  obtain ⟨v,hv,eq⟩ := mem_image.mp hit
  have q : send z v=send z x := (mem_filter.mp hv).2
  exact q ▸ one z v y i eq
theorem qcard_mono {U : Type} [Fintype U] {P Q : U → Prop} {p : DecidablePred P} {q : DecidablePred Q}
    (h : ∀ z,P z → Q z) :
    ((@Finset.filter U P p univ).card:ℚ) ≤ ((@Finset.filter U Q q univ).card:ℚ) := by
  apply Nat.cast_le.mpr;apply card_le_card
  intro z hz;exact mem_filter.mpr ⟨mem_univ _,h z (mem_filter.mp hz).2⟩
theorem feasible_bound {send : Sender d m s K} {p : ℚ} (f : Feasible send t p)
    (x y : Input d m) (T : Finset (Fin d)) (ct : T.card=t) (diff : ∀ i∈T,y i≠x i) : p*K ≤ avoids send x y T := by
  obtain ⟨read,one,all⟩ := f
  apply (all x y T ct).trans
  apply qcard_mono
  intro z good
  refine ⟨?_,by simp⟩
  intro i hi hit
  have g := good i hi
  have yes := force read one x y z i hit
  rw [yes,decide_eq_false (diff i hi).symm] at g
  contradiction
theorem balanced_feasible (send : Sender d m s K) (beta : ℚ) (bl : 0 ≤ beta) (br : beta ≤ 1)
    (bal : ∀ (x y : Input d m) (I : Finset (Fin d)),I.card ≤ t → (∀ i∈I,y i≠x i) →
      allHits send x y I=K*beta^I.card) : Feasible send t ((1-beta)^t) := by
  classical
  let read (z : Fin K) (q : Fin (2^(d*s))) (y : Input d m) (i : Fin d) := decide (y i∈side send z q i)
  refine ⟨read,?_,?_⟩
  · intro z x y i eq
    exact decide_eq_true (eq ▸ self_mem send z x i)
  · intro x y T ct
    let I := T.filter (fun i => y i≠x i)
    have sub : I⊆T := filter_subset .. 
    have le : I.card ≤ t := ct ▸ card_le_card sub
    have avoid := avoidFromMoments beta (hits send x y) I le (by
      intro J hJ
      simpa only [allHits,Fintype.card_fin] using bal x y J ((card_le_card hJ).trans le) (fun i hi => (mem_filter.mp (hJ hi)).2))
    simp only [Fintype.card_fin] at avoid
    have card : avoids send x y I ≤ ((univ.filter fun z => ∀ i∈T,read z (send z x) y i=decide (x i=y i)).card:ℚ) := by
      apply qcard_mono
      intro z hz
      intro i hi
      by_cases same : y i=x i
      · have yes : x i∈side send z (send z x) i := self_mem send z x i
        simp [read,same,yes]
      · have no := hz.1 i (mem_filter.mpr ⟨hi,same⟩)
        change ¬y i∈side send z (send z x) i at no
        simp [read,no,Ne.symm same]
    have bound : (1-beta)^t ≤ (1-beta)^I.card := pow_le_pow_of_le_one (by linarith) (by linarith) le
    calc
      _ ≤ (1-beta)^I.card*(K:ℚ) := mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg K)
      _ = (K:ℚ)*(1-beta)^I.card := mul_comm _ _
      _ = avoids send x y I := avoid.symm
      _ ≤ _ := card
end PEqualNP.Outside.L_lib_3250_aux

namespace PEqualNP.Outside.L_lib_3250_aux
open Finset
open scoped Classical
variable {D : Type} [DecidableEq D] (a : D → ℝ)
def es (S : Finset D) (k : ℕ) := ∑ T ∈ S.powersetCard k,∏ i∈T,a i
theorem es_zero (S : Finset D) : es a S 0=1 := by simp [es]
theorem es_empty (k : ℕ) : es a ∅ (k+1)=0 := by rw [es,powersetCard_eq_empty.mpr (by simp),sum_empty]
theorem es_pos {S : Finset D} (ha : ∀ i∈S,0 ≤ a i) (k : ℕ) : 0 ≤ es a S k := by
  apply sum_nonneg;intro T ht
  exact prod_nonneg (fun i hi => ha _ ((mem_powersetCard.mp ht).1 hi))
theorem es_ins {S : Finset D} {i : D} (hi : i∉S) (k : ℕ) :
    es a (insert i S) (k+1)=es a S (k+1)+a i*es a S k := by
  unfold es
  rw [powersetCard_succ_insert hi,sum_union]
  · rw [sum_image]
    · rw [mul_sum];congr 1;apply sum_congr rfl
      intro T ht;exact prod_insert (fun h => hi ((mem_powersetCard.mp ht).1 h))
    · intro T hT U hU eq
      exact insert_injOn_notMem i (fun h => hi ((mem_powersetCard.mp hT).1 h)) (fun h => hi ((mem_powersetCard.mp hU).1 h)) eq
  · apply disjoint_left.mpr
    intro T ht he
    obtain ⟨U,_,rfl⟩ := mem_image.mp he
    exact hi ((mem_powersetCard.mp ht).1 (mem_insert_self _ _))
theorem erase_sums (S : Finset D) (k : ℕ) :
    (∑ i∈S,es a (S.erase i) k)=((S.card:ℝ)-k)*es a S k ∧
    (∑ i∈S,a i*es a (S.erase i) k)=(k+1:ℝ)*es a S (k+1) := by
  induction S using Finset.induction_on generalizing k with
  | empty => cases k <;> simp [es_empty,es_zero]
  | @insert x S hx ih =>
    have er {i : D} (hi : i∈S) : (insert x S).erase i=insert x (S.erase i) :=
      erase_insert_of_ne (fun e => hx (e.symm ▸ hi))
    have absent (i : D) : x∉S.erase i := fun e => hx (mem_of_mem_erase e)
    rw [sum_insert hx,sum_insert hx,erase_insert hx,card_insert_of_notMem hx]
    cases k with
    | zero =>
      simp only [es_zero,mul_one,sum_const,card_univ,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,Nat.cast_zero,sub_zero,zero_add,es_ins a hx 0]
      have low := (ih 0).2
      simp only [es_zero,mul_one,Nat.cast_zero,zero_add,one_mul] at low
      constructor <;> linarith
    | succ k =>
      have erase (i : D) (hi : i∈S) : es a ((insert x S).erase i) (k+1)=es a (S.erase i) (k+1)+a x*es a (S.erase i) k := by
        rw [er hi,es_ins a (absent i)]
      have unweighted : (∑ i∈S,es a ((insert x S).erase i) (k+1))=(∑ i∈S,es a (S.erase i) (k+1))+a x*∑ i∈S,es a (S.erase i) k := by
        rw [Finset.mul_sum,←sum_add_distrib]
        exact sum_congr rfl erase
      have weighted : (∑ i∈S,a i*es a ((insert x S).erase i) (k+1))=(∑ i∈S,a i*es a (S.erase i) (k+1))+a x*∑ i∈S,a i*es a (S.erase i) k := by
        rw [Finset.mul_sum,←sum_add_distrib]
        apply sum_congr rfl;intro i hi;rw [erase i hi];ring
      rw [unweighted,weighted,(ih k).1,(ih (k+1)).1,(ih k).2,(ih (k+1)).2,es_ins a hx,es_ins a hx]
      push_cast
      constructor <;> ring
theorem anti {S : Finset D} (ha : ∀ i∈S,0 ≤ a i) (k : ℕ) : AntivaryOn a (fun i => es a (S.erase i) k) S := by
  intro i hi j hj lt
  by_contra! bad
  have ij : i≠j := fun e => lt.ne (e ▸ rfl)
  let T := (S.erase i).erase j
  have eqI : S.erase i=insert j T := (insert_erase (mem_erase.mpr ⟨ij.symm,hj⟩)).symm
  have eqJ : S.erase j=insert i T := by
    have comm : T=(S.erase j).erase i := by ext k;simp [T,and_left_comm]
    rw [comm];exact (insert_erase (mem_erase.mpr ⟨ij,hi⟩)).symm
  cases k with
  | zero => simp [es_zero] at lt bad
  | succ k =>
    have nz := es_pos a (S := T) (fun i h => ha i (mem_of_mem_erase (mem_of_mem_erase h))) k
    have nj : j∉T := notMem_erase _ _
    have ni : i∉T := fun h => notMem_erase _ _ (mem_of_mem_erase h)
    change es a (S.erase i) (k+1) < es a (S.erase j) (k+1) at lt
    rw [eqI,eqJ,es_ins a nj,es_ins a ni] at lt
    nlinarith
end PEqualNP.Outside.L_lib_3250_aux

namespace PEqualNP.Outside.L_lib_3250_aux
open Finset
open scoped Classical
theorem maclaurin {D : Type} [DecidableEq D] (a : D → ℝ) (S : Finset D) (pos : 0 < S.card)
    (ha : ∀ i∈S,0 ≤ a i) (k : ℕ) (hk : k ≤ S.card) :
    es a S k ≤ (S.card.choose k:ℝ)*((∑ i∈S,a i)/(S.card:ℝ))^k := by
  let μ := (∑ i∈S,a i)/(S.card:ℝ)
  have spos : (0:ℝ) < S.card := by exact_mod_cast pos
  have μpos : 0 ≤ μ := div_nonneg (sum_nonneg ha) spos.le
  have total : ∑ i∈S,a i=(S.card:ℝ)*μ := by dsimp [μ];field_simp
  change es a S k ≤ _ * μ^k
  induction k with
  | zero => simp [es_zero]
  | succ k ih =>
    have le : k ≤ S.card := by omega
    have nonneg : (0:ℝ) ≤ (S.card:ℝ)-k := sub_nonneg.mpr (by exact_mod_cast le)
    have nn : (0:ℝ) < k+1 := by positivity
    have corr := (anti a ha k).card_mul_sum_le_sum_mul_sum
    rw [(erase_sums a S k).2,(erase_sums a S k).1,total] at corr
    have corr' : (k+1:ℝ)*es a S (k+1) ≤ μ*((S.card:ℝ)-k)*es a S k := by
      apply (le_of_mul_le_mul_left (a := (S.card:ℝ)) _ spos)
      linarith
    have recurBound := (mul_le_mul_of_nonneg_left (ih le) (mul_nonneg μpos nonneg))
    have comb : (S.card.choose (k+1):ℝ)*(k+1)=(S.card.choose k:ℝ)*((S.card:ℝ)-k) := by
      have eq := congrArg (fun v : ℕ => (v:ℝ)) (Nat.choose_succ_right_eq S.card k)
      push_cast [Nat.cast_sub le] at eq
      exact eq
    apply (le_of_mul_le_mul_left (a := (k+1:ℝ)) _ nn)
    calc
      _ ≤ _ := corr'.trans recurBound
      _ = ((S.card.choose k:ℝ)*((S.card:ℝ)-k))*(μ^k*μ) := by ring
      _ = _ := by rw [←comb,pow_succ];ring
end PEqualNP.Outside.L_lib_3250_aux

namespace PEqualNP.Outside.L_lib_3250_aux
namespace Tangent
def slope (d t : ℕ) (x : ℝ) := (1-x)^(t-1)*((d:ℝ)-(d+t)*x)
def gap (d t : ℕ) (u x : ℝ) := x^d*((d:ℝ)*(1-x)^t-slope d t u)
theorem slope_pos {d t : ℕ} (td : t < d) {u : ℝ} (hu : u ≤ 1/2) : 0 < slope d t u := by
  have lt : (t:ℝ) < d := by exact_mod_cast td
  have nn : (0:ℝ) ≤ d+t := by positivity
  unfold slope
  exact mul_pos (pow_pos (by linarith) _) (by nlinarith [mul_le_mul_of_nonneg_left hu nn])
theorem gap_pos {d t : ℕ} (tp : 0 < t) {u : ℝ} (up : 0 < u) (ul : u < 1) : 0 < gap d t u u := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero tp.ne'
  have eq : (d:ℝ)*(1-u)^(l+1)-slope d (l+1) u=((l:ℝ)+1)*u*(1-u)^l := by
    simp [slope,pow_succ];ring
  unfold gap
  rw [eq];positivity
set_option maxHeartbeats 1600000 in
theorem derivative {d t : ℕ} (dp : 0 < d) (tp : 0 < t) (u x : ℝ) :
    deriv (gap d t u) x=(d:ℝ)*x^(d-1)*(slope d t x-slope d t u) := by
  have q : HasDerivAt (fun v : ℝ => 1-v) (-1) x := by
    exact (hasDerivAt_id x).const_sub 1
  have pq := (hasDerivAt_pow t (1-x)).comp x q
  have form : HasDerivAt (gap d t u)
      (((d:ℝ)*x^(d-1))*((d:ℝ)*(1-x)^t-slope d t u) + x^d*((d:ℝ)*((t:ℝ)*(1-x)^(t-1)*(-1)))) x :=
    (hasDerivAt_pow d x).mul ((pq.const_mul (d:ℝ)).sub_const (slope d t u))
  rw [form.deriv]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero dp.ne'
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero tp.ne'
  simp only [slope,Nat.succ_sub_one,Nat.cast_succ]
  rw [pow_succ x k,pow_succ (1-x) l]
  ring
theorem peak {d t : ℕ} (tp : 0 < t) (td : t < d) {u x : ℝ} (up : 0 < u) (uh : u ≤ 1/2)
    (xl : 0 ≤ x) (xr : x ≤ 1) (ne : x≠u) : gap d t u x < gap d t u u := by
  have dp := tp.trans td
  have su := slope_pos td uh
  have dpos : (0:ℝ) < (d:ℝ)+t := by positivity
  have ulin : 0 < (d:ℝ)-(d+t)*u := by
    have lt : (t:ℝ) < d := by exact_mod_cast td
    nlinarith [mul_le_mul_of_nonneg_left uh dpos.le]
  have cont : Continuous (gap d t u) := by unfold gap;fun_prop
  rcases lt_or_gt_of_ne ne with lt|lt
  · apply strictMonoOn_of_deriv_pos (convex_Icc (0:ℝ) u) cont.continuousOn _ ⟨xl,lt.le⟩ ⟨up.le,le_rfl⟩ lt
    intro c hc
    rw [interior_Icc] at hc
    rw [derivative dp tp]
    refine mul_pos (mul_pos (by exact_mod_cast dp) (pow_pos hc.1 _)) (sub_pos.mpr ?_)
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
      (pow_le_pow_left₀ (by linarith) (by linarith [hc.2]) _) (by nlinarith [mul_lt_mul_of_pos_left hc.2 dpos])
      ulin.le (pow_pos (by linarith [hc.2]) _)
  · apply strictAntiOn_of_deriv_neg (convex_Icc u (1:ℝ)) cont.continuousOn _ ⟨le_rfl,by linarith⟩ ⟨lt.le,xr⟩ lt
    intro c hc
    rw [interior_Icc] at hc
    rw [derivative dp tp]
    refine mul_neg_of_pos_of_neg (mul_pos (by exact_mod_cast dp) (pow_pos (up.trans hc.1) _)) (sub_neg.mpr ?_)
    by_cases lin : ((d:ℝ)-(d+t)*c) ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (by linarith [hc.2]) _) lin).trans_lt su
    · exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
        (pow_le_pow_left₀ (by linarith [hc.2]) (by linarith [hc.1]) _) (by nlinarith [mul_lt_mul_of_pos_left hc.1 dpos])
        (le_of_not_ge lin) (pow_pos (by linarith) _)
theorem linear_bound {d t : ℕ} (tp : 0 < t) (td : t < d) {u x v : ℝ}
    (up : 0 < u) (uh : u ≤ 1/2) (xl : 0 ≤ x) (xr : x ≤ 1) (vp : 0 ≤ v) (vx : v ≤ x^d) :
    v*((d:ℝ)*(1-x)^t-slope d t u) ≤ gap d t u u ∧
    (v*((d:ℝ)*(1-x)^t-slope d t u)=gap d t u u → x=u ∧ v=u^d) := by
  let c := (d:ℝ)*(1-x)^t-slope d t u
  have gp := gap_pos (d := d) tp up (show u < 1 by linarith)
  by_cases cp : 0 < c
  · have small : v*c ≤ gap d t u x := mul_le_mul_of_nonneg_right vx cp.le
    by_cases eq : x=u
    · subst x
      exact ⟨small,fun e => ⟨rfl,mul_right_cancel₀ cp.ne' e⟩⟩
    · have lt := small.trans_lt (peak tp td up uh xl xr eq)
      exact ⟨lt.le,fun eq => (lt.ne eq).elim⟩
  · have lt := (mul_nonpos_of_nonneg_of_nonpos vp (le_of_not_gt cp)).trans_lt gp
    exact ⟨lt.le,fun eq => (lt.ne eq).elim⟩
end Tangent
end PEqualNP.Outside.L_lib_3250_aux

namespace PEqualNP.Outside.L_lib_3250_aux
open Finset
noncomputable def avg {d : ℕ} (a : Fin d → ℝ) := (∑ i,a i)/(d:ℝ)
theorem amgm {d : ℕ} (dp : 0 < d) (a : Fin d → ℝ) (ha : ∀ i,0 ≤ a i) :
    (∏ i,a i) ≤ (avg a)^d ∧ ((∏ i,a i)=(avg a)^d → ∀ i,a i=avg a) := by
  classical
  have pos : (0:ℝ) < d := by exact_mod_cast dp
  let w (i : Fin d) := (d:ℝ)⁻¹
  have wp : ∀ i∈(univ:Finset (Fin d)),0 < w i := fun _ _ => inv_pos.mpr pos
  have ws : ∑ i,w i=1 := by simp [w,pos.ne']
  have mean : (∑ i,w i*a i)=avg a := by rw [avg,←Finset.mul_sum];simp [div_eq_inv_mul,w]
  let g := ∏ i,(a i)^(w i)
  have gp : 0 ≤ g := prod_nonneg fun i _ => Real.rpow_nonneg (ha i) _
  have pow_eq : g^d=∏ i,a i := by
    unfold g
    rw [←Finset.prod_pow]
    apply prod_congr rfl
    intro i _
    rw [←Real.rpow_natCast,←Real.rpow_mul (ha i)]
    simp [w,pos.ne']
  have bound := Real.geom_mean_le_arith_mean_weighted univ w a (fun i hi => (wp i hi).le) ws (fun i _ => ha i)
  change g ≤ _ at bound
  rw [mean] at bound
  refine ⟨pow_eq ▸ pow_le_pow_left₀ gp bound d,?_⟩
  intro eq i
  have equality : g=avg a := by
    by_contra ne
    have small := pow_lt_pow_left₀ (lt_of_le_of_ne bound ne) gp dp.ne'
    rw [pow_eq,eq] at small
    exact small.false
  have h := (Real.geom_mean_eq_arith_mean_weighted_iff_of_pos' univ w a wp ws (fun i _ => ha i)).mp (equality.trans mean.symm)
  exact (h i (mem_univ _)).trans mean
end PEqualNP.Outside.L_lib_3250_aux

namespace PEqualNP.Outside.L_lib_3250_aux
open Finset
open scoped Classical
noncomputable def reward {d : ℕ} (t : ℕ) (a : Fin d → ℝ) (v : ℝ) :=
  v*(es (fun i => 1-a i) univ t / (d.choose t:ℝ))
theorem reward_bound {d t : ℕ} (tp : 0 < t) (td : t < d) (a : Fin d → ℝ)
    (ap : ∀ i,0 ≤ a i) (al : ∀ i,a i ≤ 1) {v u : ℝ} (vp : 0 ≤ v) (vx : v ≤ ∏ i,a i)
    (up : 0 < u) (uh : u ≤ 1/2) :
    (d:ℝ)*reward t a v ≤ v*Tangent.slope d t u + Tangent.gap d t u u ∧
    ((d:ℝ)*reward t a v = v*Tangent.slope d t u + Tangent.gap d t u u →
       (∀ i,a i=u) ∧ v=u^d) := by
  let x := avg a
  have dp := tp.trans td
  have dpos : (0:ℝ) < d := by exact_mod_cast dp
  have xp : 0 ≤ x := div_nonneg (sum_nonneg (fun i _ => ap i)) dpos.le
  have x1 : x ≤ 1 := by
    apply (div_le_iff₀ dpos).mpr
    have h := sum_le_sum (s := (univ:Finset (Fin d))) (fun i _ => al i)
    simpa using h
  have mean : (∑ i : Fin d,(1-a i))/(d:ℝ)=1-x := by
    dsimp [x,avg];rw [sum_sub_distrib];simp [sub_div,dpos.ne']
  have ag := amgm dp a ap
  have mac := maclaurin (fun i => 1-a i) univ (by simpa) (fun i _ => sub_nonneg.mpr (al i)) t (by simpa using td.le)
  simp only [card_univ,Fintype.card_fin,mean] at mac
  have cpos : (0:ℝ) < d.choose t := by exact_mod_cast Nat.choose_pos td.le
  have rew : reward t a v ≤ v*(1-x)^t :=
    mul_le_mul_of_nonneg_left ((div_le_iff₀ cpos).mpr (by simpa [mul_comm] using mac)) vp
  have tangent := Tangent.linear_bound tp td up uh xp x1 vp (vx.trans ag.1)
  have line : (d:ℝ)*(v*(1-x)^t) ≤ v*Tangent.slope d t u + Tangent.gap d t u u := by linarith [tangent.1]
  refine ⟨(mul_le_mul_of_nonneg_left rew dpos.le).trans line,?_⟩
  intro eq
  have sat : v*((d:ℝ)*(1-x)^t-Tangent.slope d t u)=Tangent.gap d t u u := by
    linarith [mul_le_mul_of_nonneg_left rew dpos.le,tangent.1]
  obtain ⟨xu,vu⟩ := tangent.2 sat
  have agEq : (∏ i,a i)=(avg a)^d := le_antisymm ag.1 (by change x^d ≤ _;rw [xu,←vu];exact vx)
  exact ⟨fun i => (ag.2 agEq i).trans xu,vu⟩
end PEqualNP.Outside.L_lib_3250_aux

namespace PEqualNP.Outside.L_lib_3250_aux
open Finset
open scoped Classical
variable {d m s K : ℕ}
noncomputable def slice (T : Finset (Fin d)) (A : Fin d → Finset (Alphabet m)) : Finset (Input d m) :=
  Fintype.piFinset fun i => if i∈T then (A i)ᶜ else univ
theorem mem_slice (y : Input d m) (T : Finset (Fin d)) (A : Fin d → Finset (Alphabet m)) :
    y∈slice T A ↔ ∀ i∈T,y i∉A i := by
  rw [slice,Fintype.mem_piFinset]
  constructor
  · intro h i hi;simpa [hi] using h i
  · intro h i;by_cases hi : i∈T <;> simp [hi,h]
theorem card_slice (T : Finset (Fin d)) (A : Fin d → Finset (Alphabet m)) :
    (slice T A).card = (∏ i∈T,(2^m-(A i).card))*((2^m)^(d-T.card)) := by
  rw [slice,Fintype.card_piFinset]
  simp only [apply_ite Finset.card,card_compl,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  rw [Finset.prod_ite]
  simp [filter_not,Finset.card_sdiff_of_subset (Finset.subset_univ T),Alphabet]
noncomputable def trials (x : Input d m) (T : Finset (Fin d)) := slice T (fun i => {x i})
theorem trials_mem (x y : Input d m) (T : Finset (Fin d)) :
    y∈trials x T ↔ ∀ i∈T,y i≠x i := by simp [trials,mem_slice]
theorem trials_card (x : Input d m) (T : Finset (Fin d)) :
    (trials x T).card=(2^m-1)^T.card*(2^m)^(d-T.card) := by simp [trials,card_slice]
theorem slice_sub (send : Sender d m s K) (x : Input d m) (T : Finset (Fin d)) (z : Fin K) :
    slice T (proj send z x)⊆trials x T := by
  intro y hy
  apply (trials_mem ..).mpr
  intro i hi eq
  exact (mem_slice ..).mp hy i hi (eq.symm ▸ self_mem send z x i)
theorem avoids_sum (send : Sender d m s K) (x y : Input d m) (T : Finset (Fin d)) :
    avoids send x y T=∑ z : Fin K,if y∈slice T (proj send z x) then (1:ℚ) else 0 := by
  classical
  have eq : (univ.filter (fun z : Fin K => (∀ i∈T,¬hits send x y z i) ∧ ∀ j∈(∅:Finset (Fin d)),hits send x y z j))=
      univ.filter (fun z : Fin K => y∈slice T (proj send z x)) := by ext z;simp [hits,mem_slice]
  unfold avoids mixed
  classical
  calc
    _ = ((univ.filter (fun z : Fin K => y∈slice T (proj send z x))).card:ℚ) := by
      apply congrArg (fun S : Finset (Fin K) => (S.card:ℚ))
      ext z
      simp only [mem_filter,mem_univ,true_and,mem_slice,hits,notMem_empty]
      tauto
    _ = _ := by simp
theorem sum_avoids (send : Sender d m s K) (x : Input d m) (T : Finset (Fin d)) :
    (∑ y∈trials x T,avoids send x y T)=∑ z : Fin K,((slice T (proj send z x)).card:ℚ) := by
  classical
  simp_rw [avoids_sum]
  rw [sum_comm];apply sum_congr rfl
  intro z _
  rw [←sum_filter];simp [filter_mem_eq_inter,inter_eq_right.mpr (slice_sub send x T z)]
end PEqualNP.Outside.L_lib_3250_aux

namespace PEqualNP.Outside.L_lib_3250_aux
open Finset
open scoped Classical
variable {d m s K t : ℕ} (send : Sender d m s K)
theorem insert_trial (x y : Input d m) (I : Finset (Fin d)) (i : Fin d) (hi : i∉I) (v : Alphabet m) (z : Fin K) :
    Function.update y i v∈slice (insert i I) (proj send z x) ↔ v∉proj send z x i ∧ y∈slice I (proj send z x) := by
  simp only [mem_slice,forall_mem_insert]
  rw [Function.update_self]
  apply and_congr_right
  intro _
  have keep (j : Fin d) (hj : j∈I) : Function.update y i v j=y j := Function.update_of_ne (show j≠i from fun e => hi (e ▸ hj)) _ _
  exact ⟨fun h j hj => keep j hj ▸ h j hj,fun h j hj => (keep j hj).symm ▸ h j hj⟩
theorem possible (x : Input d m) (z : Fin K) (i : Fin d) :
    (univ.erase (x i)).filter (fun v => v∉proj send z x i)=(proj send z x i)ᶜ := by
  ext v
  simp only [mem_filter,mem_erase,mem_univ,and_true,mem_compl]
  exact ⟨And.right,fun h => ⟨fun e => h (e ▸ self_mem send z x i),h⟩⟩
theorem add_axis (x y : Input d m) (I : Finset (Fin d)) (i : Fin d) (hi : i∉I) {L : ℕ}
    (width : ∀ z,(proj send z x i).card=L) :
    (∑ v∈univ.erase (x i),avoids send x (Function.update y i v) (insert i I))=(2^m-L:ℕ)*avoids send x y I := by
  classical
  simp_rw [avoids_sum]
  rw [sum_comm,Finset.mul_sum]
  apply sum_congr rfl;intro z _
  simp_rw [insert_trial send x y I i hi]
  by_cases good : y∈slice I (proj send z x)
  · simp only [good,and_true,ite_true,mul_one]
    rw [←sum_filter,possible]
    simp [Finset.card_compl,Alphabet,width]
  · simp [good]
theorem avoid_down (x y : Input d m) (I : Finset (Fin d)) (ct : I.card ≤ t) (td : t ≤ d)
    (diff : ∀ i∈I,y i≠x i) {L : ℕ} {p : ℚ}
    (width : ∀ z i,(proj send z x i).card=L) (pPos : 0 < p)
    (pr : ((2^m-1:ℕ):ℚ)*p=(2^m-L:ℕ))
    (exactT : ∀ (y' : Input d m) (T : Finset (Fin d)),T.card=t → (∀ i∈T,y' i≠x i) → avoids send x y' T=K*p^t)
    (pos : 1 < 2^m) : avoids send x y I = K*p^I.card := by
  classical
  have desc (a : ℕ) : ∀ I : Finset (Fin d),I.card ≤ t → t-I.card=a →
      ∀ y : Input d m,(∀ i∈I,y i≠x i) → avoids send x y I=K*p^I.card := by
    induction a with
    | zero =>
      intro I le eq y diff
      have sz : I.card=t := by omega
      rw [sz];exact exactT y I sz diff
    | succ a ih =>
      intro I le eq y diff
      have lt : I.card < t := by omega
      have nei : I≠univ := by intro e;have h := congrArg Finset.card e;simp at h;omega
      obtain ⟨i,hi⟩ : ∃ i : Fin d,i∉I := by
        by_contra! all
        exact nei (Finset.eq_univ_iff_forall.mpr all)
      have sum := add_axis send x y I i hi (L := L) (fun z => width z i)
      have each (v : Alphabet m) (hv : v∈univ.erase (x i)) : avoids send x (Function.update y i v) (insert i I)=K*p^(I.card+1) := by
        rw [←card_insert_of_notMem hi]
        apply ih
        · rw [card_insert_of_notMem hi];omega
        · rw [card_insert_of_notMem hi];omega
        · intro j hj
          rcases mem_insert.mp hj with rfl|hj
          · simpa using (mem_erase.mp hv).1
          · rw [Function.update_of_ne (show j≠i from fun e => hi (e ▸ hj))];exact diff _ hj
      rw [sum_congr rfl each,sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ] at sum
      have size : Fintype.card (Alphabet m)=2^m := by simp [Alphabet]
      rw [size,pow_succ,←pr] at sum
      have npos : (0:ℚ) < (2^m-1:ℕ) := by exact_mod_cast (show 0 < 2^m-1 by omega)
      apply mul_left_cancel₀ (mul_pos npos pPos).ne'
      linarith
  exact desc _ I ct rfl y diff
end PEqualNP.Outside.L_lib_3250_aux

namespace PEqualNP.Outside.L_lib_3250_aux
open Finset
open scoped Classical
variable {d m s K : ℕ}
noncomputable def M (m : ℕ) : ℝ := (2:ℝ)^m
noncomputable def mass (send : Sender d m s K) (z : Fin K) (q : Fin (2^(d*s))) :=
  ((cell send z q).card:ℝ)/(M m)^d
noncomputable def widths (send : Sender d m s K) (z : Fin K) (q : Fin (2^(d*s))) (i : Fin d) :=
  ((side send z q i).card:ℝ)/M m
theorem M_pos (m : ℕ) : 0 < M m := by unfold M;positivity
theorem alphabet_card : Fintype.card (Alphabet m)=(2:ℕ)^m := by simp [Alphabet]
theorem input_card : Fintype.card (Input d m)=(2^m)^d := by simp [Input,alphabet_card]
theorem upper_width (send : Sender d m s K) (z : Fin K) (q : Fin (2^(d*s))) (i : Fin d) : widths send z q i ≤ 1 := by
  apply (div_le_iff₀ (M_pos _)).mpr
  rw [one_mul]
  have h := (side send z q i).card_le_univ
  rw [alphabet_card] at h
  unfold M;exact_mod_cast h
noncomputable def box (send : Sender d m s K) (z : Fin K) (q : Fin (2^(d*s))) := Fintype.piFinset (side send z q)
theorem box_subset (send : Sender d m s K) (z : Fin K) (q : Fin (2^(d*s))) : cell send z q⊆box send z q := by
  intro x hx
  apply Fintype.mem_piFinset.mpr
  intro i
  exact mem_image.mpr ⟨x,hx,rfl⟩
theorem box_width (send : Sender d m s K) (z : Fin K) (q : Fin (2^(d*s))) :
    (∏ i,widths send z q i)=((box send z q).card:ℝ)/(M m)^d := by
  simp [widths,box,Fintype.card_piFinset,prod_div_distrib]
theorem mass_width (send : Sender d m s K) (z : Fin K) (q : Fin (2^(d*s))) :
    mass send z q ≤ ∏ i,widths send z q i := by
  rw [box_width]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (box_subset ..))) (pow_nonneg (M_pos _).le _)
theorem by_cells (send : Sender d m s K) (z : Fin K) (f : Fin (2^(d*s)) → ℝ) :
    ∑ x : Input d m,f (send z x)=∑ q,((cell send z q).card:ℝ)*f q := by
  classical
  have h (x : Input d m) : f (send z x)=∑ q,if send z x=q then f q else 0 := by simp
  simp_rw [h]
  rw [sum_comm]
  apply sum_congr rfl;intro q _
  rw [←sum_filter];simp [cell]
theorem mass_sum (send : Sender d m s K) (z : Fin K) : ∑ q,mass send z q=1 := by
  have h := by_cells send z (fun _ => (1:ℝ))
  simp only [mul_one,sum_const,card_univ,nsmul_eq_mul,input_card,Nat.cast_pow,Nat.cast_ofNat] at h
  rw [show (∑ q,mass send z q)=(∑ q,((cell send z q).card:ℝ))/(M m)^d from (Finset.sum_div ..).symm]
  rw [←h]
  exact div_self (pow_ne_zero _ (M_pos m).ne')
noncomputable def testSum (d m t : ℕ) (f : Input d m → Input d m → Finset (Fin d) → ℝ) :=
  ∑ x : Input d m,∑ T∈(univ : Finset (Fin d)).powersetCard t,∑ y∈trials x T,f x y T
theorem trial_const (t : ℕ) (r : ℝ) :
    testSum d m t (fun _ _ _ => r)=
    (M m)^d*(d.choose t:ℝ)*(M m-1)^t*(M m)^(d-t)*r := by
  have card (x : Input d m) {T : Finset (Fin d)} (ht : T∈univ.powersetCard t) :
      ((trials x T).card:ℝ)=(M m-1)^t*(M m)^(d-t) := by
    rw [trials_card,(mem_powersetCard.mp ht).2]
    push_cast [Nat.cast_sub (Nat.one_le_pow _ _ (by decide : 0 < 2))]
    rfl
  unfold testSum
  simp only [sum_const,nsmul_eq_mul]
  have eq (x : Input d m) : (∑ T∈univ.powersetCard t,((trials x T).card:ℝ)*r)=
      (d.choose t:ℝ)*((M m-1)^t*(M m)^(d-t)*r) := by
    convert (sum_congr rfl (fun T ht => congrArg (fun q : ℝ => q*r) (card x ht))) using 1
    simp
  simp_rw [eq];simp [input_card,M];ring
theorem raw_row (send : Sender d m s K) (z : Fin K) (q : Fin (2^(d*s))) (t : ℕ) (td : t ≤ d) :
    (∑ T∈(univ : Finset (Fin d)).powersetCard t,((slice T (side send z q)).card:ℝ))=
    (M m)^d*es (fun i => 1-widths send z q i) univ t := by
  unfold es;rw [mul_sum]
  apply sum_congr rfl
  intro T hT
  have sz := (mem_powersetCard.mp hT).2
  have eq (i : Fin d) : ((2^m-(side send z q i).card:ℕ):ℝ)=M m*(1-widths send z q i) := by
    rw [Nat.cast_sub (alphabet_card ▸ (side send z q i).card_le_univ)]
    unfold widths
    field_simp [(M_pos m).ne']
    unfold M;push_cast;ring
  rw [card_slice,sz]
  push_cast only [Nat.cast_mul,Nat.cast_prod,Nat.cast_pow,Nat.cast_ofNat]
  simp_rw [eq]
  rw [prod_mul_distrib,prod_const,sz]
  change _*(M m)^(d-t)=_
  have power : (M m)^t*(M m)^(d-t)=(M m)^d := by rw [←pow_add,Nat.add_sub_of_le td]
  linear_combination (∏ i∈T,(1-widths send z q i))*power
theorem raw_total (send : Sender d m s K) (t : ℕ) (td : t ≤ d) :
    testSum d m t (fun x y T => (avoids send x y T:ℝ))=
    ((M m)^d*(M m)^d*(d.choose t:ℝ))*(∑ z,∑ q,reward t (widths send z q) (mass send z q)) := by
  have row (x : Input d m) :
      (∑ T∈univ.powersetCard t,∑ y∈trials x T,(avoids send x y T:ℝ))=
      ∑ z : Fin K,(M m)^d*es (fun i => 1-widths send z (send z x) i) univ t := by
    have inner (T : Finset (Fin d)) : (∑ y∈trials x T,(avoids send x y T:ℝ))=∑ z : Fin K,((slice T (proj send z x)).card:ℝ) := by exact_mod_cast sum_avoids send x T
    simp_rw [inner];rw [sum_comm];apply sum_congr rfl;intro z _;exact raw_row send z (send z x) t td
  unfold testSum;simp_rw [row];rw [sum_comm,Finset.mul_sum]
  apply sum_congr rfl;intro z _
  rw [by_cells send z (fun q => (M m)^d*es (fun i => 1-widths send z q i) univ t),Finset.mul_sum]
  apply sum_congr rfl;intro q _
  unfold reward mass
  have nz := (M_pos m).ne'
  have choose : (d.choose t:ℝ)≠0 := by exact_mod_cast (Nat.choose_pos td).ne'
  field_simp [nz,choose]
end PEqualNP.Outside.L_lib_3250_aux

namespace PEqualNP.Outside.L_lib_3250_aux
noncomputable def mid (s : ℕ) : ℝ := ((2:ℝ)^s)⁻¹
def beta (m s : ℕ) : ℚ := ((2:ℚ)^(m-s)-1)/((2:ℚ)^m-1)
theorem mid_pos (s : ℕ) : 0 < mid s := by unfold mid;positivity
theorem mid_half {s : ℕ} (sp : 0 < s) : mid s ≤ 1/2 := by
  unfold mid
  rw [←one_div ((2:ℝ)^s)]
  apply (div_le_div_iff_of_pos_left (by norm_num : (0:ℝ) < 1) (by positivity : (0:ℝ) < 2^s) (by norm_num : (0:ℝ) < 2)).mpr
  simpa using (show (2:ℝ)^1 ≤ 2^s from pow_le_pow_right₀ (by norm_num) sp)
theorem mult_mid (d s : ℕ) : (2:ℝ)^(d*s)*(mid s)^d=1 := by
  rw [Nat.mul_comm,pow_mul];simp [mid,←mul_pow]
theorem mid_M {m s : ℕ} (sm : s ≤ m) : mid s*M m=(2:ℝ)^(m-s) := by
  unfold mid M
  nth_rw 1 [←Nat.sub_add_cancel sm]
  rw [pow_add]
  field_simp
theorem prec {m s : ℕ} (sp : 0 < s) (sm : s < m) :
    0 ≤ beta m s ∧ beta m s < 1 ∧
    ((2^m-1:ℕ):ℚ)*(1-beta m s)=(2^m-2^(m-s):ℕ) := by
  have mp : 0 < m := sp.trans sm
  have mpos : (1:ℚ) < 2^m := one_lt_pow₀ (by norm_num) mp.ne'
  have low : (1:ℚ) ≤ 2^(m-s) := one_le_pow₀ (by norm_num)
  have strict : (2:ℚ)^(m-s) < 2^m := pow_lt_pow_right₀ (by norm_num) (by omega)
  have natM : 1 ≤ (2:ℕ)^m := Nat.one_le_pow _ _ (by decide)
  have natL : (2:ℕ)^(m-s) ≤ 2^m := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
  unfold beta
  refine ⟨div_nonneg (sub_nonneg.mpr low) (by linarith),(div_lt_one (by linarith)).mpr (by linarith),?_⟩
  push_cast [Nat.cast_sub natM,Nat.cast_sub natL]
  field_simp
  ring
theorem precision_id {m s : ℕ} (sp : 0 < s) (sm : s < m) :
    (1-(beta m s:ℝ))*(M m-1)=(1-mid s)*M m := by
  have mpos : (1:ℝ) < M m := one_lt_pow₀ (by norm_num) (sp.trans sm).ne'
  have side := mid_M sm.le
  have rat : (beta m s:ℝ)=((2:ℝ)^(m-s)-1)/(M m-1) := by unfold beta M;push_cast;rfl
  rw [rat]
  field_simp [ne_of_gt (sub_pos.mpr mpos)]
  nlinarith
theorem opt_total {d m s t K : ℕ} (sp : 0 < s) (sm : s < m) (td : t ≤ d) :
    testSum d m t (fun _ _ _ => ((1-(beta m s:ℝ))^t*(K:ℝ)))=
    ((M m)^d*(M m)^d*(d.choose t:ℝ))*((K:ℝ)*(1-mid s)^t) := by
  rw [trial_const]
  have work := congrArg (fun a : ℝ => a^t) (precision_id sp sm)
  simp only [mul_pow] at work
  have e : (M m)^t*(M m)^(d-t)=(M m)^d := by rw [←pow_add,Nat.add_sub_of_le td]
  calc
    _ = (M m)^d*(d.choose t:ℝ)*(K:ℝ)*((1-(beta m s:ℝ))^t*(M m-1)^t)*(M m)^(d-t) := by ring
    _ = _ := by rw [work];linear_combination (M m)^d*(d.choose t:ℝ)*(K:ℝ)*(1-mid s)^t*e
end PEqualNP.Outside.L_lib_3250_aux

namespace PEqualNP.Outside.L_lib_3250_aux
open Finset
open scoped Classical
theorem sum_compare {U : Type} (S : Finset U) (f g : U → ℝ) (le : ∀ i∈S,f i ≤ g i) :
    (∑ i∈S,f i) ≤ ∑ i∈S,g i ∧
      ((∑ i∈S,f i)=∑ i∈S,g i → ∀ i∈S,f i=g i) := by
  refine ⟨sum_le_sum le,?_⟩
  intro eq i hi
  by_contra ne
  exact (Finset.sum_lt_sum le ⟨i,hi,lt_of_le_of_ne (le i hi) ne⟩).ne eq
variable {d m s t K : ℕ} (send : Sender d m s K)
noncomputable def totalReward := ∑ z : Fin K,∑ q : Fin (2^(d*s)),reward t (widths send z q) (mass send z q)
theorem reward_cap (tp : 0 < t) (td : t < d) (sp : 0 < s) :
    totalReward (t := t) send ≤ (K:ℝ)*(1-mid s)^t ∧
    (totalReward (t := t) send=(K:ℝ)*(1-mid s)^t → ∀ z q,(∀ i,widths send z q i=mid s) ∧ mass send z q=(mid s)^d) := by
  let D := (d:ℝ)
  let b := Tangent.slope d t (mid s)
  let g := Tangent.gap d t (mid s) (mid s)
  let f (z : Fin K) (q : Fin (2^(d*s))) := D*reward t (widths send z q) (mass send z q)
  let L (z : Fin K) (q : Fin (2^(d*s))) := mass send z q*b+g
  have Dpos : 0 < D := by dsimp [D];exact_mod_cast tp.trans td
  have cellLe (z : Fin K) (q : Fin (2^(d*s))) : f z q ≤ L z q ∧ (f z q=L z q →
      (∀ i,widths send z q i=mid s) ∧ mass send z q=(mid s)^d) :=
    reward_bound tp td (widths send z q)
      (fun _ => div_nonneg (Nat.cast_nonneg _) (M_pos m).le) (upper_width send z q)
      (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (M_pos m).le _)) (mass_width send z q) (mid_pos s) (mid_half sp)
  have rows (z : Fin K) := sum_compare univ (f z) (L z) (fun q _ => (cellLe z q).1)
  have all := sum_compare univ (fun z => ∑ q,f z q) (fun z => ∑ q,L z q) (fun z _ => (rows z).1)
  have ld (z : Fin K) : (∑ q,L z q)=D*(1-mid s)^t := by
    simp only [L,sum_add_distrib,←Finset.sum_mul,mass_sum,one_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    change b+(2:ℝ)^(d*s)*((mid s)^d*(D*(1-mid s)^t-b))=_
    rw [←mul_assoc,mult_mid,one_mul];ring
  have rs : (∑ z,∑ q,L z q)=D*((K:ℝ)*(1-mid s)^t) := by simp only [ld,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];ring
  have ls : (∑ z,∑ q,f z q)=D*totalReward (t := t) send := by simp only [f,totalReward,Finset.mul_sum]
  have cap := all.1
  rw [ls,rs] at cap
  refine ⟨le_of_mul_le_mul_left cap Dpos,?_⟩
  intro eq z q
  have eqq : (∑ z,∑ q,f z q)=∑ z,∑ q,L z q := by rw [ls,rs,eq]
  exact (cellLe z q).2 ((rows z).2 (all.2 eqq z (mem_univ _)) q (mem_univ _))
theorem test_compare (r : ℝ) (f : Input d m → Input d m → Finset (Fin d) → ℝ)
    (le : ∀ x y (T : Finset (Fin d)),T.card=t → (∀ i∈T,y i≠x i) → r ≤ f x y T) :
    testSum d m t (fun _ _ _ => r) ≤ testSum d m t f ∧
      (testSum d m t (fun _ _ _ => r)=testSum d m t f →
      ∀ x y T,T.card=t → (∀ i∈T,y i≠x i) → r=f x y T) := by
  let Ts := (univ:Finset (Fin d)).powersetCard t
  have a (x : Input d m) (T : Finset (Fin d)) (ht : T∈Ts) := sum_compare (trials x T) (fun _ => r) (fun y => f x y T)
    (fun y hy => le x y T (mem_powersetCard.mp ht).2 ((trials_mem ..).mp hy))
  have b (x : Input d m) := sum_compare Ts (fun T => ∑ _y∈trials x T,r) (fun T => ∑ y∈trials x T,f x y T) (fun T ht => (a x T ht).1)
  have c := sum_compare univ (fun x => ∑ T∈Ts,∑ _y∈trials x T,r) (fun x => ∑ T∈Ts,∑ y∈trials x T,f x y T) (fun x _ => (b x).1)
  refine ⟨c.1,?_⟩
  intro eq x y T sz diff
  have ht : T∈Ts := mem_powersetCard.mpr ⟨subset_univ _,sz⟩
  exact (a x T ht).2 ((b x).2 (c.2 eq x (mem_univ _)) T ht) y ((trials_mem ..).mpr diff)
theorem extremes (tp : 0 < t) (td : t < d) (sp : 0 < s) (sm : s < m) (kp : 0 < K) {p : ℚ}
    (feas : Feasible send t p) :
    p ≤ (1-beta m s)^t ∧ (p=(1-beta m s)^t →
      (∀ z q,(∀ i,widths send z q i=mid s) ∧ mass send z q=(mid s)^d) ∧
      ∀ x y (T : Finset (Fin d)),T.card=t → (∀ i∈T,y i≠x i) → avoids send x y T=K*(1-beta m s)^t) := by
  let base := (1-(beta m s:ℝ))^t
  let A := (M m)^d*(M m)^d*(d.choose t:ℝ)
  let cost := testSum d m t (fun x y T => (avoids send x y T:ℝ))
  have Ap : 0 < A := mul_pos (mul_pos (pow_pos (M_pos _) _) (pow_pos (M_pos _) _)) (by exact_mod_cast Nat.choose_pos td.le)
  have lower := test_compare ((p:ℝ)*(K:ℝ)) (fun x y T => (avoids send x y T:ℝ)) (fun x y T sz h => by exact_mod_cast feasible_bound feas x y T sz h)
  have upper := reward_cap send tp td sp
  have ev : cost=A*totalReward (t := t) send := raw_total send t td.le
  have opt : testSum d m t (fun _ _ _ => base*(K:ℝ))=A*((K:ℝ)*(1-mid s)^t) := opt_total sp sm td.le
  have lo : testSum d m t (fun _ _ _ => (p:ℝ)*(K:ℝ)) ≤ cost := lower.1
  have hi : cost ≤ testSum d m t (fun _ _ _ => base*(K:ℝ)) := by rw [ev,opt];exact mul_le_mul_of_nonneg_left upper.1 Ap.le
  have cap := lo.trans hi
  rw [trial_const,trial_const] at cap
  have m1 : 0 < M m-1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) (sp.trans sm).ne')
  have coeff : 0 < (M m)^d*(d.choose t:ℝ)*(M m-1)^t*(M m)^(d-t) := by
    have cc : (0:ℝ) < d.choose t := by exact_mod_cast Nat.choose_pos td.le
    have := M_pos m;positivity
  have bound : (p:ℝ) ≤ base := le_of_mul_le_mul_right (le_of_mul_le_mul_left cap coeff) (by exact_mod_cast kp)
  refine ⟨by dsimp only [base] at bound;exact_mod_cast bound,?_⟩
  intro atBest
  have eq : (p:ℝ)=base := by dsimp only [base];exact_mod_cast atBest
  have between : testSum d m t (fun _ _ _ => (p:ℝ)*(K:ℝ))=cost := lo.antisymm (eq ▸ hi)
  have req : totalReward (t := t) send=(K:ℝ)*(1-mid s)^t := by
    apply mul_left_cancel₀ Ap.ne'
    rw [←ev,←opt,←eq];exact between.symm
  refine ⟨upper.2 req,?_⟩
  intro x y T sz diff
  have sat := (lower.2 between x y T sz diff).symm
  rw [eq,mul_comm base] at sat
  dsimp only [base] at sat
  exact_mod_cast sat
end PEqualNP.Outside.L_lib_3250_aux

namespace PEqualNP.Outside.L_lib_3250_aux
open Finset
open scoped Classical
variable {d m s t K : ℕ}
def Boxes (send : Sender d m s K) := (∀ z x i,(proj send z x i).card=2^(m-s)) ∧
  ∀ z (x v : Input d m),send z v=send z x ↔ ∀ i,v i∈proj send z x i
def Balanced (send : Sender d m s K) (t : ℕ) := ∀ (x y : Input d m) (I : Finset (Fin d)), I.card ≤ t →
  (∀ i∈I,y i≠x i) → allHits send x y I=K*(beta m s)^I.card
theorem boxes_of_saturation (send : Sender d m s K) (sm : s ≤ m)
    (all : ∀ z q,(∀ i,widths send z q i=mid s) ∧ mass send z q=(mid s)^d) : Boxes send := by
  classical
  have widthsEq (z : Fin K) (q : Fin (2^(d*s))) (i : Fin d) : (side send z q i).card=2^(m-s) := by
    have eq := (div_eq_iff (M_pos m).ne').mp ((all z q).1 i)
    rw [mid_M sm] at eq
    exact_mod_cast eq
  refine ⟨fun z x i => widthsEq z (send z x) i,?_⟩
  intro z x v
  let q := send z x
  have peq : (∏ i,widths send z q i)=(mid s)^d := by simp [(all z q).1]
  have eq := ((all z q).2.trans peq.symm).trans (box_width send z q)
  change ((cell send z q).card:ℝ)/(M m)^d=((box send z q).card:ℝ)/(M m)^d at eq
  have cards : (cell send z q).card=(box send z q).card := by
    field_simp [(M_pos m).ne'] at eq
    exact_mod_cast eq
  have boxesEq := eq_of_subset_of_card_le (box_subset send z q) cards.ge
  have mem : v∈cell send z q ↔ send z v=send z x := by simp [cell,q]
  exact mem.symm.trans (boxesEq ▸ Fintype.mem_piFinset)
theorem flipMoments {D Z : Type} [Fintype Z] (P : Z → D → Prop) (A B : Finset D) :
    mixed (fun z i => ¬P z i) A B=mixed P B A := by
  unfold mixed
  apply congrArg (fun S : Finset Z => (S.card:ℚ))
  ext z
  simp only [mem_filter,mem_univ,true_and,not_not,and_comm]
theorem characterization (send : Sender d m s K) (tp : 0 < t) (td : t < d)
    (sp : 0 < s) (sm : s < m) (kp : 0 < K) :
    (∀ p : ℚ,Feasible send t p → p ≤ (1-beta m s)^t) ∧
    (Feasible send t ((1-beta m s)^t) ↔ Boxes send ∧ Balanced send t) := by
  classical
  have β := prec sp sm
  refine ⟨fun p hp => (extremes send tp td sp sm kp hp).1,?_,?_⟩
  · intro good
    obtain ⟨saturated,exactT⟩ := (extremes send tp td sp sm kp good).2 rfl
    have boxes := boxes_of_saturation send sm.le saturated
    refine ⟨boxes,?_⟩
    intro x y I it diff
    let pred := hits send x y
    have lower (J : Finset (Fin d)) (sub : J⊆I) :
        mixed (fun z i => ¬pred z i) ∅ J=(Fintype.card (Fin K):ℚ)*(1-beta m s)^J.card := by
      rw [flipMoments,Fintype.card_fin]
      apply avoid_down send x y J ((card_le_card sub).trans it) td.le (fun i hi => diff i (sub hi))
        (fun z i => boxes.1 z x i) (sub_pos.mpr β.2.1) β.2.2 (fun y T sz ne => exactT x y T sz ne)
      exact Nat.one_lt_pow (sp.trans sm).ne' (by decide)
    have inversion := avoidFromMoments (1-beta m s) (fun z i => ¬pred z i) I it lower
    rw [flipMoments,Fintype.card_fin] at inversion
    simpa [allHits,pred] using inversion
  · rintro ⟨_,bal⟩;exact balanced_feasible send (beta m s) β.1 β.2.1.le bal
end PEqualNP.Outside.L_lib_3250_aux


namespace PEqualNP.Outside.L_lib_3250_aux
theorem equal_filter_card {A : Type} {P Q : A → Prop} {u v : Fintype A}
    {p : DecidablePred P} {q : DecidablePred Q} (same : ∀ a,P a ↔ Q a) :
    (@Finset.filter A P p (@Finset.univ A u)).card=(@Finset.filter A Q q (@Finset.univ A v)).card := by
  have eq : P=Q := funext fun a => propext (same a)
  subst Q
  cases Subsingleton.elim u v
  cases Subsingleton.elim p q
  rfl
end PEqualNP.Outside.L_lib_3250_aux
open PEqualNP.Outside.L_lib_3250_aux
set_option maxHeartbeats 1200000 in
theorem PEqualNP.Outside.L_lib_3250 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ d m s t K : Nat, 2 ≤ t → t < d → 0 < s → s < m → 0 < K →
  let A := Fin m → Bool
  let X := Fin d → A
  let M := (2 : ℚ)^m
  let L := (2 : Nat)^(m-s)
  let beta := ((L : ℚ)-1)/(M-1)
  ∀ send : Fin K → X → Fin (2^(d*s)),
    let proj := fun (z : Fin K) (x : X) (i : Fin d) =>
      (Finset.univ.filter (fun v : X => send z v = send z x)).image (fun v => v i)
    let feasible := fun (p : ℚ) =>
      ∃ read : Fin K → Fin (2^(d*s)) → X → Fin d → Bool,
        (∀ z x y i, x i = y i → read z (send z x) y i = true) ∧
        ∀ x y (T : Finset (Fin d)), T.card = t → p * K ≤
          ((Finset.univ.filter (fun z =>
            ∀ i ∈ T, read z (send z x) y i = decide (x i = y i))).card : ℚ)
    let boxes := (∀ z x i, (proj z x i).card = L) ∧
      (∀ z (x v : X), send z v = send z x ↔ ∀ i, v i ∈ proj z x i)
    let balanced := ∀ (x y : X) (I : Finset (Fin d)), I.card ≤ t →
      (∀ i ∈ I, y i ≠ x i) →
      ((Finset.univ.filter (fun z => ∀ i ∈ I, y i ∈ proj z x i)).card : ℚ)
        = K * beta^I.card
    (∀ p : ℚ, feasible p → p ≤ (1-beta)^t) ∧
      (feasible ((1-beta)^t) ↔ boxes ∧ balanced)) := by
  classical
  intro d m s t K t2 td sp sm kp A X Mloc L b send localProj fea boxes bal
  have βeq : b=beta m s := by unfold b Mloc L beta;push_cast;rfl
  have peq (z : Fin K) (x : X) (i : Fin d) : localProj z x i=proj send z x i := by
    ext a
    simp only [localProj,proj,side,cell,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
    rfl
  have feasibleEq (p : ℚ) : fea p ↔ Feasible send t p := by
    dsimp only [fea,Feasible]
    apply exists_congr;intro read
    apply and_congr_right;intro _
    apply forall_congr';intro x
    apply forall_congr';intro y
    apply forall_congr';intro T
    apply imp_congr_right;intro _
    apply Iff.of_eq
    apply congrArg (fun n : ℕ => p*(K:ℚ) ≤ (n:ℚ))
    apply equal_filter_card
    intro z
    apply forall_congr';intro i
    apply imp_congr_right;intro _
    by_cases same : x i=y i <;> simp [same]
  have boxEq : boxes ↔ Boxes send := by
    dsimp only [boxes,Boxes]
    simp_rw [peq]
    rfl
  have balEq : bal ↔ Balanced send t := by
    dsimp only [bal,PEqualNP.Outside.L_lib_3250_aux.Balanced]
    apply forall_congr';intro x
    apply forall_congr';intro y
    apply forall_congr';intro I
    apply imp_congr_right;intro _
    apply imp_congr_right;intro _
    rw [βeq]
    apply Iff.of_eq
    apply congrArg (fun n : ℕ => (n:ℚ)=(K:ℚ)*(beta m s)^I.card)
    apply equal_filter_card
    intro z
    simp only [hits,peq,Finset.notMem_empty]
    tauto
  have solved := characterization send (by omega : 0 < t) td sp sm kp
  rw [βeq]
  exact ⟨fun p hp => solved.1 p ((feasibleEq p).mp hp),
    (feasibleEq _).trans (solved.2.trans (boxEq.and balEq).symm)⟩

