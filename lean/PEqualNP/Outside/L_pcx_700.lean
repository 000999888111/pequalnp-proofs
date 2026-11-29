import PEqualNP.Defs
import Mathlib.Data.ZMod.Basic

namespace PEqualNP.Outside.L_pcx_700

open Finset

def count {N : ℕ} (E : Fin N → Fin N → Bool) (f : Fin N → Bool) (v : Fin N) (s : Bool) : ℕ :=
  (univ.filter (fun u => E v u = true ∧ f u = s)).card

def err {N : ℕ} (g f : Fin N → Bool) : ℕ := (univ.filter (fun v => g v ≠ f v)).card

def corr {N : ℕ} (E : Fin N → Fin N → Bool) (g : Fin N → Bool) (v : Fin N) :=
  decide (count E g v true < count E g v false)

lemma change_le {N : ℕ} (E : Fin N → Fin N → Bool) (g f : Fin N → Bool) (v : Fin N) (s : Bool) :
    count E g v s ≤ count E f v s + err g f := by
  let A := univ.filter (fun u => E v u = true ∧ g u = s)
  let B := univ.filter (fun u => E v u = true ∧ f u = s)
  let D := univ.filter (fun u => g u ≠ f u)
  have sub : A ⊆ B ∪ D := by
    intro u hu
    obtain ⟨_,he,hg⟩ := mem_filter.mp hu
    by_cases h : g u = f u
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,he,h ▸ hg⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  exact (card_le_card sub).trans (card_union_le _ _)

lemma err_symm {N : ℕ} (f g : Fin N → Bool) : err f g = err g f := by simp [err, ne_comm]

lemma correction {N m : ℕ} (E : Fin N → Fin N → Bool) (f g : Fin N → Bool)
    (stable : ∀ v, count E f v (f v) + m ≤ count E f v (!(f v))) (near : 2*err g f < m) :
    corr E g = f := by
  funext v
  have st := stable v
  have hi := change_le E f g v (!(f v))
  have lo := change_le E g f v (f v)
  rw [err_symm f g] at hi
  cases h : f v <;> simp only [h, Bool.not_false, Bool.not_true] at st hi lo ⊢ <;>
    simp [corr] <;> omega

def seen {N : ℕ} (E : Fin N → Fin N → Bool) (f : Fin N → Bool) (v : Fin N) (s : Bool) (r : ℕ) : Prop :=
  ∃ u : Fin N, u.val = r ∧ E v u = true ∧ f u = s

open Classical

lemma count_seen {N k : ℕ} (hn : N ≤ k) (E : Fin N → Fin N → Bool) (f : Fin N → Bool) (v : Fin N) (s : Bool) :
    (univ.filter (fun r : Fin k => seen E f v s r.val)).card = count E f v s := by
  let e : Fin N ↪ Fin k := ⟨fun u => ⟨u.val,u.isLt.trans_le hn⟩,fun a b h => Fin.ext (congrArg (fun q : Fin k => q.val) h)⟩
  let A := univ.filter (fun u => E v u = true ∧ f u = s)
  have eq : univ.filter (fun r : Fin k => seen E f v s r.val) = A.map e := by
    ext r
    simp only [mem_filter, mem_univ, true_and, mem_map, A]
    constructor
    · rintro ⟨u,hu,he,hf⟩; exact ⟨u,⟨he,hf⟩,Fin.ext hu⟩
    · rintro ⟨u,⟨he,hf⟩,hu⟩; exact ⟨u,congrArg (fun q : Fin k => q.val) hu,he,hf⟩
  rw [eq,card_map]; rfl

noncomputable def votes {N t : ℕ} (E : Fin N → Fin N → Bool) (pos : Fin t → ℕ) (w : Fin t → Bool) (v : Fin N) (s : Bool) : ℕ :=
  (univ.filter (fun i => w i = s ∧ ∃ u : Fin N, u.val = pos i ∧ E v u = true)).card

def label {N : ℕ} (f : Fin N → Bool) (r : ℕ) : Bool := if h : r < N then f ⟨r,h⟩ else false

lemma votes_real {N t : ℕ} (E : Fin N → Fin N → Bool) (f : Fin N → Bool) (pos : Fin t → ℕ) (v : Fin N) (s : Bool) :
    votes E pos (fun i => label f (pos i)) v s = (univ.filter (fun i => seen E f v s (pos i))).card := by
  unfold votes
  apply congrArg Finset.card; ext i; simp only [mem_filter, mem_univ,true_and]
  constructor
  · rintro ⟨hf,u,hu,he⟩; refine ⟨u,hu,he,?_⟩; simpa [← hu,label] using hf
  · rintro ⟨u,hu,he,hf⟩; exact ⟨by simpa [← hu,label] using hf, u,hu,he⟩

noncomputable def mark {N : ℕ} (E : Fin N → Fin N → Bool) (f : Fin N → Bool) (v : Fin N) (r : ℕ) : ℤ :=
  (if seen E f v (!(f v)) r then 1 else 0) - (if seen E f v (f v) r then 1 else 0)

lemma mark_sq {N : ℕ} (E : Fin N → Fin N → Bool) (f : Fin N → Bool) (v : Fin N) (r : ℕ) :
    (mark E f v r)^2 ≤ 1 := by
  unfold mark
  split <;> split <;> decide

lemma sum_marks {N k : ℕ} (E : Fin N → Fin N → Bool) (f : Fin N → Bool) (v : Fin N) (q : Fin k → ℕ) :
    (∑ i, mark E f v (q i)) = ((univ.filter (fun i => seen E f v (!(f v)) (q i))).card : ℤ) -
      ((univ.filter (fun i => seen E f v (f v) (q i))).card : ℤ) := by
  simp [mark,sum_sub_distrib]

noncomputable def affine {p : ℕ} [NeZero p] (i : Fin p) (z : Fin p × Fin p) : Fin p := z.1*i+z.2

lemma affine_val {p : ℕ} [NeZero p] (i : Fin p) (z : Fin p × Fin p) :
    (affine i z).val = (z.1.val*i.val+z.2.val)%p := by simp [affine,Fin.val_add,Fin.val_mul]

lemma uniform {p : ℕ} [NeZero p] (i : Fin p) (h : Fin p → ℤ) :
    (∑ z : Fin p × Fin p, h (affine i z)) = (p : ℤ) * ∑ r, h r := by
  let e : (Fin p × Fin p) ≃ (Fin p × Fin p) :=
    { toFun := fun z => (z.1,affine i z)
      invFun := fun z => (z.1,z.2 - z.1*i)
      left_inv := by rintro ⟨a,c⟩; simp [affine]
      right_inv := by rintro ⟨a,c⟩; simp [affine] }
  exact (e.sum_comp (fun z => h z.2)).trans (by simp [Fintype.sum_prod_type])

lemma pair_uniform {p : ℕ} [Fact p.Prime] [NeZero p] (i j : Fin p) (hij : i ≠ j) (h : Fin p → Fin p → ℤ) :
    (∑ z : Fin p × Fin p, h (affine i z) (affine j z)) = ∑ r, ∑ s, h r s := by
  classical
  let e := ZMod.finEquiv p
  have hd : e i - e j ≠ 0 := sub_ne_zero.mpr (fun z => hij (e.injective z))
  let F : (Fin p × Fin p) → Fin p × Fin p := fun z => (affine i z,affine j z)
  have inj : Function.Injective F := by
    rintro ⟨a,c⟩ ⟨b,d⟩ hz
    have h1 := congrArg e (congrArg Prod.fst hz)
    have h2 := congrArg e (congrArg Prod.snd hz)
    change e (a*i+c) = e (b*i+d) at h1
    change e (a*j+c) = e (b*j+d) at h2
    simp only [map_add,map_mul] at h1 h2
    have prod0 : (e a-e b)*(e i-e j) = 0 := by linear_combination h1 - h2
    have eq := sub_eq_zero.mp ((mul_eq_zero.mp prod0).resolve_right hd)
    have hab := e.injective eq
    subst b; exact Prod.ext rfl (e.injective (add_left_cancel h1))
  let perm := Equiv.ofBijective F ((Finite.injective_iff_bijective).mp inj)
  exact (perm.sum_comp (fun z => h z.1 z.2)).trans (Fintype.sum_prod_type _)

lemma secondMoment {p t : ℕ} [Fact p.Prime] [NeZero p] (I : Fin t ↪ Fin p) (h : Fin p → ℤ)
    (bounded : ∀ r, h r ^ 2 ≤ 1) :
    let A := ∑ r, h r
    let Z := fun r => (p : ℤ)*h r - A
    (∑ z : Fin p × Fin p, (∑ i : Fin t, Z (affine (I i) z))^2) ≤ (t : ℤ)*p^4 := by
  dsimp only
  let A := ∑ r, h r
  let Z := fun r => (p : ℤ)*h r - A
  have zero : ∑ r, Z r = 0 := by simp [Z, sum_sub_distrib, ← mul_sum, A]
  have sumSq : (∑ r, h r^2) ≤ (p:ℤ) := calc
    _ ≤ ∑ _ : Fin p, (1:ℤ) := sum_le_sum (fun r _ => bounded r)
    _ = _ := by simp
  have zz : ∑ r, Z r ^ 2 ≤ (p:ℤ)^3 := calc
    _ = ∑ r, ((p:ℤ)^2 * h r^2 - (2*p*A)*h r + A^2) := by
      apply sum_congr rfl; intro r _; dsimp [Z]; ring
    _ = (p:ℤ)^2*(∑ r, h r^2) - p*A^2 := by
      simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; dsimp [A]; ring
    _ ≤ (p:ℤ)^2 * p := by
      have h1 := mul_le_mul_of_nonneg_left sumSq (sq_nonneg (p:ℤ))
      have h2 := mul_nonneg (show 0 ≤ (p:ℤ) by positivity) (sq_nonneg A)
      linarith
    _ = _ := by ring
  let X := fun (z : Fin p × Fin p) (i : Fin t) => Z (affine (I i) z)
  have cross (i j : Fin t) : (∑ z, X z i * X z j) ≤ if i = j then (p:ℤ)^4 else 0 := by
    by_cases hij : i = j
    · subst j; rw [if_pos rfl]
      change (∑ z, Z (affine (I i) z) * Z (affine (I i) z)) ≤ _
      simp_rw [← pow_two]
      calc _ = (p:ℤ)*∑ r, Z r^2 := uniform (I i) (fun r => Z r^2)
           _ ≤ (p:ℤ)*p^3 := by gcongr
           _ = _ := by ring
    · rw [if_neg hij]
      exact le_of_eq ((pair_uniform (I i) (I j) (fun eq => hij (I.injective eq)) (fun a b => Z a*Z b)).trans (by simp_rw [← mul_sum, zero, mul_zero]; simp))
  change (∑ z, (∑ i, X z i)^2) ≤ _
  calc _ = ∑ z, ∑ i, ∑ j, X z i * X z j := by
         apply sum_congr rfl; intro z _; rw [pow_two, sum_mul]; simp_rw [mul_sum]
       _ = ∑ i, ∑ j, ∑ z, X z i * X z j := by
         rw [sum_comm]; apply sum_congr rfl; intro i _; rw [sum_comm]
       _ ≤ ∑ i : Fin t, ∑ j : Fin t, (if i=j then (p:ℤ)^4 else 0) := by
         apply sum_le_sum; intro i _; exact sum_le_sum (fun j _ => cross i j)
       _ = _ := by simp

lemma tail_bound {p t m : ℕ} [Fact p.Prime] [NeZero p] (ht : 0 < t) (I : Fin t ↪ Fin p) (h : Fin p → ℤ)
    (bounded : ∀ r, h r ^ 2 ≤ 1) (margin : (m:ℤ) ≤ ∑ r, h r) (B : Finset (Fin p × Fin p))
    (wrong : ∀ z ∈ B, (∑ i, h (affine (I i) z)) ≤ 0) : B.card*t*m^2 ≤ p^4 := by
  let A := ∑ r, h r
  let Z := fun z : Fin p × Fin p => ∑ i, ((p:ℤ)* h (affine (I i) z) - A)
  have hx (z) (hz : z ∈ B) : ((t:ℤ)*m)^2 ≤ (Z z)^2 := by
    have H := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (p:ℤ) by positivity) (wrong z hz)
    have M := mul_le_mul_of_nonneg_left margin (show 0 ≤ (t:ℤ) by positivity)
    have neg : (t:ℤ)*m ≤ -Z z := by
      simp only [Z, sum_sub_distrib, ← mul_sum, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; dsimp [A]; linarith
    have mul := mul_self_le_mul_self (show (0:ℤ) ≤ t*m by positivity) neg
    nlinarith
  have bound : (B.card:ℤ)*((t:ℤ)*m)^2 ≤ (t:ℤ)*p^4 := calc
    _ = ∑ _z ∈ B, ((t:ℤ)*m)^2 := by simp
    _ ≤ ∑ z ∈ B, (Z z)^2 := sum_le_sum hx
    _ ≤ ∑ z, (Z z)^2 := sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun z _ _ => sq_nonneg _)
    _ ≤ _ := secondMoment I h bounded
  have natBound : B.card*(t*m)^2 ≤ t*p^4 := by exact_mod_cast bound
  have hz : t*(B.card*t*m^2) ≤ t*p^4 := by calc
    _ = B.card*(t*m)^2 := by ring
    _ ≤ _ := natBound
  exact Nat.le_of_mul_le_mul_left hz ht

lemma fibres {α β : Type} [Fintype α] [Fintype β] (P : α → β → Prop) :
    (∑ a, (univ.filter (fun b => P a b)).card) = ∑ b, (univ.filter (fun a => P a b)).card := by
  simp only [Finset.card_filter]; rw [sum_comm]

def position (N t p : ℕ) (z : Fin p × Fin p) (i : Fin t) : ℕ := if N ≤ t then i.val else (z.1.val*i.val+z.2.val)%p

noncomputable def voteCut {N t : ℕ} (E : Fin N → Fin N → Bool) (q : Fin t → ℕ) (w : Fin t → Bool) (v : Fin N) :=
  decide (votes E q w v true < votes E q w v false)

def good {N p : ℕ} (t m : ℕ) (E : Fin N → Fin N → Bool) (z : Fin p × Fin p) (f : Fin N → Bool) : Prop :=
  ∃ w : Fin t → Bool, 2*err (voteCut E (position N t p z) w) f < m ∧ corr E (voteCut E (position N t p z) w) = f

lemma bad_margin {N t : ℕ} (E : Fin N → Fin N → Bool) (q : Fin t → ℕ) (f : Fin N → Bool) (v : Fin N)
    (bad : voteCut E q (fun i => label f (q i)) v ≠ f v) : (∑ i, mark E f v (q i)) ≤ 0 := by
  rw [sum_marks, ← votes_real, ← votes_real]
  cases hv : f v <;> simp [voteCut,hv] at bad ⊢ <;> omega

lemma half {N t m p : ℕ} [Fact p.Prime] [NeZero p] (ht : 0 < t) (hm : 0 < m) (hnp : N ≤ p)
    (budget : 4*N*p^2 ≤ t*m^3) (E : Fin N → Fin N → Bool) (f : Fin N → Bool)
    (st : ∀ v, count E f v (f v) + m ≤ count E f v (!(f v))) :
    p^2 ≤ 2*(univ.filter (fun z : Fin p × Fin p => good t m E z f)).card := by
  let q := position N t p
  let w := fun z (i : Fin t) => label f (q z i)
  let g := fun z => voteCut E (q z) (w z)
  let e := fun z => err (g z) f
  have works (z) (h : 2*e z < m) : good t m E z f := ⟨w z,h,correction E f (g z) st h⟩
  by_cases dense : N ≤ t
  · have same (z) : g z = corr E f := by
      funext v
      change decide (votes E (q z) (w z) v true < votes E (q z) (w z) v false) = _
      rw [show w z = (fun i => label f (q z i)) from rfl, votes_real, votes_real]
      simp only [q,position,ite_eq_left dense, count_seen dense, corr]
    have stableSelf : corr E f = f := correction E f f st (by simpa [err] using hm)
    have gh (z) := works z (by simpa [e,same,stableSelf,err] using hm)
    simp [gh,pow_two]; omega
  · have tp : t ≤ p := by omega
    let I : Fin t ↪ Fin p := ⟨fun i => ⟨i.val,i.isLt.trans_le tp⟩,fun a b eq => Fin.ext (congrArg (fun z : Fin p => z.val) eq)⟩
    have each (v : Fin N) : (univ.filter (fun z => g z v ≠ f v)).card*t*m^2 ≤ p^4 := by
      let h := fun r : Fin p => mark E f v r.val
      apply tail_bound ht I h (fun r => mark_sq E f v r.val)
      · change (m:ℤ) ≤ ∑ r : Fin p, mark E f v r.val
        rw [sum_marks, count_seen hnp, count_seen hnp]
        have stv := st v; omega
      · intro z hz
        have fail := bad_margin E (q z) f v (mem_filter.mp hz).2
        have eq (i : Fin t) : (affine (I i) z).val = q z i := by
          rw [affine_val]; change _ = (if N ≤ t then _ else _); rw [ite_eq_right dense]; rfl
        simpa only [h,eq] using fail
    have swap : (∑ z, e z) = ∑ v, (univ.filter (fun z => g z v ≠ f v)).card := by
      simp only [e,err,Finset.card_filter]
      rw [sum_comm]
    have tot : (∑ z, e z)*t*m^2 ≤ N*p^4 := calc
      _ = ∑ v, (univ.filter (fun z => g z v ≠ f v)).card*t*m^2 := by rw [swap]; simp_rw [sum_mul]
      _ ≤ ∑ _ : Fin N, p^4 := sum_le_sum (fun v _ => each v)
      _ = _ := by simp
    let B := (univ : Finset (Fin p × Fin p)).filter (fun z => ¬2*e z < m)
    have bad : B.card*m ≤ 2*∑ z, e z := calc
      _ = ∑ _z ∈ B, m := by simp
      _ ≤ ∑ z ∈ B, 2*e z := sum_le_sum (fun z hz => Nat.le_of_not_gt (mem_filter.mp hz).2)
      _ ≤ ∑ z, 2*e z := sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun _ _ _ => Nat.zero_le _)
      _ = _ := (mul_sum ..).symm
    have bnd : (2*B.card)*(t*m^3) ≤ (p^2)*(t*m^3) := calc
      _ = 2*(B.card*m)*(t*m^2) := by ring
      _ ≤ 2*(2*∑ z, e z)*(t*m^2) := by gcongr
      _ = 4*((∑ z, e z)*t*m^2) := by ring
      _ ≤ 4*(N*p^4) := Nat.mul_le_mul_left 4 tot
      _ = (p^2)*(4*N*p^2) := by ring
      _ ≤ (p^2)*(t*m^3) := Nat.mul_le_mul_left _ budget
    have bsmall := Nat.le_of_mul_le_mul_right bnd (show 0<t*m^3 by positivity)
    have part : (univ.filter (fun z => 2*e z < m)).card + B.card = p^2 := by
      simpa only [B,card_univ,Fintype.card_prod,Fintype.card_fin,pow_two] using
        (card_filter_add_card_filter_not (s := (univ : Finset (Fin p × Fin p))) (p := fun z => 2*e z < m))
    have sub : univ.filter (fun z => 2*e z < m) ⊆ univ.filter (fun z : Fin p × Fin p => good t m E z f) := by
      intro z hz; exact mem_filter.mpr ⟨mem_univ _,works z (mem_filter.mp hz).2⟩
    have hs := card_le_card sub; omega

lemma size_bound {N t m p : ℕ} (hp : 0 < p) (E : Fin N → Fin N → Bool) (S : Finset (Fin N → Bool))
    (h : ∀ f ∈ S, p^2 ≤ 2*(univ.filter (fun z : Fin p × Fin p => good t m E z f)).card) : S.card ≤ 2^(t+1) := by
  let U := (univ : Finset (Fin p × Fin p))
  have cap (z : Fin p × Fin p) : (S.filter (good t m E z)).card ≤ 2^t := by
    let decode := fun w : Fin t → Bool => corr E (voteCut E (position N t p z) w)
    have sub : S.filter (good t m E z) ⊆ univ.image decode := by
      intro f hf; obtain ⟨w,_,hw⟩ := (mem_filter.mp hf).2; exact mem_image.mpr ⟨w,mem_univ _,hw⟩
    calc _ ≤ (univ.image decode).card := card_le_card sub
         _ ≤ (univ : Finset (Fin t → Bool)).card := card_image_le
         _ = _ := by simp
  have swap : (∑ f ∈ S, (U.filter (fun z => good t m E z f)).card) = ∑ z ∈ U, (S.filter (good t m E z)).card := by
    simp only [card_filter]; rw [sum_comm]
  apply Nat.le_of_mul_le_mul_right (c := p^2) _ (by positivity)
  calc S.card*p^2 = ∑ _ ∈ S, p^2 := by simp
       _ ≤ ∑ f ∈ S, 2*(U.filter (fun z => good t m E z f)).card := sum_le_sum h
       _ = 2*∑ z ∈ U, (S.filter (good t m E z)).card := by rw [← mul_sum,swap]
       _ ≤ 2*∑ _ ∈ U, 2^t := Nat.mul_le_mul_left _ (sum_le_sum (fun z _ => cap z))
       _ = 2^(t+1)*p^2 := by simp [U,pow_succ]; ring

lemma normalizeFilter {α : Type} (P : α → Prop) [d : DecidablePred P] (s : Finset α) :
    @Finset.filter α P d s = @Finset.filter α P (fun x => Classical.propDecidable (P x)) s := by
  have eq : d = (fun x => Classical.propDecidable (P x)) := Subsingleton.elim _ _
  rw [eq]

lemma normalizeUniv (n : ℕ) [d : DecidableEq (Fin n)] :
    @Finset.univ (Fin n → Bool) (@Pi.instFintype (Fin n) (fun _ => Bool) d (Fin.fintype n) (fun _ => Bool.fintype)) =
    @Finset.univ (Fin n → Bool) (@Pi.instFintype (Fin n) (fun _ => Bool) (fun a b => Classical.propDecidable (a=b)) (Fin.fintype n) (fun _ => Bool.fintype)) := by ext x; simp

lemma corr_lambda {N : ℕ} (E : Fin N → Fin N → Bool) (g : Fin N → Bool) :
    corr E g = fun v => decide (count E g v true < count E g v false) := rfl

lemma vote_lambda {N t : ℕ} (E : Fin N → Fin N → Bool) (q : Fin t → ℕ) (w : Fin t → Bool) :
    voteCut E q w = fun v => decide (votes E q w v true < votes E q w v false) := rfl

lemma normalizeDecide (P : Prop) [d : Decidable P] : @decide P d = @decide P (Classical.propDecidable P) := by
  rw [Subsingleton.elim d (Classical.propDecidable P)]

lemma normalizeIf {α : Type} (P : Prop) [d : Decidable P] (a b : α) : @ite α P d a b = @ite α P (Classical.propDecidable P) a b := by
  rw [Subsingleton.elim d (Classical.propDecidable P)]

end PEqualNP.Outside.L_pcx_700

theorem PEqualNP.Outside.L_pcx_700 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ N b m p : ℕ, 0 < N → 0 < b → 0 < m → N ≤ b*m →
  Nat.Prime p → N ≤ p → p ≤ 2*N →
  ∀ E : Fin N → Fin N → Bool,
    let V : Finset (Fin N) := Finset.univ
    let t := 16*b^3
    let T : Finset (Fin t) := Finset.univ
    let cuts : Finset (Fin N → Bool) := Finset.univ
    let count := fun (f : Fin N → Bool) (v : Fin N) (s : Bool) =>
      (V.filter (fun u => E v u = true ∧ f u = s)).card
    let stable := fun (f : Fin N → Bool) =>
      ∀ v, count f v (f v) + m ≤ count f v (!(f v))
    let correct := fun (g : Fin N → Bool) (v : Fin N) =>
      decide (count g v true < count g v false)
    let pos := fun (a c : Fin p) (i : Fin t) =>
      if N ≤ t then i.val else (a.val*i.val+c.val) % p
    let guess := fun (a c : Fin p) (w : Fin t → Bool) (v : Fin N) =>
      let votes := fun s : Bool => (T.filter (fun i =>
        w i = s ∧ ∃ u : Fin N, u.val = pos a c i ∧ E v u = true)).card
      decide (votes true < votes false)
    let good := fun (a c : Fin p) (f : Fin N → Bool) =>
      ∃ w : Fin t → Bool,
        2*(V.filter (fun v => guess a c w v ≠ f v)).card < m ∧
        correct (guess a c w) = f
    let seeds : Finset (Fin p × Fin p) := Finset.univ
    (∀ f ∈ cuts.filter stable,
      p^2 ≤ 2*(seeds.filter (fun z => good z.1 z.2 f)).card) ∧
    (cuts.filter stable).card ≤ 2^(t+1)) := by
  classical
  intro N b m p _ hb hm hnb hp hnp hpn E
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  let t := 16*b^3
  let S := Finset.univ.filter (fun f : Fin N → Bool => ∀ v, PEqualNP.Outside.L_pcx_700.count E f v (f v) + m ≤ PEqualNP.Outside.L_pcx_700.count E f v (!(f v)))
  have big : 4*N*p^2 ≤ t*m^3 := calc
    _ ≤ 4*(b*m)*(2*(b*m))^2 := by gcongr; exact hpn.trans (Nat.mul_le_mul_left 2 hnb)
    _ = _ := by dsimp [t]; ring
  have half : ∀ f ∈ S, p^2 ≤ 2*(Finset.univ.filter (fun z : Fin p × Fin p => PEqualNP.Outside.L_pcx_700.good t m E z f)).card :=
    fun f hf => PEqualNP.Outside.L_pcx_700.half (by dsimp [t]; positivity) hm hnp big E f (Finset.mem_filter.mp hf).2
  have allDone := And.intro half (PEqualNP.Outside.L_pcx_700.size_bound hp.pos E S half)
  simpa only [S,t,PEqualNP.Outside.L_pcx_700.good,PEqualNP.Outside.L_pcx_700.corr,
    PEqualNP.Outside.L_pcx_700.voteCut,PEqualNP.Outside.L_pcx_700.votes,PEqualNP.Outside.L_pcx_700.err,
    PEqualNP.Outside.L_pcx_700.count,PEqualNP.Outside.L_pcx_700.position,
    PEqualNP.Outside.L_pcx_700.normalizeFilter,PEqualNP.Outside.L_pcx_700.normalizeDecide,
    PEqualNP.Outside.L_pcx_700.normalizeIf,PEqualNP.Outside.L_pcx_700.corr_lambda,
    PEqualNP.Outside.L_pcx_700.vote_lambda,PEqualNP.Outside.L_pcx_700.normalizeUniv N] using allDone
