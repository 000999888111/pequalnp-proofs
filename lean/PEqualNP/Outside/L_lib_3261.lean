import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3261_aux
noncomputable section

namespace Scan3261

variable {n : Nat}
abbrev Arc (n : Nat) := {e : Fin n × Fin n // e.1 ≠ e.2}

def edge (x : Arc n → Bool) (u v : Fin n) := ∃ e : Arc n, e.val = (u,v) ∧ x e = false

def step (x : Arc n → Bool) (S : Finset (Fin n)) (e : Arc n) : Finset (Fin n) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  if x e = false ∧ e.val.1 ∈ S then insert e.val.2 S else S

theorem step_eq (x : Arc n → Bool) (S : Finset (Fin n)) (e : Arc n) :
    step x S e = if x e = false ∧ e.val.1 ∈ S then insert e.val.2 S else S := by
  unfold step
  split_ifs <;> first | rfl | congr 4 <;> apply Subsingleton.elim

def scan (x : Arc n → Bool) (S : Finset (Fin n)) (order : List (Arc n)) :=
  order.foldl (step x) S

theorem inflation (x : Arc n → Bool) (S : Finset (Fin n)) (e : Arc n) : S ⊆ step x S e := by
  rw [step_eq]
  split_ifs <;> simp

theorem mono (x : Arc n → Bool) {S T : Finset (Fin n)} (h : S ⊆ T) (e : Arc n) :
    step x S e ⊆ step x T e := by
  by_cases p : x e = false ∧ e.val.1 ∈ S
  · have q : x e = false ∧ e.val.1 ∈ T := ⟨p.1,h p.2⟩
    simp [step_eq,p,q,h, Finset.insert_subset_insert]
  · rw [step_eq, if_neg p]; exact h.trans (inflation x T e)

theorem scan_sublist (x : Arc n → Bool) {a b : List (Arc n)} (h : a.Sublist b)
    {S T : Finset (Fin n)} (hs : S ⊆ T) : scan x S a ⊆ scan x T b := by
  induction h generalizing S T with
  | slnil => exact hs
  | cons e h ih => exact ih (hs.trans (inflation x T e))
  | cons_cons e h ih => exact ih (mono x hs e)

theorem scan_inflation (x : Arc n → Bool) (S : Finset (Fin n)) (a : List (Arc n)) :
    S ⊆ scan x S a := scan_sublist x (List.nil_sublist a) (by rfl)

theorem scan_sound (x : Arc n → Bool) (s : Fin n) (a : List (Arc n)) {S : Finset (Fin n)}
    (hs : ∀ v ∈ S, Relation.ReflTransGen (edge x) s v) :
    ∀ v ∈ scan x S a, Relation.ReflTransGen (edge x) s v := by
  induction a generalizing S with
  | nil => exact hs
  | cons e a ih =>
    apply ih
    by_cases p : x e = false ∧ e.val.1 ∈ S
    · rw [step_eq,if_pos p]
      simp only [Finset.mem_insert]
      intro v hv
      rcases hv with rfl|h
      · exact (hs _ p.2).tail ⟨e,rfl,p.1⟩
      · exact hs _ h
    · simpa [step_eq,p] using hs

def prune (x : Arc n → Bool) : List (Arc n) → Finset (Fin n) → List (Arc n)
  | [], _ => []
  | e::es, S => if x e = false ∧ e.val.1 ∈ S ∧ e.val.2 ∉ S then
      e :: prune x es (insert e.val.2 S)
    else prune x es S

theorem prune_spec (x : Arc n → Bool) (es : List (Arc n)) (S : Finset (Fin n)) :
    (prune x es S).Sublist es ∧ (prune x es S).Nodup ∧
    (∀ e ∈ prune x es S, e.val.2 ∉ S) ∧ scan x S (prune x es S) = scan x S es := by
  induction es generalizing S with
  | nil => simp [prune,scan]
  | cons e es ih =>
    rw [prune]
    split_ifs with p
    · obtain ⟨sub,nd,ex,eq⟩ := ih (insert e.val.2 S)
      have hmem : e ∉ prune x es (insert e.val.2 S) :=
        fun he => (ex _ he) (Finset.mem_insert_self _ _)
      refine ⟨sub.cons_cons _, .cons hmem nd, ?_, ?_⟩
      · intro z hz; rcases List.mem_cons.mp hz with rfl|h
        · exact p.2.2
        · exact fun hS => (ex _ h) (Finset.mem_insert_of_mem hS)
      · simpa [scan,step_eq,p.1,p.2.1] using eq
    · obtain ⟨sub,nd,ex,eq⟩ := ih S
      refine ⟨sub.cons _, nd, ex, ?_⟩
      have same : step x S e = S := by
        by_cases q : x e = false ∧ e.val.1 ∈ S
        · have he : e.val.2 ∈ S := by by_contra mem; exact p ⟨q.1,q.2,mem⟩
          simp [step_eq,q,Finset.insert_eq_of_mem he]
        · simp [step_eq,q]
      simpa [scan,same] using eq

end Scan3261

namespace Scan3261

variable {n : Nat} (x : Arc n → Bool)

private theorem path_scan {j : Nat} (p : Fin (j+1) → Fin n)
    (adj : ∀ t : Fin j, edge x (p t.castSucc) (p t.succ)) :
    ∃ q : List (Arc n), q.length ≤ j ∧ p (Fin.last j) ∈ scan x {p 0} q := by
  induction j with
  | zero =>
    exact ⟨[], by simp, by simp [scan,Fin.last_zero]⟩
  | succ j ih =>
    let p' : Fin (j+1) → Fin n := fun t => p t.castSucc
    obtain ⟨q,sz,hq⟩ := ih p' (fun t => adj t.castSucc)
    obtain ⟨e,he,hx⟩ := adj (Fin.last j)
    refine ⟨q ++ [e], ?_, ?_⟩
    · simp; omega
    · have ha : e.val.1 ∈ scan x {p 0} q := by
        simpa [he,p'] using hq
      have hb : e.val.2 = p (Fin.last (j+1)) := by rw [he]; rfl
      change p (Fin.last (j+1)) ∈ (q ++ [e]).foldl (step x) {p 0}
      rw [List.foldl_append]; change _ ∈ step x (scan x {p 0} q) e
      rw [step_eq,if_pos ⟨hx,ha⟩,← hb]
      exact Finset.mem_insert_self _ _

private theorem sum_length_le {h : Nat} (qs : List (List (Arc n)))
    (hbound : ∀ q ∈ qs, q.length ≤ h) : qs.flatten.length ≤ qs.length * h := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have hq := hbound q List.mem_cons_self
    have hqs := ih (fun l hl => hbound l (List.mem_cons_of_mem _ hl))
    simp only [List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem sparse_trace {r h : Nat} (s : Fin n) (pin : Fin r → Fin n) (short : ∀ i,
    ∃ j : Nat, j ≤ h ∧ ∃ p : Fin (j+1) → Fin n, p 0 = s ∧ p (Fin.last j) = pin i ∧
    ∀ t : Fin j, edge x (p t.castSucc) (p t.succ)) :
    ∃ w : List (Arc n), w.length ≤ r*h ∧ w.Nodup ∧
      ∀ order : List (Arc n), w.Sublist order → ∀ i, pin i ∈ scan x {s} order := by
  classical
  have separate : ∀ i, ∃ q : List (Arc n), q.length ≤ h ∧ pin i ∈ scan x {s} q := by
    intro i
    obtain ⟨j,b,p,ps,pt,adj⟩ := short i
    obtain ⟨q,sz,hq⟩ := path_scan x p adj
    exact ⟨q,sz.trans b, by simpa [ps,pt] using hq⟩
  choose q sz reach using separate
  let qs := List.ofFn q
  let full := qs.flatten
  obtain ⟨sub,nd,_,eq⟩ := prune_spec x full {s}
  have bound : full.length ≤ r*h := by
    unfold full
    have hb : ∀ z ∈ qs, z.length ≤ h := by
      intro z hz; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz; exact sz i
    simpa [qs] using sum_length_le qs hb
  refine ⟨prune x full {s}, sub.length_le.trans bound, nd, ?_⟩
  intro order inclusion i
  apply scan_sublist x inclusion (by rfl)
  rw [eq]
  apply scan_sublist x (List.sublist_flatten_of_mem (List.mem_ofFn.mpr ⟨i,rfl⟩)) (by rfl)
  exact reach i

end Scan3261

namespace Scan3261
open Finset
open scoped Classical

theorem decoder {B T : Nat} (found : Fin B → Prop) (actual short : Prop)
    (sound : ∀ z, found z → actual) (freq : short → B ≤ 2*T*((Finset.univ : Finset (Fin B)).filter found).card)
    (promise : actual → short) :
    let D := 2^(4+Nat.log2 T)
    (D+2)*(B*D) ≤ 2*D*((Finset.univ : Finset (Fin B × Fin D)).filter
     (fun z => (decide (found z.1) || decide (z.2.val < D/2-1)) = decide actual)).card := by
  classical
  let d := 2^(Nat.log2 T)
  let D := 2^(4+Nat.log2 T)
  change (D+2)*(B*D) ≤ 2*D*_
  have hd : D = 16*d := by simp [D,d,pow_add]
  have dp : 0 < d := by dsimp [d]; positivity
  have ht : T < 2*d := by simpa [d,pow_succ,Nat.mul_comm] using Nat.lt_log2_self (n:=T)
  let lo := D/2-1
  have hlo : lo+1 = 8*d := by dsimp [lo]; omega
  have hbound : lo ≤ D := by omega
  let good := (Finset.univ : Finset (Fin B)).filter found
  let bad := (Finset.univ : Finset (Fin B)).filter (fun z => ¬ found z)
  let low := (Finset.univ : Finset (Fin D)).filter (fun z => z.val < lo)
  let high := (Finset.univ : Finset (Fin D)).filter (fun z => ¬ z.val < lo)
  have partition : good.card + bad.card = B := by
    simpa [good,bad] using Finset.card_filter_add_card_filter_not (s:=Finset.univ) (p:=found)
  have hlow : low.card = lo := by simpa [low,Nat.min_eq_right hbound] using Fin.card_filter_val_lt (n:=D) (m:=lo)
  have hhigh : high.card + lo = D := by
    rw [← hlow, Nat.add_comm]
    simpa [low,high] using Finset.card_filter_add_card_filter_not (s:=Finset.univ) (p:=fun z : Fin D => z.val < lo)
  by_cases h : actual
  · have same : ((Finset.univ : Finset (Fin B × Fin D)).filter
      (fun z => (decide (found z.1) || decide (z.2.val < D/2-1)) = decide actual)) =
        (good ×ˢ Finset.univ) ∪ (bad ×ˢ low) := by
      ext z; simp [good,bad,low,lo,h]; tauto
    have dis : Disjoint (good ×ˢ (Finset.univ : Finset (Fin D))) (bad ×ˢ low) := by
      rw [Finset.disjoint_left]; intro z hz hb
      exact (Finset.mem_filter.mp (Finset.mem_product.mp hb).1).2 ((Finset.mem_filter.mp (Finset.mem_product.mp hz).1).2)
    rw [same,Finset.card_union_of_disjoint dis,Finset.card_product,Finset.card_product,Finset.card_univ,Fintype.card_fin,hlow]
    have hb := freq (promise h)
    change B ≤ 2*T*good.card at hb
    have hh : 2*B ≤ good.card*(8*d+1) := by
      nlinarith [Nat.mul_le_mul_right good.card (show 4*T ≤ 8*d+1 by omega)]
    have hs : B*(8*d+1) ≤ good.card*D+bad.card*lo := by
      nlinarith [congrArg (fun t : Nat => t*lo) partition,congrArg (fun t : Nat => t*B) hlo,congrArg (fun t : Nat => t*good.card) hlo,congrArg (fun t : Nat => t*good.card) hd]
    nlinarith [Nat.mul_le_mul_right (2*D) hs,congrArg (fun t : Nat => t*B*D) hd]
  · have none : ∀ z, ¬ found z := fun z hz => h (sound z hz)
    have same : ((Finset.univ : Finset (Fin B × Fin D)).filter
      (fun z => (decide (found z.1) || decide (z.2.val < D/2-1)) = decide actual)) =
        Finset.univ ×ˢ high := by ext z; simp [high,lo,none,h]
    rw [same,Finset.card_product,Finset.card_univ,Fintype.card_fin]
    have cnt : high.card = 8*d+1 := by omega
    rw [cnt,hd]; ring_nf; exact le_rfl

end Scan3261

namespace Scan3261
open scoped Classical

def Catalogue (n L : Nat) : Prop :=
  ∃ (bits : Nat) (order : Fin (2^bits) → List (Arc n)),
    2^bits ≤ 64*L.factorial*(L+1)*(1+Nat.log2 (n+1)) ∧
    (∀ z, (order z).Nodup ∧ ∀ e, e ∈ order z) ∧
    ∀ w : List (Arc n), w.Nodup → w.length ≤ L →
       2^bits ≤ 2*L.factorial*((Finset.univ : Finset (Fin (2^bits))).filter
          (fun z => w.Sublist (order z))).card

theorem of_catalogue (supply : ∀ n L, 3 ≤ n → 0 < L → Catalogue n L) : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n h r : Nat), 3 ≤ n → 0 < h → 0 < r →
  let V := Fin n
  let E := {e : V × V // e.1 ≠ e.2}
  let edge := fun (x : E → Bool) (a b : V) => ∃ e : E, e.val = (a,b) ∧ x e = false
  let visit := fun (order : List E) (x : E → Bool) (s : V) =>
    order.foldl (fun (seen : Finset V) e =>
      if x e = false ∧ e.val.1 ∈ seen then insert e.val.2 seen else seen) {s}
  let valid := fun (order : List E) => order.Nodup ∧ ∀ e : E, e ∈ order
  let L := r*h
  let T := L.factorial
  let D := 2^(4+Nat.log2 T)
  ∃ (bits : Nat) (order : Fin (2^bits) → List E),
    2^bits ≤ 64*T*(L+1)*(1+Nat.log2 (n+1)) ∧ (∀ z, valid (order z)) ∧
    ∀ (x : E → Bool) (s : V) (pin : Fin r → V),
      let actual := ∀ i, Relation.ReflTransGen (edge x) s (pin i)
      let short := ∀ i, ∃ j : Nat, j ≤ h ∧ ∃ path : Fin (j+1) → V,
        path 0 = s ∧ path (Fin.last j) = pin i ∧
        ∀ v : Fin j, edge x (path v.castSucc) (path v.succ)
      let found := fun z => ∀ i, pin i ∈ visit (order z) x s
      (∀ z, found z → actual) ∧
      (short → 2^bits ≤ 2*T*((Finset.univ : Finset (Fin (2^bits))).filter found).card) ∧
      ((actual → short) →
        (D+2)*(2^bits*D) ≤ 2*D*((Finset.univ : Finset (Fin (2^bits) × Fin D)).filter
          (fun z => (decide (found z.1) || decide (z.2.val < D/2-1)) = decide actual)).card)) := by
  classical
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro n h r hn hh hr
  obtain ⟨bits,ord,size,valid,cover⟩ := supply n (r*h) hn (Nat.mul_pos hr hh)
  refine ⟨bits,ord,size,valid,?_⟩
  intro x s pin
  let actual := ∀ i, Relation.ReflTransGen (edge x) s (pin i)
  let short := ∀ i, ∃ j : Nat, j ≤ h ∧ ∃ p : Fin (j+1) → Fin n,
    p 0 = s ∧ p (Fin.last j) = pin i ∧ ∀ v : Fin j, edge x (p v.castSucc) (p v.succ)
  let found := fun z => ∀ i, pin i ∈ scan x {s} (ord z)
  have sound : ∀ z, found z → actual := by
    intro z hz i
    apply scan_sound x s (ord z) _ _ (hz i)
    intro v hv; simp only [Finset.mem_singleton] at hv; subst v; exact .refl
  have freq : short → 2^bits ≤ 2*(r*h).factorial*((Finset.univ : Finset (Fin (2^bits))).filter found).card := by
    intro hs
    obtain ⟨w,sz,nd,accept⟩ := sparse_trace x s pin hs
    apply (cover w nd sz).trans
    apply Nat.mul_le_mul_left
    apply Finset.card_le_card
    intro z hz
    have hz' : w.Sublist (ord z) := by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact accept (ord z) hz' 
  refine ⟨sound,?_,?_⟩
  · intro hs
    convert freq hs using 0 <;> first | rfl | (congr! 14 <;> first | rfl | apply Subsingleton.elim)
  · intro promise
    have decoded := decoder (T:=(r*h).factorial) found actual short sound (by convert freq using 0 <;> congr! 12) promise
    convert decoded using 0 <;> first | rfl | (congr! 16 <;> first | rfl | apply Subsingleton.elim)

end Scan3261

namespace Scan3261
open scoped BigOperators Classical
variable {Q A : Type*} [Fintype Q] [Fintype A] [Nonempty A]
variable (R : Q → A → Prop)

def weight (l : List A) (q : Q) : ℝ := (1/2 : ℝ)^(l.countP (fun a => decide (R q a)))
def pot (l : List A) : ℝ := ∑ q : Q, weight R l q
def coveredWeight (l : List A) (a : A) : ℝ := ∑ q : Q, if R q a then weight R l q else 0

theorem next_pot (l : List A) (a : A) : pot R (a::l) = pot R l - coveredWeight R l a / 2 := by
  unfold pot coveredWeight
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro q _
  by_cases hz : R q a <;> simp [weight,List.countP_cons,hz,pow_succ] <;> ring

theorem covered_round {T : Nat} (density : ∀ q, Fintype.card A ≤ T*((Finset.univ : Finset A).filter (R q)).card)
    (l : List A) : ∃ a, pot R l ≤ (T:ℝ)*coveredWeight R l a := by
  by_contra! bad
  have tot := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty : (Finset.univ : Finset A).Nonempty) (fun a _ => bad a)
  have key : (∑ a : A, coveredWeight R l a) =
      ∑ q : Q, (((Finset.univ : Finset A).filter (R q)).card : ℝ)*weight R l q := by
    unfold coveredWeight
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q _
    rw [← Finset.sum_filter]
    simp
  have ge : (Fintype.card A : ℝ)*pot R l ≤ (T:ℝ)*(∑ a : A, coveredWeight R l a) := by
    rw [key,pot,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q _
    have h : (Fintype.card A : ℝ) ≤ (T:ℝ)*((Finset.univ.filter (R q)).card:ℝ) := by exact_mod_cast density q
    have nn : 0 ≤ weight R l q := by unfold weight; positivity
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right h nn
  rw [← Finset.mul_sum] at tot
  simp at tot
  linarith

theorem potential_list {T : Nat} (hT : 0 < T) (density : ∀ q,
    Fintype.card A ≤ T*((Finset.univ : Finset A).filter (R q)).card) (b : Nat) :
    ∃ li : List A, li.length = b ∧
      pot R li ≤ (Fintype.card Q : ℝ) * (1-1/(2*(T:ℝ)))^b := by
  induction b with
  | zero => exact ⟨[],rfl,by simp [pot,weight]⟩
  | succ k ih =>
    obtain ⟨l,len,sm⟩ := ih
    obtain ⟨a,best⟩ := covered_round R density l
    refine ⟨a::l,by simp [len],?_⟩
    rw [next_pot, pow_succ]
    have ht : (1:ℝ) ≤ T := by exact_mod_cast hT
    have frac : 0 ≤ 1-1/(2*(T:ℝ)) := by
      have : 1/(2*(T:ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      linarith
    have ch : pot R l - coveredWeight R l a / 2 ≤ pot R l*(1-1/(2*(T:ℝ))) := by
      field_simp
      nlinarith
    apply ch.trans
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right sm frac

end Scan3261

namespace Scan3261
open scoped BigOperators Classical

private theorem pow_decay (T : Nat) (hT : 0 < T) :
    (1-1/(2*(T:ℝ)))^(2*T) < 2/5 := by
  have hr : (1:ℝ) ≤ T := by exact_mod_cast hT
  have nn : 0 ≤ 1-1/(2*(T:ℝ)) := by
    have : 1/(2*(T:ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith
  have he := pow_le_pow_left₀ nn (Real.one_sub_le_exp_neg (1/(2*(T:ℝ)))) (2*T)
  rw [← Real.exp_nat_mul] at he
  have ha : ((2*T:Nat):ℝ)*(-(1/(2*(T:ℝ)))) = -1 := by push_cast; field_simp
  rw [ha,Real.exp_neg] at he
  apply he.trans_lt
  have he1 := Real.exp_one_gt_d9
  rw [inv_eq_one_div]
  apply (div_lt_iff₀ (Real.exp_pos 1)).mpr
  linarith


private theorem pow2_vs_five {q b : Nat} (h : 4*q ≤ b) : (2:ℝ)^q ≤ (5/4:ℝ)^b := by
  calc
    _ ≤ ((5/4:ℝ)^4)^q := pow_le_pow_left₀ (by norm_num) (by norm_num) q
    _ = (5/4:ℝ)^(4*q) := by rw [pow_mul]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) h

theorem all_hit {Q A : Type*} [Fintype Q] [Fintype A] [Nonempty A]
    (R : Q → A → Prop) {T k b : Nat}
    (hT : 0 < T) (hb : 0 < b) (hk : Fintype.card Q ≤ 2^k)
    (hb' : 8*T*k ≤ b) (dense : ∀ q, Fintype.card A ≤ T*((Finset.univ : Finset A).filter (R q)).card) :
    ∃ l : List A, l.length = b ∧ ∀ q, b ≤ 2*T*l.countP (fun a => decide (R q a)) := by
  obtain ⟨l,len,hp⟩ := potential_list R hT dense b
  refine ⟨l,len,?_⟩
  intro q
  by_contra! small
  let c := l.countP (fun a => decide (R q a))
  let d : ℝ := 1-1/(2*(T:ℝ))
  have ht : (1:ℝ) ≤ T := by exact_mod_cast hT
  have dn : 0 ≤ d := by
    dsimp [d]; have : 1/(2*(T:ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith
  have weight_bound : (1/2:ℝ)^c ≤ (Fintype.card Q : ℝ)*d^b := by
    apply le_trans _ hp
    apply Finset.single_le_sum (fun i _ => (show 0 ≤ weight R l i by unfold weight; positivity)) (Finset.mem_univ q)
  have hpowers := pow_le_pow_left₀ (by positivity) weight_bound (2*T)
  have hs : (1/2:ℝ)^b < ((1/2:ℝ)^c)^(2*T) := by
    rw [← pow_mul]; apply pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num); simpa [c, Nat.mul_comm] using small
  have bound : ((Fintype.card Q:ℝ))^(2*T) ≤ (5/4:ℝ)^b := by
    have cast : (Fintype.card Q:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast hk
    apply (pow_le_pow_left₀ (by positivity) cast (2*T)).trans
    rw [← pow_mul]
    apply pow2_vs_five
    simpa only [Nat.mul_assoc, Nat.mul_comm,Nat.mul_left_comm] using hb'
  have strict : (d^(2*T))^b < (2/5:ℝ)^b := by
    exact pow_lt_pow_left₀ (pow_decay T hT) (pow_nonneg dn _) hb.ne'
  have swapPow : (d^b)^(2*T) = (d^(2*T))^b := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm b (2*T)]
  rw [mul_pow, swapPow] at hpowers
  have hlt := (mul_le_mul_of_nonneg_right bound (pow_nonneg (pow_nonneg dn _) _)).trans_lt
    (mul_lt_mul_of_pos_left strict (by positivity : 0 < (5/4:ℝ)^b))
  rw [← mul_pow] at hlt
  norm_num at hlt
  linarith

end Scan3261

namespace Scan3261
open scoped Classical
variable {α : Type*} [DecidableEq α]

def extensions (w b : List α) : Finset (List α) := b.permutations.toFinset.filter w.Sublist

theorem mem_extensions {w b o : List α} : o ∈ extensions w b ↔ o.Perm b ∧ w.Sublist o := by
  simp [extensions,List.mem_permutations]

private theorem remove_inserted {x : α} {o : List α} (hx : x ∉ o) (i : Nat) (bound : i ≤ o.length) :
    (o.insertIdx i x).erase x = o := by
  induction i generalizing o with
  | zero => simp
  | succ i ih =>
    cases o with
    | nil => simp at bound
    | cons y ys =>
      have neq : y ≠ x := by intro h; subst y; exact hx List.mem_cons_self
      have rest := ih (o:=ys) (fun h => hx (List.mem_cons_of_mem _ h)) (by simpa using bound)
      simp [List.insertIdx_succ_cons,neq,Ne.symm neq,rest]

theorem insert_many {w b : List α} {x : α} (hx : x ∉ b) :
    (extensions w b).card * (b.length+1) ≤ (extensions w (x::b)).card := by
  let f : (extensions w b) × Fin (b.length+1) → extensions w (x::b) := fun z =>
    ⟨z.1.val.insertIdx z.2.val x, by
      obtain ⟨perm,sub⟩ := mem_extensions.mp z.1.property
      have bd : z.2.val ≤ z.1.val.length := by rw [perm.length_eq]; omega
      exact mem_extensions.mpr ⟨(List.perm_insertIdx _ _ bd).trans (perm.cons _),sub.trans (List.sublist_insertIdx ..)⟩⟩
  have hf : Function.Injective f := by
    rintro ⟨⟨a,ha⟩,i⟩ ⟨⟨b',hb⟩,j⟩ h
    have eq : a.insertIdx i.val x = b'.insertIdx j.val x := congrArg Subtype.val h
    have pa := (mem_extensions.mp ha).1
    have pb := (mem_extensions.mp hb).1
    have ia : i.val ≤ a.length := by rw [pa.length_eq]; omega
    have jb : j.val ≤ b'.length := by rw [pb.length_eq]; omega
    have na : x ∉ a := fun h => hx (pa.mem_iff.mp h)
    have nb : x ∉ b' := fun h => hx (pb.mem_iff.mp h)
    have ab : a = b' := by simpa only [remove_inserted na _ ia,remove_inserted nb _ jb] using congrArg (fun t : List α => t.erase x) eq
    subst b'
    have ij := List.injOn_insertIdx_index_of_notMem a x na ia jb eq
    have he : i = j := Fin.ext ij
    subst j
    rfl
  simpa [Fintype.card_prod] using Fintype.card_le_of_injective f hf

theorem density_core (w tail : List α) (nd : (tail++w).Nodup) :
    (tail++w).length.factorial ≤ w.length.factorial*(extensions w (tail++w)).card := by
  induction tail with
  | nil =>
    have h : w ∈ extensions w w := mem_extensions.mpr ⟨.refl _,.refl _⟩
    have c : 1 ≤ (extensions w w).card := Finset.card_pos.mpr ⟨_,h⟩
    simpa using Nat.mul_le_mul_left w.length.factorial c
  | cons x t ih =>
    have ns : x ∉ t++w := List.nodup_cons.mp nd |>.1
    have prev :=  ih (List.nodup_cons.mp nd |>.2)
    have larger :=  insert_many (w:=w) ns
    simp only [List.cons_append,List.length_cons,Nat.factorial_succ]
    calc
      _ ≤ (List.length (t++w)+1) * (w.length.factorial * (extensions w (t++w)).card) := Nat.mul_le_mul_left _ prev
      _ = w.length.factorial *((extensions w (t++w)).card*((t++w).length+1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ larger

variable [Fintype α]
def fullOrders (α : Type*) [DecidableEq α] [Fintype α] : Finset (List α) :=
  ((Finset.univ : Finset α).toList).permutations.toFinset

theorem valid_order (o : fullOrders α) : o.val.Nodup ∧ ∀ a, a ∈ o.val := by
  have perm : o.val.Perm (Finset.univ : Finset α).toList := List.mem_permutations.mp (List.mem_toFinset.mp o.property)
  exact ⟨perm.nodup_iff.mpr (Finset.nodup_toList _), fun a => perm.mem_iff.mpr (by simp)⟩

theorem uniform_density (w : List α) (nw : w.Nodup) :
    Fintype.card (fullOrders α) ≤ w.length.factorial*
      ((Finset.univ : Finset (fullOrders α)).filter (fun o => w.Sublist o.val)).card := by
  classical
  let u : List α := Finset.univ.toList
  let t := u.filter (fun a => decide (a ∉ w))
  have nu : u.Nodup := Finset.nodup_toList _
  have nd : (t++w).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨nu.filter _,nw,?_⟩
    intro a ha b hb same
    subst b
    exact (of_decide_eq_true (List.mem_filter.mp ha).2) hb
  have perm : (t++w).Perm u := by
    apply (List.perm_ext_iff_of_nodup nd nu).mpr
    intro a; simp [u,t]; tauto
  have card : Fintype.card (fullOrders α) = u.length.factorial := by
    rw [Fintype.card_coe]
    exact (List.toFinset_card_of_nodup (List.nodup_permutations u nu)).trans (List.length_permutations u)
  let f : extensions w (t++w) → (Finset.univ : Finset (fullOrders α)).filter (fun o => w.Sublist o.val) :=
    fun z => ⟨⟨z.val, List.mem_toFinset.mpr (List.mem_permutations.mpr ((mem_extensions.mp z.property).1.trans perm))⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem_extensions.mp z.property).2⟩⟩
  have inj : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    exact congrArg (fun z => z.val.val) h
  have capac := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_coe] at capac
  have res := density_core w t nd
  rw [perm.length_eq] at res
  rw [card]; exact res.trans (Nat.mul_le_mul_left _ capac)

end Scan3261

namespace Scan3261
open scoped Classical
private def decodeWord {α : Type*} [DecidableEq α] {L : Nat} (a : Fin (L+1) → Option α) : List α :=
  let w := (List.ofFn a).filterMap id
  if w.Nodup ∧ w.length ≤ L then w else []
private theorem word_ok {α : Type*} [DecidableEq α] {L : Nat} (a : Fin (L+1) → Option α) :
    (decodeWord a).Nodup ∧ (decodeWord a).length ≤ L := by
  simp only [decodeWord]
  split_ifs with h
  · exact h
  · simp
private theorem encode_word {α : Type*} [DecidableEq α] {L : Nat} (w : List α) (hn : w.Nodup) (hs : w.length ≤ L) :
    ∃ a : Fin (L+1) → Option α, decodeWord a = w := by
  let pad := w.map some ++ List.replicate (L+1-w.length) none
  have len : pad.length = L+1 := by simp [pad]; omega
  let a : Fin (L+1) → Option α := fun i => pad[i.val]'(by rw [len]; exact i.isLt)
  have eq : List.ofFn a = pad := by
    apply List.ext_getElem
    · simpa using len.symm
    · intros; rw [List.getElem_ofFn]
  refine ⟨a,?_⟩
  rw [decodeWord,eq]
  have clean : pad.filterMap id = w := by
    unfold pad; simp
  change (if (pad.filterMap id).Nodup ∧ (pad.filterMap id).length ≤ L then pad.filterMap id else []) = w
  rw [clean,if_pos ⟨hn,hs⟩]

theorem catalogue_exists (n L : Nat) (hn : 3 ≤ n) (hL : 0 < L) : Catalogue n L := by
  classical
  let E := Arc n
  let A := fullOrders E
  let Q := Fin (L+1) → Option E
  have choice : (fullOrders E).Nonempty := by
    exact ⟨(Finset.univ : Finset E).toList,List.mem_toFinset.mpr (List.mem_permutations.mpr (.refl _))⟩
  letI : Nonempty (fullOrders E) := choice.to_subtype
  let R := fun (q : Q) (a : fullOrders E) => (decodeWord q).Sublist a.val
  let k := 2*(L+1)*(1+Nat.log2 (n+1))
  let target := 8*L.factorial*k
  let bits := Nat.log2 target+1
  have kt : 0 < k := by dsimp [k]; positivity
  have ft := Nat.factorial_pos L
  have tp : 0 < target := by dsimp [target]; positivity
  have bgt : target < 2^bits := Nat.lt_log2_self
  have blt : 2^bits ≤ 2*target := by
    dsimp [bits]; rw [pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.log2_self_le tp.ne')
  have ce : Fintype.card E ≤ n*n := by
    have le := Fintype.card_le_of_injective (Subtype.val : E → Fin n × Fin n) Subtype.val_injective
    rw [Fintype.card_prod,Fintype.card_fin] at le
    exact le
  have cnt : Fintype.card Q ≤ 2^k := by
    change Fintype.card (Fin (L+1) → Option E) ≤ 2^k
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_option]
    have hbase : Fintype.card E+1 ≤ (n+1)^2 := by nlinarith
    have hnext : n+1 ≤ 2^(1+Nat.log2 (n+1)) := by simpa [Nat.add_comm] using (Nat.lt_log2_self (n:=n+1)).le
    calc
      _ ≤ ((n+1)^2)^(L+1) := Nat.pow_le_pow_left hbase _
      _ ≤ ((2^(1+Nat.log2 (n+1)))^2)^(L+1) := Nat.pow_le_pow_left (Nat.pow_le_pow_left hnext _) _
      _ = _ := by simp only [← pow_mul]; congr 1; dsimp [k]; ring
  have dense : ∀ q : Q, Fintype.card (fullOrders E) ≤ L.factorial*((Finset.univ : Finset (fullOrders E)).filter (R q)).card := by
    intro q
    obtain ⟨nd,sz⟩ := word_ok q
    exact (uniform_density _ nd).trans (Nat.mul_le_mul_right _ (Nat.factorial_le sz))
  obtain ⟨li,len,hit⟩ := all_hit R ft (pow_pos (by decide : 0 < 2) bits) cnt bgt.le (by convert dense using 0 <;> congr! 10)
  let get : Fin (2^bits) → fullOrders E := fun i => li[i.val]'(by rw [len]; exact i.isLt)
  have geteq : List.ofFn get = li := by
    apply List.ext_getElem
    · simpa using len.symm
    · intros; rw [List.getElem_ofFn]
  refine ⟨bits,fun z => (get z).val,?_,fun z => valid_order (get z),?_⟩
  · apply blt.trans
    calc
      2*target = 32*L.factorial*(L+1)*(1+Nat.log2 (n+1)) := by dsimp [target,k]; ring
      _ ≤ _ := by gcongr <;> decide
  · intro w nd sz
    obtain ⟨q,hq⟩ := encode_word w nd sz
    have hitq := hit q
    rw [← geteq,List.countP_ofFn] at hitq
    simpa only [R,hq,decide_eq_true_eq] using hitq

end Scan3261

end
end PEqualNP.Outside.L_lib_3261_aux

theorem PEqualNP.Outside.L_lib_3261 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n h r : Nat), 3 ≤ n → 0 < h → 0 < r →
  let V := Fin n
  let E := {e : V × V // e.1 ≠ e.2}
  let edge := fun (x : E → Bool) (a b : V) => ∃ e : E, e.val = (a,b) ∧ x e = false
  let visit := fun (order : List E) (x : E → Bool) (s : V) =>
    order.foldl (fun (seen : Finset V) e =>
      if x e = false ∧ e.val.1 ∈ seen then insert e.val.2 seen else seen) {s}
  let valid := fun (order : List E) => order.Nodup ∧ ∀ e : E, e ∈ order
  let L := r*h
  let T := L.factorial
  let D := 2^(4+Nat.log2 T)
  ∃ (bits : Nat) (order : Fin (2^bits) → List E),
    2^bits ≤ 64*T*(L+1)*(1+Nat.log2 (n+1)) ∧ (∀ z, valid (order z)) ∧
    ∀ (x : E → Bool) (s : V) (pin : Fin r → V),
      let actual := ∀ i, Relation.ReflTransGen (edge x) s (pin i)
      let short := ∀ i, ∃ j : Nat, j ≤ h ∧ ∃ path : Fin (j+1) → V,
        path 0 = s ∧ path (Fin.last j) = pin i ∧
        ∀ v : Fin j, edge x (path v.castSucc) (path v.succ)
      let found := fun z => ∀ i, pin i ∈ visit (order z) x s
      (∀ z, found z → actual) ∧
      (short → 2^bits ≤ 2*T*((Finset.univ : Finset (Fin (2^bits))).filter found).card) ∧
      ((actual → short) →
        (D+2)*(2^bits*D) ≤ 2*D*((Finset.univ : Finset (Fin (2^bits) × Fin D)).filter
          (fun z => (decide (found z.1) || decide (z.2.val < D/2-1)) = decide actual)).card)) := by
  exact PEqualNP.Outside.L_lib_3261_aux.Scan3261.of_catalogue PEqualNP.Outside.L_lib_3261_aux.Scan3261.catalogue_exists
