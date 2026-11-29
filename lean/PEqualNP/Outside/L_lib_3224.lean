import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3224

open scoped BigOperators
open Finset
namespace Counting3224

theorem ratio_lower {n b : Nat}
    (h : ∀ j, 2*j ≤ n → n.choose (2*j) ≤ b * (n-j).choose j) :
    5^n ≤ (n+1)*4^n*b := by
  have hb : 1 ≤ b := by simpa using h 0 (by omega)
  have ratio (j : Nat) (hj : j ≤ n) : n.choose j ≤ b * 4^j := by
    have e : (2:Nat)^(2*j) = 4^j := by rw [pow_mul]; rfl
    by_cases h2 : 2*j ≤ n
    · have p : 0 < (n-j).choose j := Nat.choose_pos (by omega)
      have id := Nat.choose_mul (n := n) (k := 2*j) (s := j) (by omega)
      rw [show 2*j-j = j by omega] at id
      have lhs : n.choose j * (n-j).choose j ≤
          (b * (2*j).choose j) * (n-j).choose j := by
        rw [← id]
        simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
          Nat.mul_le_mul_right ((2*j).choose j) (h j h2)
      exact (Nat.le_of_mul_le_mul_right lhs p).trans (Nat.mul_le_mul_left b
        ((Nat.choose_le_two_pow (2*j) j).trans_eq e))
    · calc
        n.choose j ≤ 2^n := Nat.choose_le_two_pow _ _
        _ ≤ 2^(2*j) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = 4^j := e
        _ ≤ b * 4^j := by simpa using Nat.mul_le_mul_right (4^j) hb
  have bin := add_pow (1:Nat) 4 n
  simp only [one_pow, one_mul] at bin
  calc
    5^n = ∑ j ∈ range (n+1), 4^(n-j)*n.choose j := bin
    _ ≤ ∑ _j ∈ range (n+1), 4^n*b := by
      refine sum_le_sum fun j hj => ?_
      have hle : j ≤ n := by simpa using mem_range.mp hj
      calc
        4^(n-j)*n.choose j ≤ 4^(n-j)*(b*4^j) := Nat.mul_le_mul_left _ (ratio j hle)
        _ = 4^(n-j+j)*b := by rw [pow_add]; ring
        _ = 4^n*b := by rw [Nat.sub_add_cancel hle]
    _ = (n+1)*4^n*b := by simp [Nat.mul_assoc]

theorem ratio_upper {n j : Nat} (h : 2*j ≤ n) :
    n.choose j * 4^n ≤ (n+1)*5^n*(2*j).choose j := by
  have hj : j ≤ n := by omega
  have bin := add_pow (1:Nat) 4 n
  simp only [one_pow, one_mul] at bin
  have term : 4^(n-j)*n.choose j ≤ 5^n := by
    rw [show (5:Nat)^n = ∑ k ∈ range (n+1), 4^(n-k)*n.choose k from bin]
    exact single_le_sum (f := fun k => 4^(n-k)*n.choose k) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  have central : 4^j ≤ (n+1)*(2*j).choose j :=
    (Nat.four_pow_le_two_mul_add_one_mul_centralBinom j).trans
      (Nat.mul_le_mul_right _ (by omega))
  calc
    n.choose j * 4^n = (4^(n-j)*n.choose j)*4^j := by
      rw [← Nat.sub_add_cancel hj, pow_add]; simp; ring
    _ ≤ 5^n*((n+1)*(2*j).choose j) := Nat.mul_le_mul term central
    _ = _ := by ring
end Counting3224

open scoped BigOperators
open Finset
namespace Covering3224
theorem finite_cover {α β : Type*} [Fintype α] [Fintype β] (R : α → β → Prop)
    (k a : Nat) (hb : ∀ b, Nat.card {x : α // ¬ R x b} ≤ a)
    (small : Fintype.card β * a^k < (Fintype.card α)^k) :
    ∃ f : Fin k → α, ∀ b : β, ∃ i, R (f i) b := by
  classical
  let bad (b : β) : Finset (Fin k → α) := univ.filter (fun f => ∀ i, ¬ R (f i) b)
  have bound (b : β) : (bad b).card ≤ a^k := by
    let e : ↥(bad b) ≃ (Fin k → {x : α // ¬ R x b}) :=
      { toFun := fun f i => ⟨f.1 i, (mem_filter.mp f.2).2 i⟩
        invFun := fun f => ⟨fun i => (f i).1, mem_filter.mpr ⟨mem_univ _, fun i => (f i).2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hc := Fintype.card_congr e
    simpa [Fintype.card_coe, Nat.card_eq_fintype_card] using
      (hc.le.trans (by simpa using Nat.pow_le_pow_left (by simpa [Nat.card_eq_fintype_card] using hb b) k) :
        Fintype.card ↥(bad b) ≤ a^k)
  by_contra! h
  have allBad : (univ.biUnion bad) = univ := by
    ext f
    simp only [mem_biUnion, mem_univ, true_and, iff_true]
    obtain ⟨b, hbad⟩ := h f
    exact ⟨b, mem_filter.mpr ⟨mem_univ _,hbad⟩⟩
  have le : (univ.biUnion bad).card ≤ Fintype.card β * a^k := calc
    _ ≤ ∑ b : β, (bad b).card := card_biUnion_le
    _ ≤ ∑ _b : β, a^k := sum_le_sum fun b _ => bound b
    _ = _ := by simp
  rw [allBad] at le
  have := (not_lt_of_ge (by simpa using le : (Fintype.card α)^k ≤ Fintype.card β * a^k)) small
  exact this

theorem first_two_terms (a d k : Nat) :
    a^(k+1)+(k+1)*d*a^k ≤ (a+d)^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      a^(k+1+1)+(k+1+1)*d*a^(k+1) ≤
          (a^(k+1)+(k+1)*d*a^k)*(a+d) := by
            simp only [pow_succ]; nlinarith [Nat.zero_le ((k+1)*d*d*a^k)]
      _ ≤ (a+d)^(k+1)*(a+d) := Nat.mul_le_mul_right _ ih
      _ = _ := (pow_succ _ _).symm

theorem half_block (a d k : Nat) (hd : a < k*d) (hk : 0 < k) (ha : 0 < a) :
    2*a^k < (a+d)^k := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have prod := Nat.mul_lt_mul_of_pos_right hd (pow_pos ha k)
  calc
    2 * a^(k+1) < a^(k+1)+(k+1)*d*a^k := by
      rw [pow_succ]; nlinarith
    _ ≤ _ := first_two_terms _ _ _

theorem exponential_cover {α β : Type*} [Fintype α] [Fintype β] (R : α → β → Prop)
    (n k a : Nat) (hn : 0 < n) (targets : Fintype.card β ≤ 2^n)
    (hb : ∀ b, Nat.card {x : α // ¬ R x b} ≤ a)
    (half : 2*a^k < (Fintype.card α)^k) :
    ∃ B : Finset α, B.card ≤ n*k ∧ ∀ b, ∃ x ∈ B, R x b := by
  classical
  have small : Fintype.card β * a^(n*k) < (Fintype.card α)^(n*k) := by
    calc
      _ ≤ 2^n * a^(n*k) := Nat.mul_le_mul_right _ targets
      _ = (2 * a^k)^n := by rw [mul_pow, ← pow_mul, Nat.mul_comm k n]
      _ < ((Fintype.card α)^k)^n := Nat.pow_lt_pow_left half (by omega)
      _ = _ := by rw [← pow_mul, Nat.mul_comm]
  obtain ⟨f,hf⟩ := finite_cover R (n*k) a hb small
  refine ⟨univ.image f, (card_image_le.trans (by simp)), ?_⟩
  intro b
  obtain ⟨i,hi⟩ := hf b
  exact ⟨f i, mem_image.mpr ⟨i, mem_univ _,rfl⟩, hi⟩

theorem order_rate_cover {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (R : α → β → Prop) (n : Nat) (hn : 0 < n) (targets : Fintype.card β ≤ 2^n)
    (rate : ∀ b : β, Fintype.card α * 4^n ≤ Nat.card {x : α // R x b} * ((n+1)*5^n)) :
    ∃ B : Finset α, 4^n * B.card ≤ 2*n*(n+1)*5^n ∧ ∀ b, ∃ x ∈ B, R x b := by
  classical
  let P := (n+1)*5^n
  let Q := 4^n
  let k := (2*P)/Q
  have qp : Q ≤ P := calc
    Q ≤ 5^n := Nat.pow_le_pow_left (by decide) n
    _ ≤ P := by simpa [P] using Nat.mul_le_mul_right (5^n) (show 1 ≤ n+1 by omega)
  have qpos : 0 < Q := pow_pos (by decide) _
  have kQ : k*Q ≤ 2*P := Nat.div_mul_le_self _ _
  have lower : P ≤ k*Q := by
    have de := Nat.mod_add_div (2*P) Q
    have lt := Nat.mod_lt (2*P) qpos
    change P ≤ (2*P / Q)*Q
    rw [Nat.mul_comm]; omega
  have kp : 0 < k := Nat.div_pos (by omega) qpos
  let bad (b : β) := Nat.card {x : α // ¬ R x b}
  let a := univ.sup bad
  obtain ⟨b, _, hmax⟩ := exists_mem_eq_sup univ univ_nonempty bad
  have ea : a = bad b := hmax
  let d := Nat.card {x : α // R x b}
  have total : a+d = Fintype.card α := by
    rw [ea]; simp [bad,d,Nat.card_eq_fintype_card,Fintype.card_subtype_compl,
      Nat.sub_add_cancel (Fintype.card_subtype_le _)]
  have hp : 0 < Fintype.card α := Fintype.card_pos
  have mk : Fintype.card α ≤ k*d := by
    refine Nat.le_of_mul_le_mul_right (c := Q) ?_ qpos
    calc
      Fintype.card α*Q ≤ d*P := rate b
      _ ≤ d*(k*Q) := Nat.mul_le_mul_left _ lower
      _ = _ := by ring
  have dp : 0 < d := by
    by_contra! he
    have : d = 0 := by omega
    simp [this] at mk <;> omega
  have half : 2*a^k < (Fintype.card α)^k := by
    by_cases az : a = 0
    · simpa [az, Nat.ne_of_gt kp] using (pow_pos hp k)
    · rw [← total]
      exact half_block _ _ _ (by omega) kp (by omega)
  obtain ⟨B,hB,cover⟩ := exponential_cover R n k a hn targets
    (fun x => le_sup (f := bad) (mem_univ x)) half
  refine ⟨B,?_,cover⟩
  calc
    4^n*B.card ≤ Q*(n*k) := Nat.mul_le_mul_left _ hB
    _ = n*(k*Q) := by ring
    _ ≤ n*(2*P) := Nat.mul_le_mul_left _ kQ
    _ = _ := by dsimp [P]; ring

end Covering3224

open Finset
namespace PathMatch3224

def starts : Nat → Nat → Finset (Finset Nat)
  | 0, 0 => {∅}
  | 0, _+1 => ∅
  | 1, 0 => {∅}
  | 1, _+1 => ∅
  | _+2, 0 => {∅}
  | n+2, j+1 => starts (n+1) (j+1) ∪ (starts n j).image (insert n)

theorem valid {n j : Nat} {s : Finset Nat} (hs : s ∈ starts n j) :
    s.card = j ∧ (∀ u ∈ s, u+1 < n) ∧ ∀ u ∈ s, u+1 ∉ s := by
  induction n using Nat.strong_induction_on generalizing j s with
  | ind n ih =>
    match n, j with
    | 0, 0 | 1, 0 | _+2, 0 =>
      simp [starts] at hs
      subst s
      simp
    | 0, _+1 | 1, _+1 => simp [starts] at hs
    | n+2, j+1 =>
      rw [starts, mem_union, mem_image] at hs
      rcases hs with old | ⟨t,ht,rfl⟩
      · obtain ⟨size,bound,sep⟩ := ih (n+1) (by omega) old
        exact ⟨size,fun u hu => by have := bound u hu; omega,sep⟩
      · obtain ⟨size,bound,sep⟩ := ih n (by omega) ht
        have absent : n ∉ t := fun h => by have := bound n h; omega
        refine ⟨by simp [absent,size], ?_, ?_⟩
        · intro u hu
          obtain h | hu := mem_insert.mp hu
          · omega
          · have := bound u hu; omega
        · intro u hu hv
          obtain h | hu := mem_insert.mp hu
          · subst u
            obtain h | h := mem_insert.mp hv
            · omega
            · have := bound _ h; omega
          · obtain h | h := mem_insert.mp hv
            · have := bound _ hu; omega
            · exact sep _ hu h

theorem card_starts (n j : Nat) : (starts n j).card = (n-j).choose j := by
  induction n using Nat.strong_induction_on generalizing j with
  | ind n ih =>
    match n, j with
    | 0, 0 | 1, 0 | _+2, 0 => simp [starts]
    | 0, j+1 => simp [starts]
    | 1, j+1 =>
      rw [starts, card_empty, Nat.sub_eq_zero_of_le (by omega)]; simp
    | n+2, j+1 =>
      have dis : Disjoint (starts (n+1) (j+1)) ((starts n j).image (insert n)) := by
        rw [disjoint_left]
        intro s hs hi
        obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
        have := (valid hs).2.1 n (mem_insert_self _ _); omega
      have inj : Set.InjOn (fun s : Finset Nat => insert n s) (↑(starts n j) : Set (Finset Nat)) := by
        intro s hs t ht heq
        have hsn : n ∉ s := fun hn => by have := (valid hs).2.1 n hn; omega
        have htn : n ∉ t := fun hn => by have := (valid ht).2.1 n hn; omega
        simpa [hsn,htn] using congrArg (fun a : Finset Nat => a.erase n) heq
      rw [starts,card_union_of_disjoint dis,card_image_of_injOn inj,ih (n+1) (by omega),ih n (by omega)]
      by_cases h : j ≤ n
      · rw [show n+2-(j+1) = (n-j)+1 by omega,show n+1-(j+1)=n-j by omega,Nat.choose_succ_succ]
        exact Nat.add_comm _ _
      · rw [Nat.choose_eq_zero_of_lt (show n+1-(j+1)<j+1 by omega),
          Nat.choose_eq_zero_of_lt (show n-j<j by omega),
          Nat.choose_eq_zero_of_lt (show n+2-(j+1)<j+1 by omega)]

theorem realize {n j : Nat} {s : Finset Nat}
    (size : s.card = j) (bound : ∀ u ∈ s, u+1 < n)
    (sep : ∀ u ∈ s, u+1 ∉ s) : s ∈ starts n j := by
  induction n using Nat.strong_induction_on generalizing j s with
  | ind n ih =>
    rcases j with _ | j
    · have e : s = ∅ := card_eq_zero.mp size
      subst s; cases n with
      | zero => simp [starts]
      | succ n => cases n <;> simp [starts]
    · match n with
      | 0 | 1 =>
        obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0 < s.card)
        have := bound u hu
        omega
      | n+2 =>
        rw [starts, mem_union, mem_image]
        by_cases hn : n ∈ s
        · right
          refine ⟨s.erase n, ih n (by omega) (by simp [card_erase_of_mem hn,size]) ?_ ?_, insert_erase hn⟩
          · intro u hu
            obtain ⟨ne,hu⟩ := mem_erase.mp hu
            have h := bound u hu
            have diff : u+1 ≠ n := fun eq => (sep u hu) (eq ▸ hn)
            omega
          · intro u hu hv
            exact sep u (mem_of_mem_erase hu) (mem_of_mem_erase hv)
        · left
          apply ih (n+1) (by omega) size _ sep
          intro u hu
          have := bound u hu
          have : u ≠ n := fun e => hn (e ▸ hu)
          omega

def endpoints (s : Finset Nat) := s ∪ s.image Nat.succ

theorem endpoints_card {s : Finset Nat} (sep : ∀ u ∈ s, u+1 ∉ s) :
    (endpoints s).card = 2*s.card := by
  have dis : Disjoint s (s.image Nat.succ) := by
    rw [disjoint_left]
    intro u hu hin
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hin
    exact sep _ hv hu
  rw [endpoints,card_union_of_disjoint dis,card_image_of_injective _ Nat.succ_injective]
  omega

theorem endpoints_injective {s t : Finset Nat} (hs : ∀ u ∈ s, u+1 ∉ s)
    (ht : ∀ u ∈ t, u+1 ∉ t) (eq : endpoints s = endpoints t) : s = t := by
  ext i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have same : i ∈ endpoints s ↔ i ∈ endpoints t := eq ▸ Iff.rfl
    constructor
    · intro hi
      obtain h | h := mem_union.mp (same.mp (mem_union_left _ hi))
      · exact h
      · obtain ⟨j,hj,hji⟩ := mem_image.mp h
        have hj' := (ih j (by omega)).mpr hj
        exact (hs j hj' (by simpa only [← hji] using hi)).elim
    · intro hi
      obtain h | h := mem_union.mp (same.mpr (mem_union_left _ hi))
      · exact h
      · obtain ⟨j,hj,hji⟩ := mem_image.mp h
        have hj' := (ih j (by omega)).mp hj
        exact (ht j hj' (by simpa only [← hji] using hi)).elim

theorem card_endpoint_sets (n j : Nat) :
    ((starts n j).image endpoints).card = (n-j).choose j := by
  rw [card_image_of_injOn,card_starts]
  intro s hs t ht he
  exact endpoints_injective (valid hs).2.2 (valid ht).2.2 he

theorem matching_starts {n : Nat} (G : SimpleGraph (Fin n)) (e : Equiv.Perm (Fin n))
    (mon : ∀ u v w, G.Adj u v → G.Adj u w → v = w)
    (adj : ∀ u v, G.Adj u v → (e u).val + 1 = (e v).val ∨ (e v).val + 1 = (e u).val) :
    ∃ t : Finset Nat, t ∈ starts n t.card ∧
      ∀ u, (∃ v, G.Adj u v) ↔ (e u).val ∈ endpoints t := by
  classical
  let t : Finset Nat := (univ.filter (fun u : Fin n =>
    ∃ v, G.Adj u v ∧ (e u).val+1=(e v).val)).image (fun u => (e u).val)
  have memt (i : Nat) : i ∈ t ↔ ∃ u v, G.Adj u v ∧ (e u).val = i ∧ i+1 = (e v).val := by
    simp only [t, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨u,⟨v,h,he⟩,rfl⟩
      exact ⟨u,v,h,rfl,he⟩
    · rintro ⟨u,v,h,rfl,he⟩
      exact ⟨u,⟨v,h,he⟩,rfl⟩
  have bounds : ∀ i ∈ t, i+1 < n := by
    intro i hi
    obtain ⟨_,v,_,_,eq⟩ := (memt i).mp hi
    exact eq ▸ (e v).isLt
  have separate : ∀ i ∈ t, i+1 ∉ t := by
    intro i hi hj
    obtain ⟨u,v,huv,hu,hv⟩ := (memt i).mp hi
    obtain ⟨a,b,hab,ha,hb⟩ := (memt (i+1)).mp hj
    have va : v = a := e.injective (Fin.ext (by omega))
    subst a
    have ub := mon v u b huv.symm hab
    subst b
    omega
  refine ⟨t,realize rfl bounds separate,?_⟩
  intro u
  constructor
  · rintro ⟨v,h⟩
    rcases adj u v h with first | last
    · exact mem_union_left _ ((memt _).mpr ⟨u,v,h,rfl,first⟩)
    · apply mem_union_right
      exact mem_image.mpr ⟨(e v).val,(memt _).mpr ⟨v,u,h.symm,rfl,last⟩,last⟩
  · intro he
    rcases mem_union.mp he with a | b
    · obtain ⟨v,w,h,hv,_⟩ := (memt _).mp a
      have vu := e.injective (Fin.ext hv)
      exact ⟨w,vu ▸ h⟩
    · obtain ⟨i,hi,ieq⟩ := mem_image.mp b
      obtain ⟨v,w,h,_,hw⟩ := (memt i).mp hi
      have wu : w = u := e.injective (Fin.ext (by omega))
      exact ⟨v,wu ▸ h.symm⟩

theorem orders_lower {n : Nat} (B : Finset (Equiv.Perm (Fin n)))
    (covers : ∀ S : Finset (Fin n), S.card % 2 = 0 →
      ∃ (G : SimpleGraph (Fin n)) (e : Equiv.Perm (Fin n)), e ∈ B ∧
        (∀ u v w, G.Adj u v → G.Adj u w → v = w) ∧
        (∀ u v, G.Adj u v → (e u).val + 1 = (e v).val ∨ (e v).val + 1 = (e u).val) ∧
        ∀ u, u ∈ S ↔ ∃ v, G.Adj u v) (j : Nat) :
    n.choose (2*j) ≤ B.card*(n-j).choose j := by
  classical
  let pull (e : Equiv.Perm (Fin n)) (t : Finset Nat) : Finset (Fin n) :=
    univ.filter (fun u => (e u).val ∈ endpoints t)
  let fam := fun e => (starts n j).image (pull e)
  have sub : (univ : Finset (Fin n)).powersetCard (2*j) ⊆ B.biUnion fam := by
    intro S hS
    have size := (mem_powersetCard.mp hS).2
    obtain ⟨G,e,he,mon,adj,supp⟩ := covers S (by omega)
    obtain ⟨t,ht,test⟩ := matching_starts G e mon adj
    have same (u : Fin n) := (supp u).trans (test u)
    have hi (i : Nat) (h : i ∈ endpoints t) : i < n := by
      rcases mem_union.mp h with ha | hb
      · have := (valid ht).2.1 i ha; omega
      · obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
        exact (valid ht).2.1 v hv
    have imageEq : S.image (fun u => (e u).val) = endpoints t := by
      ext i
      constructor
      · intro h
        obtain ⟨v,hv,rfl⟩ := mem_image.mp h
        exact (same v).mp hv
      · intro h
        let v : Fin n := ⟨i,hi i h⟩
        refine mem_image.mpr ⟨e.symm v,(same _).mpr ?_,?_⟩
        · simpa [v] using h
        · simp [v]
    have cnt := congrArg Finset.card imageEq
    rw [card_image_of_injective _ (fun a b ha => e.injective (Fin.ext ha)),
      endpoints_card (valid ht).2.2,size] at cnt
    have tj : t.card = j := by omega
    refine mem_biUnion.mpr ⟨e,he,mem_image.mpr ⟨t,tj ▸ ht,?_⟩⟩
    ext u
    simp only [pull,mem_filter,mem_univ,true_and]
    exact (same u).symm
  have bound (e : Equiv.Perm (Fin n)) : (fam e).card ≤ (n-j).choose j :=
    card_image_le.trans (card_starts n j).le
  calc
    n.choose (2*j) = ((univ : Finset (Fin n)).powersetCard (2*j)).card := by simp
    _ ≤ (B.biUnion fam).card := card_le_card sub
    _ ≤ ∑ e ∈ B, (fam e).card := card_biUnion_le
    _ ≤ ∑ _e ∈ B, (n-j).choose j := sum_le_sum fun e _ => bound e
    _ = _ := by simp

def bounded (n : Nat) (s : Finset Nat) : Finset (Fin n) :=
  univ.filter (fun i => i.val ∈ s)

theorem bounded_val {n : Nat} {s : Finset Nat} (h : ∀ i ∈ s, i < n) :
    (bounded n s).image Fin.val = s := by
  ext i
  constructor
  · intro hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp hv).2
  · intro hi
    exact mem_image.mpr ⟨⟨i,h i hi⟩, mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩

theorem endpoint_lt {n j : Nat} {t : Finset Nat} (ht : t ∈ starts n j)
    {i : Nat} (hi : i ∈ endpoints t) : i < n := by
  rcases mem_union.mp hi with h | h
  · have := (valid ht).2.1 i h; omega
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact (valid ht).2.1 a ha

def family (n j : Nat) := (starts n j).image (fun t => bounded n (endpoints t))

theorem family_card (n j : Nat) : (family n j).card = (n-j).choose j := by
  rw [family,card_image_of_injOn,card_starts]
  intro s hs t ht he
  apply endpoints_injective (valid hs).2.2 (valid ht).2.2
  have im := congrArg (fun A : Finset (Fin n) => A.image Fin.val) he
  change (bounded n (endpoints s)).image Fin.val = (bounded n (endpoints t)).image Fin.val at im
  rwa [bounded_val (fun _ => endpoint_lt hs),bounded_val (fun _ => endpoint_lt ht)] at im

theorem family_size {n j : Nat} {S : Finset (Fin n)} (h : S ∈ family n j) : S.card = 2*j := by
  obtain ⟨s,hs,rfl⟩ := mem_image.mp h
  have im := congrArg Finset.card (bounded_val (fun _ => endpoint_lt hs))
  rw [card_image_of_injective _ Fin.val_injective,endpoints_card (valid hs).2.2,(valid hs).1] at im
  exact im

def pathGraph {n : Nat} (e : Equiv.Perm (Fin n)) (s : Finset Nat) : SimpleGraph (Fin n) where
  Adj u v := ((e u).val ∈ s ∧ (e u).val+1=(e v).val) ∨
    ((e v).val ∈ s ∧ (e v).val+1=(e u).val)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by rcases h with h | h <;> omega⟩

theorem pathGraph_degree {n j : Nat} (e : Equiv.Perm (Fin n)) {s : Finset Nat}
    (hs : s ∈ starts n j) {u v w : Fin n} (a : (pathGraph e s).Adj u v)
    (b : (pathGraph e s).Adj u w) : v = w := by
  obtain ⟨_,_,sep⟩ := valid hs
  apply e.injective; apply Fin.ext
  rcases a with ⟨ha,ea⟩ | ⟨ha,ea⟩ <;> rcases b with ⟨hb,eb⟩ | ⟨hb,eb⟩
  · omega
  · exact (sep _ hb (eb ▸ ha)).elim
  · exact (sep _ ha (ea ▸ hb)).elim
  · omega

theorem pathGraph_support {n j : Nat} (e : Equiv.Perm (Fin n)) {s : Finset Nat}
    (hs : s ∈ starts n j) (u : Fin n) :
    (∃ v, (pathGraph e s).Adj u v) ↔ (e u).val ∈ endpoints s := by
  constructor
  · rintro ⟨v,h | h⟩
    · exact mem_union_left _ h.1
    · exact mem_union_right _ (mem_image.mpr ⟨_,h.1,h.2⟩)
  · intro h
    rcases mem_union.mp h with ha | hb
    · let v : Fin n := ⟨(e u).val+1,(valid hs).2.1 _ ha⟩
      exact ⟨e.symm v,Or.inl ⟨ha,by simp [v]⟩⟩
    · obtain ⟨i,hi,ei⟩ := mem_image.mp hb
      let v : Fin n := ⟨i,by have := (valid hs).2.1 i hi; omega⟩
      exact ⟨e.symm v,Or.inr ⟨by simpa [v] using hi,by simpa [v] using ei⟩⟩

end PathMatch3224

open Finset
namespace Uniform3224

theorem permutation_hits {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (F : Finset (Finset V)) (hF : ∀ T ∈ F, T.card = S.card) :
    ((univ : Finset (Equiv.Perm V)).filter (fun e => S.map e.toEmbedding ∈ F)).card *
        (Fintype.card V).choose S.card = F.card * Fintype.card (Equiv.Perm V) := by
  classical
  let f := fun (e : Equiv.Perm V) => S.map e.toEmbedding
  let fiber (T : Finset V) := (univ : Finset (Equiv.Perm V)).filter (fun e => f e = T)
  have comp (e p : Equiv.Perm V) : f (e.trans p) = (f e).map p.toEmbedding := by
    symm; apply map_map
  have equal (T : Finset V) (hT : T.card = S.card) : (fiber S).card = (fiber T).card := by
    obtain ⟨p,hp⟩ := Equiv.Perm.exists_map_finset_eq S T hT.symm
    apply card_bij (fun e _ => e.trans p)
    · intro e he
      apply mem_filter.mpr
      exact ⟨mem_univ _,by rw [comp,(mem_filter.mp he).2,hp]⟩
    · intro e _ g _ h
      exact Equiv.ext fun x => p.injective (Equiv.congr_fun h x)
    · intro e he
      refine ⟨e.trans p.symm, mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · rw [comp,(mem_filter.mp he).2,← hp,map_map]
        simp
      · ext x
        simp
  have count (D : Finset (Finset V)) (hd : ∀ T ∈ D, T.card = S.card) :
      ((univ : Finset (Equiv.Perm V)).filter (fun e => f e ∈ D)).card =
        D.card * (fiber S).card := by
    rw [← sum_card_fiberwise_eq_card_filter]
    calc
      _ = ∑ _T ∈ D, (fiber S).card := sum_congr rfl (fun T hT => (equal T (hd T hT)).symm)
      _ = _ := by simp
  let allSets := (univ : Finset V).powersetCard S.card
  have all := count allSets (fun T h => (mem_powersetCard.mp h).2)
  have full (e : Equiv.Perm V) : f e ∈ allSets := by simp [f,allSets]
  simp only [full,filter_true_of_mem,card_univ] at all
  have total : Fintype.card (Equiv.Perm V) = (Fintype.card V).choose S.card * (fiber S).card := by
    simpa [allSets] using all
  change ((univ : Finset (Equiv.Perm V)).filter (fun e => f e ∈ F)).card * _ = _
  rw [count F hF,total]
  ring
end Uniform3224

open Finset PathMatch3224
namespace Integration3224

theorem good_rate {n : Nat} {S : Finset (Fin n)} {j : Nat}
    (hS : S.card = 2*j) :
    Fintype.card (Equiv.Perm (Fin n)) * 4^n ≤
      Nat.card {e : Equiv.Perm (Fin n) // S.map e.toEmbedding ∈ family n j} *
        ((n+1)*5^n) := by
  classical
  let M := Fintype.card (Equiv.Perm (Fin n))
  let d := Nat.card {e : Equiv.Perm (Fin n) // S.map e.toEmbedding ∈ family n j}
  have bound : 2*j ≤ n := by
    have h := S.card_le_univ
    simpa [hS] using h
  have density : d * n.choose (2*j) = (n-j).choose j * M := by
    have h := Uniform3224.permutation_hits S (family n j) (fun T hT => (family_size hT).trans hS.symm)
    simpa [d,M,Nat.card_eq_fintype_card,Fintype.card_subtype,hS,family_card] using h
  have chooseId := Nat.choose_mul (n := n) (k := 2*j) (s := j) (by omega)
  rw [show 2*j-j = j by omega] at chooseId
  have pos : 0 < (2*j).choose j := Nat.choose_pos (by omega)
  have boundRatio : n.choose (2*j) * 4^n ≤ ((n+1)*5^n) * (n-j).choose j := by
    apply Nat.le_of_mul_le_mul_right (c := (2*j).choose j) _ pos
    calc
      n.choose (2*j)*4^n*(2*j).choose j = (n.choose j * 4^n)*(n-j).choose j := by
        calc
          _ = (n.choose (2*j)*(2*j).choose j)*4^n := by ring
          _ = _ := by rw [chooseId]; ring
      _ ≤ ((n+1)*5^n*(2*j).choose j)*(n-j).choose j :=
        Nat.mul_le_mul_right _ (Counting3224.ratio_upper bound)
      _ = _ := by ring
  change M*4^n ≤ d*((n+1)*5^n)
  apply Nat.le_of_mul_le_mul_right (c := (n-j).choose j) _ (Nat.choose_pos (by omega))
  calc
    M*4^n*(n-j).choose j = d*(n.choose (2*j)*4^n) := by
      calc
        _ = ((n-j).choose j*M)*4^n := by ring
        _ = _ := by rw [← density]; ring
    _ ≤ d*(((n+1)*5^n)*(n-j).choose j) := Nat.mul_le_mul_left _ boundRatio
    _ = _ := by ring

theorem graph_cover (n : Nat) (hn : 0 < n) :
    ∃ B : Finset (Equiv.Perm (Fin n)), 4^n*B.card ≤ 2*n*(n+1)*5^n ∧
    ∀ S : Finset (Fin n), S.card % 2 = 0 →
      ∃ (G : SimpleGraph (Fin n)) (e : Equiv.Perm (Fin n)), e ∈ B ∧
        (∀ u v w, G.Adj u v → G.Adj u w → v = w) ∧
        (∀ u v, G.Adj u v → (e u).val + 1 = (e v).val ∨ (e v).val + 1 = (e u).val) ∧
        ∀ u, u ∈ S ↔ ∃ v, G.Adj u v := by
  classical
  let β := {S : Finset (Fin n) // S.card % 2 = 0}
  letI : Nonempty β := ⟨⟨∅,by simp⟩⟩
  let R (e : Equiv.Perm (Fin n)) (s : β) := s.1.map e.toEmbedding ∈ family n (s.1.card / 2)
  have cardB : Fintype.card β ≤ 2^n := by
    simpa [β] using (Fintype.card_subtype_le (fun S : Finset (Fin n) => S.card % 2=0))
  obtain ⟨B,bnd,hits⟩ := Covering3224.order_rate_cover R n hn cardB
    (fun b => good_rate (S := b.1) (j := b.1.card/2) (by have := b.2; omega))
  refine ⟨B,bnd,?_⟩
  intro S even
  obtain ⟨e,he,hit⟩ := hits ⟨S,even⟩
  obtain ⟨s,hs,mapEq⟩ := mem_image.mp hit
  refine ⟨pathGraph e s,e,he,fun _ _ _ => pathGraph_degree e hs,?_,?_⟩
  · intro u v h
    exact h.imp And.right And.right
  · intro u
    rw [pathGraph_support e hs]
    have eqv : e u ∈ bounded n (endpoints s) ↔ e u ∈ S.map e.toEmbedding := by rw [mapEq]
    simpa [bounded,mem_map_equiv] using eqv.symm

end Integration3224

namespace Integration3224

theorem from_characterization (h : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat, 0 < n →
  let V := Fin n
  let W := V → Fin 2
  let O := Equiv.Perm V
  let score := fun (f : W → ℚ) (G : SimpleGraph V) =>
    ((Finset.univ : Finset W).filter (fun x => ∀ u v, G.Adj u v → x u ≠ x v)).sum f
  let tests := fun (B : Finset O) (G : SimpleGraph V) =>
    (∀ u v w : V, G.Adj u v → G.Adj u w → v = w) ∧
    ∃ e ∈ B, ∀ u v, G.Adj u v →
      (e u).val + 1 = (e v).val ∨ (e v).val + 1 = (e u).val
  let covers := fun (B : Finset O) =>
    ∀ f : W → ℚ, (∀ G : SimpleGraph V, tests B G → score f G = 0) →
      ∀ G : SimpleGraph V, score f G = 0
  (∀ B : Finset O, covers B ↔ ∀ S : Finset V, S.card % 2 = 0 →
    ∃ G : SimpleGraph V, tests B G ∧
      ((Finset.univ : Finset V).filter (fun u => ∃ v, G.Adj u v)) = S)) : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat, 0 < n →
  let V := Fin n
  let W := V → Fin 2
  let O := Equiv.Perm V
  let score := fun (f : W → ℚ) (G : SimpleGraph V) =>
    ((Finset.univ : Finset W).filter (fun x => ∀ u v, G.Adj u v → x u ≠ x v)).sum f
  let tests := fun (B : Finset O) (G : SimpleGraph V) =>
    (∀ u v w : V, G.Adj u v → G.Adj u w → v = w) ∧
    ∃ e ∈ B, ∀ u v, G.Adj u v →
      (e u).val + 1 = (e v).val ∨ (e v).val + 1 = (e u).val
  let covers := fun (B : Finset O) =>
    ∀ f : W → ℚ, (∀ G : SimpleGraph V, tests B G → score f G = 0) →
      ∀ G : SimpleGraph V, score f G = 0
  (∀ B : Finset O, covers B ↔ ∀ S : Finset V, S.card % 2 = 0 →
    ∃ G : SimpleGraph V, tests B G ∧
      ((Finset.univ : Finset V).filter (fun u => ∃ v, G.Adj u v)) = S) ∧
  (∀ B : Finset O, covers B →
    (∀ j : Nat, 2*j ≤ n → Nat.choose n (2*j) ≤ B.card * Nat.choose (n-j) j) ∧
    5^n ≤ (n+1)*4^n*B.card) ∧
  ∃ B : Finset O, covers B ∧ 4^n*B.card ≤ 2*n*(n+1)*5^n := by
  classical
  intro n hn
  refine ⟨h n hn, ?_, ?_⟩
  · intro B cov
    have counted := fun j => PathMatch3224.orders_lower B (fun S even => by
      obtain ⟨G,⟨mon,e,he,adj⟩,support⟩ := ((h n hn B).mp cov) S even
      refine ⟨G,e,he,mon,adj,?_⟩
      intro u
      rw [← support]
      simp) j
    exact ⟨fun j _ => counted j, Counting3224.ratio_lower (fun j _ => counted j)⟩
  · obtain ⟨B,bnd,hit⟩ := graph_cover n hn
    refine ⟨B,(h n hn B).mpr ?_,bnd⟩
    intro S even
    obtain ⟨G,e,he,mon,adj,supp⟩ := hit S even
    refine ⟨G,⟨mon,e,he,adj⟩,?_⟩
    ext u
    simpa using (supp u).symm
end Integration3224

open Finset
open scoped Classical
namespace Walsh3224

def signBit (x : Fin 2) : ℚ := if x=0 then 1 else -1
def character {V : Type*} (S : Finset V) (x : V → Fin 2) : ℚ := ∏ i ∈ S, signBit (x i)
def diffBit {V : Type*} (e : V × V) (x : V → Fin 2) : ℚ := if x e.1 ≠ x e.2 then 1 else 0
def edgeSign {V : Type*} (e : V × V) (x : V → Fin 2) := signBit (x e.1) * signBit (x e.2)

theorem change_basis_bits {V : Type*} (e : V × V) (x : V → Fin 2) :
    edgeSign e x = 1 - 2*diffBit e x ∧ diffBit e x = (1-edgeSign e x)/2 := by
  generalize ha : x e.1 = a
  generalize hb : x e.2 = b
  unfold edgeSign diffBit
  rw [ha,hb]
  fin_cases a <;> fin_cases b <;> decide +kernel

def avg {X : Type*} [Fintype X] (f g : X → ℚ) := ∑ x, f x*g x

theorem affine {X I : Type*} [Fintype X] (E : Finset I) (g : I → X → ℚ)
    (a b : ℚ) (f : X → ℚ)
    (h : ∀ T ⊆ E, avg f (fun x => ∏ e ∈ T, g e x) = 0) :
    avg f (fun x => ∏ e ∈ E, (a+b*g e x)) = 0 := by
  classical
  induction E using Finset.induction_on generalizing f with
  | empty => simpa using h ∅ (by simp)
  | @insert e E he ih =>
    have h0 := ih f (fun T hT => h T (hT.trans (subset_insert _ _)))
    have h1 : avg (fun x => f x*g e x) (fun x => ∏ j ∈ E, (a+b*g j x)) = 0 := by
      apply ih
      intro T hT
      have hz := h (insert e T) (insert_subset_insert _ hT)
      have hn : e ∉ T := fun ht => he (hT ht)
      simpa [avg,prod_insert hn,mul_assoc] using hz
    calc
      _ = a * avg f (fun x => ∏ j ∈ E, (a+b*g j x)) +
            b * avg (fun x => f x*g e x) (fun x => ∏ j ∈ E, (a+b*g j x)) := by
        simp only [avg,prod_insert he,mul_sum,←sum_add_distrib]
        apply sum_congr rfl
        intro x _
        ring
      _ = 0 := by rw [h0,h1]; ring

def flip {V : Type*} [DecidableEq V] (u : V) : (V → Fin 2) ≃ (V → Fin 2) where
  toFun x i := if i=u then 1-x i else x i
  invFun x i := if i=u then 1-x i else x i
  left_inv x := by ext i; by_cases h : i=u <;> simp [h]
  right_inv x := by ext i; by_cases h : i=u <;> simp [h]

theorem flip_character {V : Type*} [DecidableEq V] (u : V) (S : Finset V) (x : V → Fin 2) :
    character S (flip u x) = if u ∈ S then -character S x else character S x := by
  have off (T : Finset V) (h : u ∉ T) :
      character T (flip u x) = character T x := by
    apply prod_congr rfl
    intro i hi
    have ne : i ≠ u := fun e => h (e ▸ hi)
    simp [flip,ne]
  by_cases h : u ∈ S
  · let T := S.erase u
    have ht : u ∉ T := notMem_erase _ _
    have eq : S = insert u T := (insert_erase h).symm
    have bit : signBit ((flip u x) u) = -signBit (x u) := by
      simp only [flip,Equiv.coe_fn_mk,ite_true]
      generalize x u = v
      fin_cases v <;> decide
    have rest := off T ht
    unfold character at rest
    rw [if_pos h,eq]
    simp only [character,prod_insert ht,bit,rest,neg_mul]
  · rw [if_neg h]; exact off S h

theorem different {V : Type*} [Fintype V] [DecidableEq V] {S T : Finset V} (ne : S ≠ T) :
    avg (character S) (character T) = 0 := by
  classical
  obtain ⟨u,hu⟩ : ∃ u, ¬ (u ∈ S ↔ u ∈ T) := by
    by_contra! h
    exact ne (Finset.ext h)
  have eq := (flip u).sum_comp (fun x => character S x * character T x)
  have neg (x : V → Fin 2) : character S (flip u x)*character T (flip u x) =
      -(character S x*character T x) := by
    rw [flip_character,flip_character]
    by_cases hs : u ∈ S <;> by_cases ht : u ∈ T <;> simp_all
  simp only [neg,sum_neg_distrib] at eq
  unfold avg
  linarith

def toggle {V : Type*} [DecidableEq V] (i : V) (S : Finset V) :=
  if i ∈ S then S.erase i else insert i S

theorem toggle_char {V : Type*} [DecidableEq V] (i : V) (S : Finset V) (x : V → Fin 2) :
    character (toggle i S) x = signBit (x i)*character S x := by
  by_cases h : i ∈ S
  · have q : signBit (x i)*signBit (x i) = 1 := by
      unfold signBit; split <;> norm_num
    have e := insert_erase h
    have p : character S x = signBit (x i) * character (S.erase i) x := by
      conv_lhs => rw [← e]
      exact prod_insert (notMem_erase i S)
    rw [toggle,if_pos h,p,← mul_assoc,q,one_mul]
  · simp [toggle,h,character,prod_insert]

theorem toggle_parity {V : Type*} [DecidableEq V] (i : V) (S : Finset V) :
    (toggle i S).card % 2 = (S.card+1)%2 := by
  by_cases h : i∈S
  · have hp : 0<S.card := card_pos.mpr ⟨_,h⟩
    simp [toggle,h,card_erase_of_mem]; omega
  · simp [toggle,h]

theorem product_is_even {V : Type*} [DecidableEq V] (E : Finset (V × V)) :
    ∃ S : Finset V, S.card % 2=0 ∧ ∀ x, (∏ e ∈ E, edgeSign e x) = character S x := by
  classical
  induction E using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp [character]⟩
  | @insert e E he ih =>
    obtain ⟨S,hs,eq⟩ := ih
    refine ⟨toggle e.1 (toggle e.2 S),?_,?_⟩
    · have := toggle_parity e.2 S
      rw [toggle_parity]; omega
    · intro x
      rw [prod_insert he,eq,toggle_char,toggle_char,edgeSign,mul_assoc]

theorem norm_character {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    avg (character S) (character S) ≠ 0 := by
  classical
  have sq (x : V → Fin 2) : character S x * character S x = 1 := by
    simp only [character,←prod_mul_distrib]
    exact prod_eq_one (fun i _ => by unfold signBit; split <;> norm_num)
  simp [avg,sq]

noncomputable def edges {V : Type*} [LinearOrder V] [Fintype V] (G : SimpleGraph V) :
    Finset (V × V) := by
  classical
  exact univ.filter fun e => e.1 < e.2 ∧ G.Adj e.1 e.2

theorem mem_edges {V : Type*} [LinearOrder V] [Fintype V] {e : V × V} {G : SimpleGraph V} :
    e ∈ edges G ↔ e.1 < e.2 ∧ G.Adj e.1 e.2 := by classical simp [edges]

def edgeGraph {V : Type*} [DecidableEq V] (E : Finset (V × V)) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ((u,v)∈E ∨ (v,u)∈E)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem edgeGraph_sub {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    {E : Finset (V × V)} (h : E ⊆ edges G) : edgeGraph E ≤ G := by
  intro u v a
  rcases a.2 with b | b
  · exact (mem_edges.mp (h b)).2
  · exact (mem_edges.mp (h b)).2.symm

theorem edges_edgeGraph {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    {E : Finset (V × V)} (h : E ⊆ edges G) : edges (edgeGraph E) = E := by
  ext e
  rw [mem_edges]
  constructor
  · rintro ⟨lt,_,mem | mem⟩
    · exact mem
    · exact (lt_asymm lt (mem_edges.mp (h mem)).1).elim
  · intro mem
    have lt := (mem_edges.mp (h mem)).1
    exact ⟨lt,lt.ne,Or.inl mem⟩

theorem all_edges_test {V : Type*} [LinearOrder V] [Fintype V] (G : SimpleGraph V) (x : V → Fin 2) :
    (∀ u v, G.Adj u v → x u ≠ x v) ↔ ∀ e ∈ edges G, x e.1 ≠ x e.2 := by
  constructor
  · intro h e he; exact h _ _ (mem_edges.mp he).2
  · intro h u v huv
    rcases lt_or_gt_of_ne huv.ne with lt | gt
    · exact h (u,v) (mem_edges.mpr ⟨lt,huv⟩)
    · exact (h (v,u) (mem_edges.mpr ⟨gt,huv.symm⟩)).symm

theorem bool_prod {V : Type*} (E : Finset (V × V)) (x : V → Fin 2) :
    (∏ e ∈ E, diffBit e x) = if ∀ e ∈ E, x e.1 ≠ x e.2 then 1 else 0 := by
  classical
  by_cases h : ∀ e ∈ E, x e.1 ≠ x e.2
  · rw [if_pos h]
    exact prod_eq_one (fun e he => by simp [diffBit,h e he])
  · rw [if_neg h]
    push Not at h
    obtain ⟨e,he,eq⟩ := h
    exact prod_eq_zero he (show diffBit e x=0 by simp [diffBit,eq])

noncomputable def score {V : Type*} [Fintype V] [DecidableEq V] (f : (V → Fin 2) → ℚ) (G : SimpleGraph V) : ℚ := by
  classical
  exact (univ.filter (fun x => ∀ u v, G.Adj u v → x u ≠ x v)).sum f

theorem score_product {V : Type*} [Fintype V] [LinearOrder V] (f : (V → Fin 2) → ℚ)
    (G : SimpleGraph V) : score f G = avg f (fun x => ∏ e ∈ edges G, diffBit e x) := by
  classical
  simp only [score,avg,sum_filter,bool_prod,←all_edges_test]
  apply sum_congr (by ext; simp)
  intro x _
  split <;> simp_all

def vertices {V : Type*} [DecidableEq V] (T : Finset (V × V)) : Finset V :=
  T.biUnion fun e => {e.1,e.2}

theorem matching_disjoint {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    (m : ∀ u v w, G.Adj u v → G.Adj u w → v = w)
    {e p : V × V} (he : e ∈ edges G) (hp : p ∈ edges G) (ne : e ≠ p) :
    Disjoint ({e.1,e.2} : Finset V) {p.1,p.2} := by
  obtain ⟨a,b⟩ := e
  obtain ⟨c,d⟩ := p
  obtain ⟨hab,ab⟩ := mem_edges.mp he
  obtain ⟨hcd,cd⟩ := mem_edges.mp hp
  change a<b at hab
  change c<d at hcd
  change G.Adj a b at ab
  change G.Adj c d at cd
  rw [disjoint_left]
  intro x hx hy
  simp only [mem_insert,mem_singleton] at hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> dsimp at * <;> subst_vars
  · exact ne (Prod.ext rfl (m _ _ _ ab cd))
  · have eq := m _ _ _ ab cd.symm
    subst_vars
    exact lt_asymm hab hcd
  · have eq := m _ _ _ ab.symm cd
    subst_vars
    exact lt_asymm hab hcd
  · exact ne (Prod.ext (m _ _ _ ab.symm cd.symm) rfl)

theorem matching_product {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    (m : ∀ u v w, G.Adj u v → G.Adj u w → v = w)
    (T : Finset (V × V)) (sub : T ⊆ edges G) (x : V → Fin 2) :
    (∏ e ∈ T, edgeSign e x) = character (vertices T) x := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [vertices,character]
  | @insert e T he ih =>
    have se := sub (mem_insert_self _ _)
    have rest : T ⊆ edges G := (subset_insert _ _).trans sub
    have dis : Disjoint ({e.1,e.2} : Finset V) (vertices T) := by
      rw [disjoint_left]
      intro u hu hv
      obtain ⟨p,hp,hu'⟩ := mem_biUnion.mp hv
      exact disjoint_left.mp (matching_disjoint m se (rest hp) (fun z => he (z ▸ hp))) hu hu'
    have sep := (mem_edges.mp se).1.ne
    rw [prod_insert he,ih rest]
    simp only [vertices,biUnion_insert] at *
    simp only [character,prod_union dis]
    simp [edgeSign,sep]

theorem vertices_support {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) :
    vertices (edges G) = univ.filter (fun u => ∃ v, G.Adj u v) := by
  classical
  ext u
  simp only [mem_filter,mem_univ,true_and,vertices,mem_biUnion,mem_insert,mem_singleton]
  constructor
  · rintro ⟨⟨a,b⟩, hab, h | h⟩
    · subst u; exact ⟨_,(mem_edges.mp hab).2⟩
    · subst u; exact ⟨_,(mem_edges.mp hab).2.symm⟩
  · rintro ⟨v,h⟩
    rcases lt_or_gt_of_ne h.ne with lt | gt
    · exact ⟨(u,v),mem_edges.mpr ⟨lt,h⟩,Or.inl rfl⟩
    · exact ⟨(v,u),mem_edges.mpr ⟨gt,h.symm⟩,Or.inr rfl⟩

def Test {n : Nat} (B : Finset (Equiv.Perm (Fin n))) (G : SimpleGraph (Fin n)) :=
  (∀ u v w, G.Adj u v → G.Adj u w → v = w) ∧
    ∃ e ∈ B, ∀ u v, G.Adj u v → (e u).val+1=(e v).val ∨ (e v).val+1=(e u).val

theorem test_down {n : Nat} {B : Finset (Equiv.Perm (Fin n))} {G H : SimpleGraph (Fin n)}
    (hg : Test B G) (le : H ≤ G) : Test B H := by
  obtain ⟨m,e,he,adj⟩ := hg
  exact ⟨fun u v w hu hv => m u v w (le hu) (le hv), e,he, fun u v h => adj u v (le h)⟩

theorem tested_correlation {n : Nat} {B : Finset (Equiv.Perm (Fin n))} (G : SimpleGraph (Fin n))
    (tst : Test B G) (f : (Fin n → Fin 2) → ℚ)
    (vanish : ∀ H, Test B H → score f H=0) : avg f (character (vertices (edges G))) = 0 := by
  classical
  have init (T : Finset (Fin n × Fin n)) (hT : T ⊆ edges G) :
      avg f (fun x => ∏ e ∈ T, diffBit e x) = 0 := by
    have h := vanish (edgeGraph T) (test_down tst (edgeGraph_sub hT))
    rwa [score_product,edges_edgeGraph hT] at h
  have flat := affine (edges G) diffBit 1 (-2) f init
  have eq (x : Fin n → Fin 2) : character (vertices (edges G)) x =
      ∏ e ∈ edges G, (1+(-2)*diffBit e x) := by
    rw [← matching_product tst.1 (edges G) (Subset.rfl) x]
    exact prod_congr rfl (fun e _ => by rw [(change_basis_bits e x).1]; ring)
  simpa only [show character (vertices (edges G)) = _ from funext eq] using flat

theorem score_from_products {n : Nat} (G : SimpleGraph (Fin n)) (f : (Fin n → Fin 2) → ℚ)
    (vanish : ∀ T ⊆ edges G, avg f (fun x => ∏ e ∈ T, edgeSign e x) = 0) :
    score f G=0 := by
  classical
  have flat := affine (edges G) edgeSign (1/2) (-(1/2)) f vanish
  have eq (x : Fin n → Fin 2) : (∏ e ∈ edges G, diffBit e x) =
      ∏ e ∈ edges G, (1/2 + -(1/2)*edgeSign e x) :=
    prod_congr rfl (fun e _ => by rw [(change_basis_bits e x).2]; ring)
  rw [score_product]
  simpa only [eq] using flat

theorem everyone_from_even {n : Nat} (f : (Fin n → Fin 2) → ℚ)
    (h : ∀ S : Finset (Fin n), S.card % 2=0 → avg f (character S)=0) (G : SimpleGraph (Fin n)) :
    score f G=0 := by
  apply score_from_products
  intro T _
  obtain ⟨S,hS,eq⟩ := product_is_even T
  simpa only [eq] using (h S hS)

theorem missing {n : Nat} {B : Finset (Equiv.Perm (Fin n))} {S : Finset (Fin n)}
    (miss : ∀ H, Test B H → S ≠ vertices (edges H)) {G : SimpleGraph (Fin n)} (hG : Test B G) :
    score (character S) G=0 := by
  apply score_from_products
  intro T hT
  have dif := miss (edgeGraph T) (test_down hG (edgeGraph_sub hT))
  rw [edges_edgeGraph hT] at dif
  exact (congrArg (avg (character S)) (funext (matching_product hG.1 T hT))).trans (different dif)

end Walsh3224

open Walsh3224
theorem fullyProved : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat, 0 < n →
  let V := Fin n
  let W := V → Fin 2
  let O := Equiv.Perm V
  let score := fun (f : W → ℚ) (G : SimpleGraph V) =>
    ((Finset.univ : Finset W).filter (fun x => ∀ u v, G.Adj u v → x u ≠ x v)).sum f
  let tests := fun (B : Finset O) (G : SimpleGraph V) =>
    (∀ u v w : V, G.Adj u v → G.Adj u w → v = w) ∧
    ∃ e ∈ B, ∀ u v, G.Adj u v →
      (e u).val + 1 = (e v).val ∨ (e v).val + 1 = (e u).val
  let covers := fun (B : Finset O) =>
    ∀ f : W → ℚ, (∀ G : SimpleGraph V, tests B G → score f G = 0) →
      ∀ G : SimpleGraph V, score f G = 0
  (∀ B : Finset O, covers B ↔ ∀ S : Finset V, S.card % 2 = 0 →
    ∃ G : SimpleGraph V, tests B G ∧
      ((Finset.univ : Finset V).filter (fun u => ∃ v, G.Adj u v)) = S) ∧
  (∀ B : Finset O, covers B →
    (∀ j : Nat, 2*j ≤ n → Nat.choose n (2*j) ≤ B.card * Nat.choose (n-j) j) ∧
    5^n ≤ (n+1)*4^n*B.card) ∧
  ∃ B : Finset O, covers B ∧ 4^n*B.card ≤ 2*n*(n+1)*5^n := by
  apply Integration3224.from_characterization
  classical
  intro n hn
  dsimp only
  intro B
  suffices main : (∀ f : (Fin n → Fin 2) → ℚ, (∀ G, Test B G → score f G = 0) →
    ∀ G, score f G = 0) ↔ ∀ S : Finset (Fin n), S.card % 2 = 0 →
      ∃ G : SimpleGraph (Fin n), Test B G ∧
        vertices (edges G) = S by
    simp only [vertices_support] at main
    unfold Test score at main
    convert main using 0 <;> congr!
  constructor
  · intro cov S even
    by_contra no
    have miss (G : SimpleGraph (Fin n)) (test : Test B G) : S ≠ vertices (edges G) :=
      fun eq => no ⟨G,test,eq.symm⟩
    have all := cov (character S) (fun G test => missing miss test)
    obtain ⟨B',_,hit⟩ := Integration3224.graph_cover n hn
    obtain ⟨G,e,he,mon,adj,hv⟩ := hit S even
    have corr := tested_correlation G (B := B') ⟨mon,e,he,adj⟩ (character S) (fun H _ => all H)
    have eq : vertices (edges G) = S := by
      rw [vertices_support]
      ext u
      simpa using (hv u).symm
    rw [eq] at corr
    exact norm_character S corr
  · intro cover f hz G
    apply everyone_from_even f _ G
    intro S even
    obtain ⟨H,test,eq⟩ := cover S even
    have v := tested_correlation H test f hz
    rwa [eq] at v

end PEqualNP.Outside.L_lib_3224

theorem PEqualNP.Outside.L_lib_3224 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat, 0 < n →
  let V := Fin n
  let W := V → Fin 2
  let O := Equiv.Perm V
  let score := fun (f : W → ℚ) (G : SimpleGraph V) =>
    ((Finset.univ : Finset W).filter (fun x => ∀ u v, G.Adj u v → x u ≠ x v)).sum f
  let tests := fun (B : Finset O) (G : SimpleGraph V) =>
    (∀ u v w : V, G.Adj u v → G.Adj u w → v = w) ∧
    ∃ e ∈ B, ∀ u v, G.Adj u v →
      (e u).val + 1 = (e v).val ∨ (e v).val + 1 = (e u).val
  let covers := fun (B : Finset O) =>
    ∀ f : W → ℚ, (∀ G : SimpleGraph V, tests B G → score f G = 0) →
      ∀ G : SimpleGraph V, score f G = 0
  (∀ B : Finset O, covers B ↔ ∀ S : Finset V, S.card % 2 = 0 →
    ∃ G : SimpleGraph V, tests B G ∧
      ((Finset.univ : Finset V).filter (fun u => ∃ v, G.Adj u v)) = S) ∧
  (∀ B : Finset O, covers B →
    (∀ j : Nat, 2*j ≤ n → Nat.choose n (2*j) ≤ B.card * Nat.choose (n-j) j) ∧
    5^n ≤ (n+1)*4^n*B.card) ∧
  ∃ B : Finset O, covers B ∧ 4^n*B.card ≤ 2*n*(n+1)*5^n := by
  exact PEqualNP.Outside.L_lib_3224.fullyProved
