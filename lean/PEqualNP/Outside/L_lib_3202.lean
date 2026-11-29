import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3202_aux

section

namespace BlockUpper

variable {V G H : Type} [DecidableEq G]
abbrev Fiber (g : V → G) (p : G) := {v // g v = p}

def embed (g : V → G) (p : G) (w : Fiber g p → Bool) (v : V) : Bool :=
  if a : g v = p then w ⟨v,a⟩ else false

def Yes (g : V → G) (J : SimpleGraph (V ⊕ H)) (x : V → Bool) : Prop :=
  ∃ (flip : G → Bool) (f : (V ⊕ H) → Bool),
    (∀ v, f (.inl v) = Bool.xor (x v) (flip (g v))) ∧ ∀ u v, J.Adj u v → f u ≠ f v

def Different (g : V → G) (x y : V → Bool) : Prop :=
  ∃ u v, g u = g v ∧ ¬ ((x u = x v) ↔ (y u = y v))

def Valid (g : V → G) (p : G) (J : SimpleGraph (V ⊕ H)) (f : V ⊕ H → Bool) : Prop :=
  (∀ u v, g u = g v → g u ≠ p → f (.inl u) = f (.inl v)) ∧ ∀ u v, J.Adj u v → f u ≠ f v

theorem yes_embed (g : V → G) (p : G) (J : SimpleGraph (V ⊕ H)) (w : Fiber g p → Bool) :
    Yes g J (embed g p w) ↔ ∃ f, Valid g p J f ∧ ∀ b : Fiber g p, f (.inl b.1) = w b := by
  classical
  constructor
  · rintro ⟨s,f,hf,he⟩
    refine ⟨fun u => Bool.xor (f u) (s p), ⟨?_,?_⟩,?_⟩
    · intro u v h hp
      simp only [hf, embed, ← h]
      simp [hp]
    · intro u v huv
      dsimp only
      have ne := he u v huv
      revert ne
      cases f u <;> cases f v <;> cases s p <;> decide
    · rintro ⟨b,h⟩
      simp [hf,embed,h]
  · rintro ⟨f,⟨ho,he⟩,hw⟩
    let s (i : G) := if h : (∃ v, g v = i) ∧ i ≠ p then f (.inl h.1.choose) else false
    refine ⟨s,f,?_,he⟩
    intro v
    by_cases h : g v = p
    · simpa [embed,s,h] using hw ⟨v,h⟩
    · have ht : (∃ u, g u = g v) ∧ g v ≠ p := ⟨⟨v,rfl⟩,h⟩
      simpa [embed,s,h,ht] using ho v ht.1.choose ht.1.choose_spec.symm h

def Uniform (g : V → G) (p : G) (J : SimpleGraph (V ⊕ H)) (d : V ⊕ H → Bool) : Prop :=
  (∀ u v, g u = g v → g u ≠ p → d (.inl u) = d (.inl v)) ∧ ∀ u v, J.Adj u v → d u = d v

omit [DecidableEq G] in
theorem xor_valid (g : V → G) (p : G) (J : SimpleGraph (V ⊕ H)) (f₀ f : V ⊕ H → Bool)
    (h₀ : Valid g p J f₀) (h : Valid g p J f) : Uniform g p J (fun u => Bool.xor (f₀ u) (f u)) := by
  refine ⟨?_,?_⟩
  · intro u v a b
    dsimp only
    rw [h₀.1 u v a b,h.1 u v a b]
  · intro u v a
    dsimp only
    have ha := h₀.2 u v a
    have hb := h.2 u v a
    revert ha hb
    cases f₀ u <;> cases f₀ v <;> cases f u <;> cases f v <;> decide

omit [DecidableEq G] in
theorem xor_uniform (g : V → G) (p : G) (J : SimpleGraph (V ⊕ H)) (f d : V ⊕ H → Bool)
    (hf : Valid g p J f) (hd : Uniform g p J d) : Valid g p J (fun u => Bool.xor (f u) (d u)) := by
  refine ⟨?_,?_⟩
  · intro u v a b
    dsimp only
    rw [hf.1 u v a b,hd.1 u v a b]
  · intro u v a
    dsimp only
    rw [hd.2 u v a]
    have ne := hf.2 u v a
    revert ne
    cases f u <;> cases f v <;> cases d v <;> decide

theorem projected [Fintype V] (g : V → G) (p : G) (J : SimpleGraph (V ⊕ H))
    (hex : ∃ w, Yes g J (embed g p w)) :
    ∃ (I : Type) (_ : Fintype I) (π : Fiber g p → I) (_ : Function.Surjective π)
      (base : Fiber g p → Bool), ∀ w, Yes g J (embed g p w) ↔
        ∃ c : I → Bool, w = fun b => Bool.xor (base b) (c (π b)) := by
  classical
  obtain ⟨_,w₀⟩ := hex
  obtain ⟨f₀,h₀,_⟩ := (yes_embed ..).mp w₀
  let D := {d : V ⊕ H → Bool // Uniform g p J d}
  let sig (u : V ⊕ H) : D → Bool := fun d => d.1 u
  let key (b : Fiber g p) := sig (.inl b.1)
  let I := Set.range key
  let π (b : Fiber g p) : I := ⟨key b,b,rfl⟩
  have onto : Function.Surjective π := fun ⟨_,b,h⟩ => ⟨b,Subtype.ext h⟩
  let : Fintype I := Fintype.ofFinite I
  refine ⟨I,inferInstance,π,onto,fun b => f₀ (.inl b.1),?_⟩
  intro w
  rw [yes_embed]
  constructor
  · rintro ⟨f,hf,hw⟩
    let d : D := ⟨_,xor_valid g p J f₀ f h₀ hf⟩
    refine ⟨fun i => i.val d,?_⟩
    funext b
    change w b = Bool.xor (f₀ (.inl b.1)) (Bool.xor (f₀ (.inl b.1)) (f (.inl b.1)))
    rw [hw]
    simp
  · rintro ⟨c,rfl⟩
    let lift (s : D → Bool) := if h : s ∈ Set.range key then c ⟨s,h⟩ else false
    let d (u : V ⊕ H) := lift (sig u)
    have hd : Uniform g p J d := by
      constructor
      · intro u v a b
        exact congrArg lift (funext fun i => i.2.1 u v a b)
      · intro u v a
        exact congrArg lift (funext fun i => i.2.2 u v a)
    refine ⟨_,xor_uniform g p J f₀ d h₀ hd,?_⟩
    intro b
    have hb : key b ∈ Set.range key := ⟨b,rfl⟩
    change Bool.xor _ (lift (key b)) = _
    dsimp only [lift]
    rw [dite_eq_left hb]

end BlockUpper

end

section

namespace BlockUpper
open Finset
variable {B I : Type} [Fintype B] [Fintype I]

noncomputable def toggle (b : B) : (B → Bool) ≃ (B → Bool) := by
  classical
  let F (w : B → Bool) (a : B) := if a = b then !(w a) else w a
  have h (w : B → Bool) : F (F w) = w := by funext a; by_cases ha : a = b <;> simp [F,ha]
  exact ⟨F,F,h,h⟩

omit [Fintype B] in
theorem toggle_apply (w : B → Bool) (a b : B) [DecidableEq B] :
    toggle b w a = if a = b then !(w a) else w a := by
  by_cases h : a = b <;> simp [toggle,h]

noncomputable def weight (P : Prop) : ℕ := by classical exact if P then 1 else 0

theorem sum_weight (P : B → Prop) [DecidablePred P] : ∑ b, weight (P b) = (univ.filter P).card := by
  calc
    _ = ∑ b, (if P b then 1 else 0) := sum_congr rfl fun b _ => by by_cases h : P b <;> simp [weight,h]
    _ = _ := Finset.sum_boole (R := ℕ) P univ

theorem active_card (π : B → I) (onto : Function.Surjective π) :
    letI := Classical.decEq I
    let deg (i : I) := (univ.filter (fun b => π b = i)).card
    (univ.filter (fun b => 1 < deg (π b))).card + 2 * Fintype.card I ≤ 2 * Fintype.card B := by
  classical
  dsimp only
  let deg (i : I) := (univ.filter (fun b => π b = i)).card
  let big := univ.filter (fun i => 1 < deg i)
  have hbig := sum_card_fiberwise_eq_card_filter (univ : Finset B) big π
  have htot := sum_card_fiberwise_eq_card_filter (univ : Finset B) univ π
  change ∑ i ∈ big, deg i = _ at hbig
  change ∑ i, deg i = _ at htot
  simp at htot
  have hsum : (∑ i, ((if 1 < deg i then deg i else 0) + 2)) ≤ ∑ i, 2 * deg i := by
    apply sum_le_sum
    intro i _
    obtain ⟨b,hb⟩ := onto i
    have hd : 0 < deg i := card_pos.mpr ⟨b,by simp [hb]⟩
    split <;> omega
  rw [sum_add_distrib, ← sum_filter, ← mul_sum, htot] at hsum
  change (∑ i ∈ big, deg i) + _ ≤ _ at hsum
  rw [hbig] at hsum
  simpa [big,deg,mul_comm] using hsum

omit [Fintype B] [Fintype I] in
theorem insensitive (π : B → I) (base : B → Bool) (P : (B → Bool) → Prop)
    (rep : ∀ w, P w ↔ ∃ c : I → Bool, w = fun b => Bool.xor (base b) (c (π b)))
    (b : B) (single : ∀ a, π a = π b → a = b) (w : B → Bool) : P w ↔ P (toggle b w) := by
  classical
  have plus (v : B → Bool) (hv : P v) : P (toggle b v) := by
    obtain ⟨c,rfl⟩ := (rep v).mp hv
    apply (rep _).mpr
    refine ⟨fun i => if i = π b then !c i else c i,?_⟩
    funext a
    rw [toggle_apply]
    by_cases hab : a = b
    · subst a
      simp
    · have hq : π a ≠ π b := fun h => hab (single a h)
      simp [hab,hq]
  refine ⟨plus w,fun h => ?_⟩
  have hh := plus (toggle b w) h
  rwa [show toggle b (toggle b w) = w from (toggle b).left_inv w] at hh

variable [DecidableEq B]

theorem count_affine (π : B → I) (base : B → Bool) (P : (B → Bool) → Prop)
    (rep : ∀ w, P w ↔ ∃ c : I → Bool, w = fun b => Bool.xor (base b) (c (π b))) :
    ∑ w, weight (P w) ≤ 2 ^ Fintype.card I := by
  classical
  rw [sum_weight]
  let code (c : I → Bool) (b : B) := Bool.xor (base b) (c (π b))
  have hset : univ.filter P = univ.image code := by ext w; simp [rep,code,eq_comm]
  rw [hset]
  simpa using (card_image_le (s := (univ : Finset (I → Bool))) (f := code))

theorem bound_entire (b : B) (P : (B → Bool) → Prop) :
    (∑ w, weight (¬ (P w ↔ P (toggle b w)))) ≤ 2 * ∑ w, weight (P w) := by
  classical
  calc
    _ ≤ ∑ w, (weight (P w) + weight (P (toggle b w))) := by
      apply sum_le_sum
      intro w _
      by_cases h : P w <;> by_cases h' : P (toggle b w) <;> simp [h,h',weight]
    _ = _ := by rw [sum_add_distrib, (toggle b).sum_comp (fun w => weight (P w))]; omega

theorem sensitivity (π : B → I) (onto : Function.Surjective π) (base : B → Bool)
    (P : (B → Bool) → Prop) (rep : ∀ w, P w ↔ ∃ c : I → Bool, w = fun b => Bool.xor (base b) (c (π b))) :
    ∑ b : B, ∑ w, weight (¬ (P w ↔ P (toggle b w))) ≤ 2 * 2 ^ Fintype.card B := by
  classical
  let deg (i : I) := (univ.filter (fun b => π b = i)).card
  let A := univ.filter (fun b => 1 < deg (π b))
  have hc := active_card π onto
  change A.card + 2 * Fintype.card I ≤ 2 * Fintype.card B at hc
  have hle := Fintype.card_le_of_surjective π onto
  have hd : A.card ≤ 2 ^ (Fintype.card B - Fintype.card I) := by
    have pow' (n : ℕ) : 2*n ≤ 2^n := by
      induction n with
      | zero => simp
      | succ n ih => cases n with
        | zero => decide
        | succ n => rw [pow_succ]; omega
    have := pow' (Fintype.card B - Fintype.card I)
    omega
  calc
    _ ≤ ∑ b : B, (if 1 < deg (π b) then 2 * 2^Fintype.card I else 0) := by
      apply sum_le_sum
      intro b _
      split_ifs with h
      · exact (bound_entire b P).trans (Nat.mul_le_mul_left _ (count_affine π base P rep))
      · have single (a : B) (ha : π a = π b) : a = b := by
          by_contra hne
          apply h
          apply Finset.one_lt_card.mpr
          exact ⟨a,by simp [ha],b,by simp,hne⟩
        apply le_of_eq
        apply sum_eq_zero
        intro w _
        exact ite_eq_right (not_not_intro (insensitive π base P rep b single w))
    _ = A.card * (2 * 2 ^ Fintype.card I) := by rw [← sum_filter]; simp [A]
    _ ≤ 2 ^ (Fintype.card B - Fintype.card I) * (2 * 2 ^ Fintype.card I) := Nat.mul_le_mul_right _ hd
    _ = _ := by rw [mul_left_comm, ← pow_add,Nat.sub_add_cancel hle]

end BlockUpper

end

section

namespace BlockUpper
open Finset

variable {n k N h m : ℕ}

theorem average_move {B : Type} [Fintype B] [DecidableEq B] [Nonempty B] (budget : ℕ)
    (D : B → (B → Bool) → ℕ) (hD : ∑ b, ∑ w, D b w ≤ budget * 2 ^ Fintype.card B) :
    ∃ b w, Fintype.card B * D b w ≤ budget := by
  classical
  by_contra! hn
  have lt : (∑ _ : B, ∑ _ : B → Bool, budget) < ∑ b : B, ∑ w : B → Bool, Fintype.card B * D b w := by
    apply sum_lt_sum_of_nonempty univ_nonempty
    intro b _
    apply sum_lt_sum_of_nonempty univ_nonempty
    exact fun w _ => hn b w
  have heq : (∑ b : B, ∑ w : B → Bool, Fintype.card B * D b w) =
      Fintype.card B * ∑ b, ∑ w, D b w := by simp only [mul_sum]
  rw [heq] at lt
  simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul] at lt
  change Fintype.card B * (2 ^ Fintype.card B * budget) < _ at lt
  rw [mul_comm (2 ^ Fintype.card B) budget] at lt
  exact (not_lt_of_ge (Nat.mul_le_mul_left _ hD)) lt

theorem upper (g : Fin n → Fin k) (hN : 5 ≤ N) (grp : Fin k)
    (hsize : (univ.filter (fun v => g v = grp)).card = N)
    (bank : Fin m → SimpleGraph (Fin n ⊕ Fin h)) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∃ x y, Different g x y ∧
      N * (univ.filter (fun j => decide (Yes g (bank j) x) ≠ decide (Yes g (bank j) y))).card ≤ 2*m := by
  classical
  let B := Fiber g grp
  have hB : Fintype.card B = N := by simpa [B,Fiber,Fintype.card_subtype] using hsize
  have hn : 1 < Fintype.card B := by omega
  have : Nontrivial B := Fintype.one_lt_card_iff_nontrivial.mp hn
  let P (j : Fin m) (w : B → Bool) := Yes g (bank j) (embed g grp w)
  let t (j : Fin m) (b : B) (w : B → Bool) := weight (¬ (P j w ↔ P j (toggle b w)))
  have ht (j : Fin m) : ∑ b : B, ∑ w : B → Bool, t j b w ≤ 2 * 2 ^ Fintype.card B := by
    by_cases he : ∃ w, P j w
    · obtain ⟨I,inst,π,onto,base,rep⟩ := projected g grp (bank j) he
      exact sensitivity π onto base (P j) rep
    · push Not at he
      simp [t,he,weight]
  let D (b : B) (w : B → Bool) := ∑ j, t j b w
  have htot : ∑ b : B, ∑ w : B → Bool, D b w ≤ (2*m) * 2^Fintype.card B := by
    calc
      _ = ∑ j : Fin m, ∑ b : B, ∑ w : B → Bool, t j b w := by
        unfold D
        conv_lhs => enter [2,b]; rw [sum_comm]
        rw [sum_comm]
      _ ≤ ∑ _ : Fin m, 2*2^Fintype.card B := sum_le_sum fun j _ => ht j
      _ = _ := by simp; ring
  obtain ⟨b,w,hbw⟩ := average_move (2*m) D htot
  obtain ⟨a,hab⟩ := Fintype.exists_ne_of_one_lt_card hn b
  refine ⟨embed g grp w,embed g grp (toggle b w),?_,?_⟩
  · refine ⟨b.1,a.1,b.2.trans a.2.symm,?_⟩
    have emb (z : B → Bool) (v : B) : embed g grp z v.1 = z v := by simp [embed,v.2]
    simp only [emb,toggle_apply,hab,↓reduceIte]
    cases w b <;> cases w a <;> decide
  · rw [hB] at hbw
    convert hbw using 2
    unfold D t
    rw [sum_weight]
    congr 1
    ext j
    simp [P]

end BlockUpper

end

section

namespace BlockLower
open Finset

theorem cycle_soluble {G : Type*} [AddCommGroup G] {d : ℕ} (req : Fin d → G) :
    (∃ phase : Fin d → G, ∀ i, phase (finRotate d i) - phase i = req i) ↔
      ∑ i, req i = 0 := by
  constructor
  · rintro ⟨phase, heq⟩
    calc
      ∑ i, req i = (∑ i, phase (finRotate d i)) - ∑ i, phase i := by
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun i _ => (heq i).symm
      _ = 0 := by rw [Equiv.sum_comp (finRotate d) phase, sub_self]
  · intro total
    cases d with
    | zero => exact ⟨fun i => i.elim0, fun i => i.elim0⟩
    | succ d =>
      let ext (j : ℕ) : G := if h : j < d+1 then req ⟨j,h⟩ else 0
      let integral (i : ℕ) : G := ∑ j ∈ range i, ext j
      have opened (i : Fin (d+1)) : integral (i.val+1) = integral i.val + req i := by
        simp only [integral, sum_range_succ, ext, dite_eq_left i.isLt, Fin.eta]
      have closed : integral (d+1) = 0 := by
        rw [show integral (d+1) = ∑ i : Fin (d+1), ext i.val from
          (Fin.sum_univ_eq_sum_range ext _).symm]
        have as_eq : (∑ i : Fin (d+1), ext i.val) = ∑ i, req i := by
          exact sum_congr rfl (fun i _ => by simp only [ext,dite_eq_left i.isLt,Fin.eta])
        exact as_eq.trans total
      refine ⟨fun i => integral i.val, fun i => ?_⟩
      by_cases hi : i = Fin.last d
      · subst i
        have first : integral 0 = 0 := by simp [integral]
        have last : integral (d+1) = integral d + req (Fin.last d) := opened (Fin.last d)
        simp only [finRotate_last, Fin.val_zero, Fin.val_last, first]
        rw [sub_eq_iff_eq_add, add_comm]
        exact closed.symm.trans last
      · change integral (finRotate (d+1) i).val - integral i.val = req i
        rw [coe_finRotate_of_ne_last hi, opened, add_sub_cancel_left]

end BlockLower

end

section

namespace BlockLower
open Finset

abbrev OrderedPair (N : ℕ) := {p : Fin N × Fin N // p.1 ≠ p.2}

def bit (b : Bool) : ZMod 2 := if b then 1 else 0

theorem ordered_pair_card (N : ℕ) : Fintype.card (OrderedPair N) = N*(N-1) := by
  rw [Fintype.card_subtype]
  have e : (univ.filter fun p : Fin N × Fin N => p.1 ≠ p.2) =
      (univ : Finset (Fin N)).offDiag := by
    ext p
    simp [mem_offDiag]
  rw [e,offDiag_card,card_univ,Fintype.card_fin,Nat.mul_sub_left_distrib,Nat.mul_one]

private def ones {N : ℕ} (z : Fin N → Bool) := univ.filter (fun i => z i = true)
private def zeros {N : ℕ} (z : Fin N → Bool) := univ.filter (fun i => z i ≠ true)

private theorem cross_card {N : ℕ} (z : Fin N → Bool) :
    (univ.filter (fun p : OrderedPair N => z p.val.1 ≠ z p.val.2)).card =
      2*(ones z).card*(zeros z).card := by
  classical
  let cross := univ.filter (fun p : OrderedPair N => z p.val.1 ≠ z p.val.2)
  let erase : OrderedPair N ↪ Fin N × Fin N := ⟨Subtype.val,Subtype.val_injective⟩
  let a := ones z
  let b := zeros z
  have union : cross.map erase = (a.product b) ∪ (b.product a) := by
    ext p
    constructor
    · intro hp
      obtain ⟨⟨⟨i,j⟩,distinct⟩,hz,rfl⟩ := mem_map.mp hp
      have bits : z i ≠ z j := (mem_filter.mp hz).2
      cases hi : z i <;> cases hj : z j <;>
        simp_all [erase,a,b,ones,zeros,mem_product]
    · intro hp
      have hz : z p.1 ≠ z p.2 := by
        rcases p with ⟨i,j⟩
        cases hi : z i <;> cases hj : z j <;>
          simp_all [a,b,ones,zeros,mem_product]
      exact mem_map.mpr ⟨⟨p,fun e => hz (congrArg z e)⟩,mem_filter.mpr ⟨mem_univ _,hz⟩,rfl⟩
  have separate : Disjoint (a.product b) (b.product a) := by
    refine disjoint_left.mpr (fun p h₁ h₂ => ?_)
    exact (mem_filter.mp (mem_product.mp h₂).1).2 (mem_filter.mp (mem_product.mp h₁).1).2
  calc
    cross.card = (cross.map erase).card := (card_map _).symm
    _ = a.card*b.card + b.card*a.card := by
      rw [union,card_union_of_disjoint separate]
      exact congrArg₂ (· + ·) (Finset.card_product a b) (Finset.card_product b a)
    _ = 2*a.card*b.card := by ring

private theorem enough_counts {a b N : ℕ} (hN : 5 ≤ N) (ha : 0 < a) (hb : 0 < b)
    (total : a+b = N) : 2*(N-1) ≤ 2*a*b ∧ 2*(N-1) ≤ N*(N-1)-2*a*b := by
  constructor
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
    obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
    rw [show N-1 = u+v+1 by omega]
    nlinarith only [Nat.zero_le (u*v)]
  · by_cases equal : N = 5
    · subst N
      have range : a ≤ 4 := by omega
      rw [show b = 5-a by omega]
      interval_cases a <;> decide
    · have six : 6 ≤ N := by omega
      have cast_total : (a : ℤ)+(b : ℤ) = (N : ℤ) := by exact_mod_cast total
      have square := congrArg (fun r : ℤ => r*r) cast_total
      have product : 4*a*b ≤ N*N := by
        have bound : (4 : ℤ)*a*b ≤ (N : ℤ)*N := by
          nlinarith only [square,sq_nonneg ((a : ℤ)-b)]
        exact_mod_cast bound
      obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le six
      have pred : N-1 = u+5 := by omega
      apply Nat.le_sub_of_add_le
      rw [pred,hu]
      rw [hu] at product
      nlinarith only [product, Nat.zero_le (u*u), Nat.zero_le u]

theorem pair_slice_count {N : ℕ} (hN : 5 ≤ N) (z : Fin N → Bool)
    (different : ∃ i j, z i ≠ z j) (offset : ZMod 2) :
    2 * Fintype.card (OrderedPair N) ≤ N * (univ.filter (fun p : OrderedPair N =>
      bit (Bool.xor (z p.val.1) (z p.val.2)) + offset = 1)).card := by
  classical
  let a := ones z
  let b := zeros z
  have total : a.card+b.card = N := by
    simpa [a,b,ones,zeros] using
      card_filter_add_card_filter_not (s := (univ : Finset (Fin N))) (fun i => z i = true)
  obtain ⟨i,j,different⟩ := different
  have nonemptyA : 0 < a.card := by
    apply card_pos.mpr
    cases hi : z i <;> cases hj : z j <;> simp_all [a,ones,Finset.Nonempty]
    all_goals first | exact ⟨i,hi⟩ | exact ⟨j,hj⟩
  have nonemptyB : 0 < b.card := by
    apply card_pos.mpr
    cases hi : z i <;> cases hj : z j <;> simp_all [b,zeros,Finset.Nonempty]
    all_goals first | exact ⟨i,hi⟩ | exact ⟨j,hj⟩
  obtain ⟨lower,upper⟩ := enough_counts hN nonemptyA nonemptyB total
  let hit (p : OrderedPair N) := z p.val.1 ≠ z p.val.2
  have cross : (univ.filter hit).card = 2*a.card*b.card := cross_card z
  have same : (univ.filter (fun p => ¬hit p)).card = N*(N-1)-2*a.card*b.card := by
    have eq := card_filter_add_card_filter_not (s := (univ : Finset (OrderedPair N))) hit
    rw [cross,card_univ,ordered_pair_card] at eq
    omega
  have shifts : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by
    intro t
    fin_cases t <;> first | exact Or.inl rfl | exact Or.inr rfl
  have bound : 2*(N-1) ≤ (univ.filter (fun p : OrderedPair N =>
      bit (Bool.xor (z p.val.1) (z p.val.2)) + offset = 1)).card := by
    rcases shifts offset with rfl | rfl
    · have e : (univ.filter (fun p : OrderedPair N => bit (Bool.xor (z p.val.1) (z p.val.2)) + 0 = 1)) =
          univ.filter hit := by
        ext p
        cases hi : z p.val.1 <;> cases hj : z p.val.2 <;> simp [hit,bit,hi,hj]
      rwa [e,cross]
    · have e : (univ.filter (fun p : OrderedPair N => bit (Bool.xor (z p.val.1) (z p.val.2)) + 1 = 1)) =
          univ.filter (fun p => ¬hit p) := by
        ext p
        cases hi : z p.val.1 <;> cases hj : z p.val.2 <;> simp [hit,bit,hi,hj]
      rwa [e,same]
  calc
    2 * Fintype.card (OrderedPair N) = N*(2*(N-1)) := by rw [ordered_pair_card]; ring
    _ ≤ _ := Nat.mul_le_mul_left N bound

end BlockLower

end

section

namespace BlockLower
open Finset

theorem count_slices {I P : Type} [Fintype I] [DecidableEq I] [Fintype P] (default : P)
    (i0 : I) (N : ℕ) (accept : (I → P) → Prop) [DecidablePred accept]
    (every : ∀ x : I → P, 2 * Fintype.card P ≤ N * (univ.filter (fun a : P => accept (Function.update x i0 a))).card) :
    2 * Fintype.card (I → P) ≤ N * (univ.filter accept).card := by
  classical
  let F (p : (I → P) × P) := (Function.update p.1 i0 p.2, p.1 i0)
  have inv (p : (I → P) × P) : F (F p) = p := by
    rcases p with ⟨x,a⟩
    simp [F,Function.update_idem]
  let e : (I → P) × P ≃ (I → P) × P := ⟨F,F,inv,inv⟩
  let z (x : I → P) : ℕ := if accept x then 1 else 0
  let f (p : (I → P) × P) := z p.1
  have row (x : I → P) : (univ.filter (fun a : P => accept (Function.update x i0 a))).card =
      ∑ a : P, z (Function.update x i0 a) := by
    exact (sum_boole (R := ℕ) (fun a => accept (Function.update x i0 a)) univ).symm
  have double : (∑ x : I → P, ∑ a : P, z (Function.update x i0 a)) =
      Fintype.card P * (univ.filter accept).card := by
    calc
      _ = ∑ p : (I → P) × P, f (e p) := (Fintype.sum_prod_type _).symm
      _ = ∑ p : (I → P) × P, f p := e.sum_comp f
      _ = ∑ x : I → P, ∑ _ : P, z x := Fintype.sum_prod_type _
      _ = _ := by
        simp only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,← mul_sum]
        exact congrArg (Fintype.card P * ·) (sum_boole (R := ℕ) accept univ)
  have h := sum_le_sum (s := (univ : Finset (I → P))) (fun x _ => every x)
  simp only [row,← mul_sum,double,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at h
  have h' : Fintype.card P * (2 * Fintype.card (I → P)) ≤ Fintype.card P * (N * (univ.filter accept).card) := by
    simpa only [mul_left_comm,mul_comm,mul_assoc] using h
  let : Nonempty P := ⟨default⟩
  exact Nat.le_of_mul_le_mul_left h' Fintype.card_pos

end BlockLower

end

section

namespace BlockLower

open Function

abbrev Used {n k : ℕ} (g : Fin n → Fin k) := {i : Fin k // ∃ v, g v = i}

theorem exists_slots {n k N : ℕ} (g : Fin n → Fin k)
    (size : ∀ i : Fin k, (Finset.univ.filter fun v => g v = i).card ≤ N) :
    ∃ names : Used g → Fin N → Fin n,
      (∀ i a, g (names i a) = i.val) ∧
      (∀ i v, g v = i.val → ∃ a, names i a = v) := by
  classical
  have fits (i : Used g) : Fintype.card {v : Fin n // g v = i.val} ≤ N := by
    simpa only [Fintype.card_subtype] using size i.val
  let e (i : Used g) := Fintype.equivFin {v : Fin n // g v = i.val}
  let first (i : Used g) : {v : Fin n // g v = i.val} :=
    ⟨i.property.choose, i.property.choose_spec⟩
  let name (i : Used g) (a : Fin N) : {v : Fin n // g v = i.val} :=
    if h : a.val < Fintype.card {v : Fin n // g v = i.val} then (e i).symm ⟨a.val, h⟩
    else first i
  refine ⟨fun i a => (name i a).val, fun i a => (name i a).property, ?_⟩
  intro i v hv
  let slot := e i ⟨v, hv⟩
  refine ⟨⟨slot.val, lt_of_lt_of_le slot.isLt (fits i)⟩, ?_⟩
  change (if h : slot.val < Fintype.card {v : Fin n // g v = i.val}
      then (e i).symm ⟨slot.val, h⟩ else first i).val = v
  rw [dite_eq_left slot.isLt]
  exact congrArg Subtype.val ((e i).symm_apply_apply ⟨v, hv⟩)

def cycleGraph {n d : ℕ} (left right : Fin d → Fin n)
    (apart : ∀ i j, left i ≠ right j) : SimpleGraph (Fin n ⊕ Fin 0) where
  Adj u v := ∃ i, (u = .inl (left i) ∧ v = .inl (right (finRotate d i))) ∨
                  (v = .inl (left i) ∧ u = .inl (right (finRotate d i)))
  symm := ⟨by
    rintro u v ⟨i, h⟩
    exact ⟨i, h.symm⟩⟩
  loopless := ⟨by
    rintro u ⟨i, ⟨hl, hr⟩ | ⟨hl, hr⟩⟩ <;>
      exact apart i _ (Sum.inl.inj (hl.symm.trans hr))⟩

theorem cycleGraph_matching {n d : ℕ} (left right : Fin d → Fin n)
    (apart : ∀ i j, left i ≠ right j)
    (linj : Injective left) (rinj : Injective right) :
    ∀ u v w, (cycleGraph left right apart).Adj u v →
      (cycleGraph left right apart).Adj u w → v = w := by
  rintro u v w ⟨i, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩ ⟨j, ⟨hu', hw⟩ | ⟨hw, hu'⟩⟩
  · have e := linj (Sum.inl.inj (hu.symm.trans hu'))
    subst j
    exact hv.trans hw.symm
  · exact (apart i _ (Sum.inl.inj (hu.symm.trans hu'))).elim
  · exact (apart j _ (Sum.inl.inj (hu'.symm.trans hu))).elim
  · have e := (finRotate d).injective (rinj (Sum.inl.inj (hu.symm.trans hu')))
    subst j
    exact hv.trans hw.symm

theorem cycleGraph_colors {n d : ℕ} (left right : Fin d → Fin n)
    (apart : ∀ i j, left i ≠ right j) (f : (Fin n ⊕ Fin 0) → Bool) :
    (∀ u v, (cycleGraph left right apart).Adj u v → f u ≠ f v) ↔
      ∀ i, f (.inl (left i)) ≠ f (.inl (right (finRotate d i))) := by
  constructor
  · intro h i
    exact h _ _ ⟨i, Or.inl ⟨rfl, rfl⟩⟩
  · rintro h u v ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact h i
    · exact (h i).symm

end BlockLower

end

section

namespace BlockLower

open Function

def Yes {n k h : ℕ} (g : Fin n → Fin k) (J : SimpleGraph (Fin n ⊕ Fin h))
    (x : Fin n → Bool) : Prop :=
  ∃ (flip : Fin k → Bool) (f : (Fin n ⊕ Fin h) → Bool),
    (∀ v : Fin n, f (Sum.inl v) = Bool.xor (x v) (flip (g v))) ∧
      ∀ u v, J.Adj u v → f u ≠ f v

private theorem bit_range (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem bit_onto : Surjective bit := by
  intro a
  rcases bit_range a with h | h
  · exact ⟨false, h.symm⟩
  · exact ⟨true, h.symm⟩

private theorem edge_diff (a b p q : Bool) :
    Bool.xor a p ≠ Bool.xor b q ↔
      bit q - bit p = 1 + bit a + bit b := by
  revert a b p q
  decide +kernel

theorem zero_diff (a b : ZMod 2) :
    (decide (a = 0) ≠ decide (b = 0)) ↔ a - b = 1 := by
  rcases bit_range a with rfl | rfl <;> rcases bit_range b with rfl | rfl <;> decide

theorem cycle_yes {n k d : ℕ} (g : Fin n → Fin k) (group : Fin d → Fin k)
    (left right : Fin d → Fin n) (apart : ∀ i j, left i ≠ right j)
    (distinct : Injective group)
    (gl : ∀ i, g (left i) = group i) (gr : ∀ i, g (right i) = group i)
    (x : Fin n → Bool) :
    Yes g (cycleGraph left right apart) x ↔
      ∑ i, (1 + bit (x (left i)) + bit (x (right i))) = 0 := by
  classical
  let req (i : Fin d) :=
    1 + bit (x (left i)) + bit (x (right (finRotate d i)))
  have rotated : (∑ i : Fin d, req i) =
      ∑ i : Fin d, (1 + bit (x (left i)) + bit (x (right i))) := by
    simp only [req, Finset.sum_add_distrib]
    rw [Equiv.sum_comp (finRotate d) (fun i => bit (x (right i)))]
  rw [← rotated, ← cycle_soluble req]
  constructor
  · rintro ⟨flip, f, hterm, hadj⟩
    refine ⟨fun i => bit (flip (group i)), fun i => ?_⟩
    have h := (cycleGraph_colors left right apart f).mp hadj i
    rw [hterm, hterm, gl, gr] at h
    exact (edge_diff _ _ _ _).mp h
  · rintro ⟨phase, hphase⟩
    choose p hp using fun i => bit_onto (phase i)
    let flip := Function.extend group p (fun _ => false)
    let f : (Fin n ⊕ Fin 0) → Bool :=
      Sum.elim (fun v => Bool.xor (x v) (flip (g v))) Fin.elim0
    refine ⟨flip, f, fun _ => rfl, (cycleGraph_colors left right apart f).mpr ?_⟩
    intro i
    change Bool.xor (x (left i)) (flip (g (left i))) ≠
      Bool.xor (x (right (finRotate d i))) (flip (g (right (finRotate d i))))
    rw [gl, gr]
    apply (edge_diff _ _ _ _).mpr
    simpa [flip, distinct.extend_apply, hp, req] using hphase i

end BlockLower

end

section

namespace BlockLower

open Function

def score {G T : Type*} [Fintype G] [DecidableEq T]
    (left right : G → T) (x : T → Bool) : ZMod 2 :=
  ∑ i, if left i ≠ right i then 1 + bit (x (left i)) + bit (x (right i)) else 0

private theorem score_change_local (a b c d : Bool) :
    (1 + bit a + bit b) - (1 + bit c + bit d) =
      bit (Bool.xor (Bool.xor a c) (Bool.xor b d)) := by
  revert a b c d
  decide +kernel

theorem score_change {G T : Type*} [Fintype G] [DecidableEq T]
    (left right : G → T) (x y : T → Bool) :
    score left right x - score left right y =
      ∑ i, bit (Bool.xor (Bool.xor (x (left i)) (y (left i)))
        (Bool.xor (x (right i)) (y (right i)))) := by
  rw [score, score, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : left i ≠ right i
  · simpa only [ite_eq_left h] using
      score_change_local (x (left i)) (x (right i)) (y (left i)) (y (right i))
  · have eq : left i = right i := not_ne_iff.mp h
    simp [eq, bit]

open Classical in
theorem exists_sample_graph {n k : ℕ} (g : Fin n → Fin k)
    (left right : Used g → Fin n)
    (gl : ∀ i, g (left i) = i.val) (gr : ∀ i, g (right i) = i.val) :
    ∃ J : SimpleGraph (Fin n ⊕ Fin 0),
      (∀ u v w, J.Adj u v → J.Adj u w → v = w) ∧
      ∀ x, Yes g J x ↔ score left right x = 0 := by
  classical
  let Active := {i : Used g // left i ≠ right i}
  let d := Fintype.card Active
  let idx : Fin d ≃ Active := (Fintype.equivFin Active).symm
  let l (j : Fin d) := left (idx j).val
  let r (j : Fin d) := right (idx j).val
  let group (j : Fin d) := (idx j).val.val
  have apart (i j : Fin d) : l i ≠ r j := by
    intro h
    have eq : (idx i).val = (idx j).val :=
      Subtype.ext ((gl (idx i).val).symm.trans ((congrArg g h).trans (gr (idx j).val)))
    change left (idx i).val = right (idx j).val at h
    rw [← eq] at h
    exact (idx i).property h
  have ginj : Injective group := fun _ _ h =>
    idx.injective (Subtype.ext (Subtype.ext h))
  have linj : Injective l := fun i j h =>
    ginj ((gl (idx i).val).symm.trans ((congrArg g h).trans (gl (idx j).val)))
  have rinj : Injective r := fun i j h =>
    ginj ((gr (idx i).val).symm.trans ((congrArg g h).trans (gr (idx j).val)))
  refine ⟨cycleGraph l r apart, cycleGraph_matching l r apart linj rinj, fun x => ?_⟩
  rw [cycle_yes g group l r apart ginj (fun i => gl (idx i).val) (fun i => gr (idx i).val) x]
  have sumEq : (∑ i, (1 + bit (x (l i)) + bit (x (r i)))) = score left right x := by
    unfold score
    rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter]
    rw [Finset.subtype_univ]
    exact Equiv.sum_comp idx (fun i => 1 + bit (x (left i.val)) + bit (x (right i.val)))
  rw [sumEq]

end BlockLower

end

section

namespace BlockLower

open Finset

open Classical in
theorem sampling_offset {I : Type} [Fintype I] [DecidableEq I] {N : ℕ}
    (hN : 5 ≤ N) (z : I → Fin N → Bool) (i0 : I) (different : ∃ a b, z i0 a ≠ z i0 b) :
    2 * Fintype.card (I → OrderedPair N) ≤ N *
      (univ.filter (fun s : I → OrderedPair N => (∑ i,
        bit (Bool.xor (z i (s i).val.1) (z i (s i).val.2))) = 1)).card := by
  classical
  let localValue (i : I) (p : OrderedPair N) := bit (Bool.xor (z i p.val.1) (z i p.val.2))
  let accept (s : I → OrderedPair N) := (∑ i, localValue i (s i)) = 1
  obtain ⟨a, b, different⟩ := different
  let default : OrderedPair N := ⟨(a, b), fun h => different (congrArg (z i0) h)⟩
  change 2 * Fintype.card (I → OrderedPair N) ≤ N * (univ.filter accept).card
  apply count_slices default i0 N accept
  intro s
  let offset := ∑ i ∈ univ.erase i0, localValue i (s i)
  have sumEq (p : OrderedPair N) :
      (∑ i, localValue i (Function.update s i0 p i)) = localValue i0 p + offset := by
    calc
      _ = (∑ i ∈ univ.erase i0, localValue i (Function.update s i0 p i)) +
          localValue i0 (Function.update s i0 p i0) :=
        (univ.sum_erase_add _ (mem_univ i0)).symm
      _ = _ := by
        rw [Function.update_self, add_comm]
        congr 1
        exact sum_congr rfl (fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1])
  have testEq : (univ.filter (fun p : OrderedPair N => accept (Function.update s i0 p))) =
      univ.filter (fun p => localValue i0 p + offset = 1) := by
    ext p
    simp only [mem_filter, mem_univ, true_and, accept, sumEq]
  rw [testEq]
  exact pair_slice_count hN (z i0) ⟨a, b, different⟩ offset

end BlockLower

end

section

namespace BlockLower

open Finset

abbrev SlotSamples {n k : ℕ} (g : Fin n → Fin k) (N : ℕ) :=
  Used g → OrderedPair N

private theorem different_local (a b c d : Bool) :
    ¬ ((a = b) ↔ (c = d)) ↔ Bool.xor a c ≠ Bool.xor b d := by
  revert a b c d
  decide +kernel

open Classical in
private theorem card_filter_reindex {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (p : α → Prop) (q : β → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ a, p a ↔ q (e a)) :
    (univ.filter p).card = (univ.filter q).card := by
  calc
    _ = Fintype.card {a // p a} := (Fintype.card_subtype _).symm
    _ = Fintype.card {b // q b} := Fintype.card_congr (e.subtypeEquiv h)
    _ = _ := Fintype.card_subtype _

open Classical in
theorem matching_bank {n k N : ℕ} (hN : 5 ≤ N) (g : Fin n → Fin k)
    (size : ∀ i : Fin k, (univ.filter fun v => g v = i).card ≤ N) :
    ∃ m : ℕ, 0 < m ∧ ∃ bank : Fin m → SimpleGraph (Fin n ⊕ Fin 0),
      (∀ j u v w, (bank j).Adj u v → (bank j).Adj u w → v = w) ∧
      ∀ x y : Fin n → Bool,
        (∃ u v : Fin n, g u = g v ∧ ¬ ((x u = x v) ↔ (y u = y v))) →
        2 * m ≤ N *
          (univ.filter (fun j => decide (Yes g (bank j) x) ≠ decide (Yes g (bank j) y))).card := by
  classical
  obtain ⟨names, hnames, covers⟩ := exists_slots g size
  let L (s : SlotSamples g N) (i : Used g) := names i (s i).val.1
  let R (s : SlotSamples g N) (i : Used g) := names i (s i).val.2
  choose graph matching truth using fun s : SlotSamples g N =>
    exists_sample_graph g (L s) (R s) (fun i => hnames i _) (fun i => hnames i _)
  let m := Fintype.card (SlotSamples g N)
  let e : Fin m ≃ SlotSamples g N := (Fintype.equivFin _).symm
  have pos : 0 < m := by
    refine Fintype.card_pos_iff.mpr ⟨fun _ => ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩⟩
    exact fun h => by simpa using congrArg Fin.val h
  refine ⟨m, pos, fun j => graph (e j), fun j => matching (e j), ?_⟩
  rintro x y ⟨u, v, groupEq, changed⟩
  let z (i : Used g) (a : Fin N) := Bool.xor (x (names i a)) (y (names i a))
  have zNonconstant : ∃ i a b, z i a ≠ z i b := by
    let i : Used g := ⟨g u, ⟨u, rfl⟩⟩
    obtain ⟨a, ha⟩ := covers i u rfl
    obtain ⟨b, hb⟩ := covers i v groupEq.symm
    exact ⟨i, a, b, by simpa only [z, ha, hb] using (different_local _ _ _ _).mp changed⟩
  let hit (s : SlotSamples g N) :=
    (∑ i, bit (Bool.xor (z i (s i).val.1) (z i (s i).val.2))) = 1
  have hit_iff (s : SlotSamples g N) :
      (decide (Yes g (graph s) x) ≠ decide (Yes g (graph s) y)) ↔ hit s := by
    have booleq (w : Fin n → Bool) :
        decide (Yes g (graph s) w) = decide (score (L s) (R s) w = 0) := by
      apply Bool.eq_iff_iff.mpr
      simpa only [decide_eq_true_eq] using truth s w
    rw [booleq x, booleq y, zero_diff, score_change]
  have cardEq : (univ.filter (fun j : Fin m => decide (Yes g (graph (e j)) x) ≠
      decide (Yes g (graph (e j)) y))).card = (univ.filter hit).card :=
    card_filter_reindex e _ _ (fun j => hit_iff (e j))
  rw [cardEq]
  obtain ⟨i, a, b, h⟩ := zNonconstant
  exact sampling_offset hN z i ⟨a, b, h⟩

end BlockLower

end

section

namespace BlockLower

open Finset

theorem posted_lower : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n k N : Nat, 5 ≤ N → ∀ g : Fin n → Fin k,
  let V := Fin n
  let size := fun i : Fin k => (Finset.univ.filter (fun v : V => g v = i)).card
  (∀ i, size i ≤ N) → (∃ i, size i = N) →
  let different := fun (x y : V → Bool) =>
    ∃ u v : V, g u = g v ∧ ¬ ((x u = x v) ↔ (y u = y v))
  let yes := fun {h : Nat} (J : SimpleGraph (V ⊕ Fin h)) (x : V → Bool) =>
    ∃ (flip : Fin k → Bool) (f : (V ⊕ Fin h) → Bool),
      (∀ v : V, f (Sum.inl v) = Bool.xor (x v) (flip (g v))) ∧
      ∀ u v, J.Adj u v → f u ≠ f v
  let dist := fun {h m : Nat} (bank : Fin m → SimpleGraph (V ⊕ Fin h)) (x y : V → Bool) =>
    (Finset.univ.filter (fun j => decide (yes (bank j) x) ≠ decide (yes (bank j) y))).card
  (∃ m : Nat, 0 < m ∧ ∃ bank : Fin m → SimpleGraph (V ⊕ Fin 0),
    (∀ j u v w, (bank j).Adj u v → (bank j).Adj u w → v = w) ∧
    ∀ x y : V → Bool, different x y → 2*m ≤ N * dist bank x y)) := by
  classical
  intro n k N hN g
  dsimp only
  intro fits _
  have fit (i : Fin k) : (univ.filter fun v : Fin n => g v = i).card ≤ N := by
    simpa only [filter_congr_decidable univ (fun v : Fin n => g v = i)
      (fun _ => Classical.propDecidable _)] using fits i
  obtain ⟨m, pos, bank, matching, lower⟩ := matching_bank hN g fit
  refine ⟨m, pos, bank, matching, fun x y diff => ?_⟩
  let differs (j : Fin m) : Prop :=
    decide (Yes g (bank j) x) ≠ decide (Yes g (bank j) y)
  change 2 * m ≤ N * (@Finset.filter _ differs (fun _ => Classical.propDecidable _) univ).card
  rw [filter_congr_decidable univ differs (fun _ => Classical.propDecidable _)]
  exact lower x y diff

end BlockLower

end

end PEqualNP.Outside.L_lib_3202_aux

open PEqualNP.Outside.L_lib_3202_aux Finset in
theorem PEqualNP.Outside.L_lib_3202 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n k N : Nat, 5 ≤ N → ∀ g : Fin n → Fin k,
  let V := Fin n
  let size := fun i : Fin k => (Finset.univ.filter (fun v : V => g v = i)).card
  (∀ i, size i ≤ N) → (∃ i, size i = N) →
  let different := fun (x y : V → Bool) =>
    ∃ u v : V, g u = g v ∧ ¬ ((x u = x v) ↔ (y u = y v))
  let yes := fun {h : Nat} (J : SimpleGraph (V ⊕ Fin h)) (x : V → Bool) =>
    ∃ (flip : Fin k → Bool) (f : (V ⊕ Fin h) → Bool),
      (∀ v : V, f (Sum.inl v) = Bool.xor (x v) (flip (g v))) ∧
      ∀ u v, J.Adj u v → f u ≠ f v
  let dist := fun {h m : Nat} (bank : Fin m → SimpleGraph (V ⊕ Fin h)) (x y : V → Bool) =>
    (Finset.univ.filter (fun j => decide (yes (bank j) x) ≠ decide (yes (bank j) y))).card
  (∀ h m : Nat, ∀ bank : Fin m → SimpleGraph (V ⊕ Fin h),
    ∃ x y : V → Bool, different x y ∧ N * dist bank x y ≤ 2*m) ∧
  (∃ m : Nat, 0 < m ∧ ∃ bank : Fin m → SimpleGraph (V ⊕ Fin 0),
    (∀ j u v w, (bank j).Adj u v → (bank j).Adj u w → v = w) ∧
    ∀ x y : V → Bool, different x y → 2*m ≤ N * dist bank x y)) := by
  classical
  intro n k N hN g
  dsimp only
  intro fit full
  constructor
  · intro h m bank
    obtain ⟨grp, hgrp⟩ := full
    have exactSize : (univ.filter (fun v : Fin n => g v = grp)).card = N := by
      simpa only [filter_congr_decidable univ (fun v : Fin n => g v = grp)
        (fun _ => Classical.propDecidable _)] using hgrp
    exact BlockUpper.upper g hN grp exactSize bank
  · exact BlockLower.posted_lower n k N hN g fit full
