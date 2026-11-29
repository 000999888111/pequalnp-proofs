import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3080_aux.Algebra

open Finset Equiv Equiv.Perm
abbrev Bits (k : Nat) := Fin k → Bool
theorem fixed_card {k : ℕ} (τ : Perm (Fin k)) :
    Fintype.card {y : Bits k // ∀ i, y (τ i) = y i} =
      2^(k - τ.support.card + τ.cycleType.card) := by
  classical
  let O := Function.fixedPoints τ ⊕ {p // p ∈ τ.cycleFactorsFinset}
  let tag : Fin k → O := fun i =>
    if h : i ∈ τ.support then
      .inr ⟨τ.cycleOf i, cycleOf_mem_cycleFactorsFinset_iff.mpr h⟩
    else .inl ⟨i, notMem_support.mp h⟩
  have htag : Function.Surjective tag := by
    rintro (⟨i, hi⟩ | ⟨p, hp⟩)
    · exact ⟨i, by simp only [tag, dite_eq_right (notMem_support.mpr hi)]⟩
    · obtain ⟨i, hi⟩ := (mem_cycleFactorsFinset_iff.mp hp).1.nonempty_support
      have hs : i ∈ τ.support := mem_cycleFactorsFinset_support_le hp hi
      have he := cycle_is_cycleOf hi hp
      exact ⟨i, by simp only [tag, dite_eq_left hs, he]⟩
  have hav (y : {y : Bits k // ∀ i, y (τ i) = y i}) {i j : Fin k}
      (he : tag i = tag j) : y.val i = y.val j := by
    by_cases hi : i ∈ τ.support <;> by_cases hj : j ∈ τ.support
    · have he' : τ.cycleOf i = τ.cycleOf j := by
        simp only [tag, dite_eq_left hi, dite_eq_left hj] at he
        exact congrArg Subtype.val (Sum.inr.inj he)
      have hc := (sameCycle_iff_cycleOf_eq_of_mem_support hi hj).2 he'
      obtain ⟨a, ha⟩ := hc.exists_nat_pow_eq
      have hv (b : ℕ) : y.val ((τ^b) i) = y.val i := by
        induction b with
        | zero => simp
        | succ b ih =>
          rw [pow_succ', Perm.mul_apply, y.property, ih]
      rw [← ha, hv]
    · simp only [tag, dite_eq_left hi, dite_eq_right hj, reduceCtorEq] at he
    · simp only [tag, dite_eq_right hi, dite_eq_left hj, reduceCtorEq] at he
    · have he' : i = j := by
        simp only [tag, dite_eq_right hi, dite_eq_right hj] at he
        exact congrArg Subtype.val (Sum.inl.inj he)
      rw [he']
  let rep := Function.surjInv htag
  have hrep := Function.rightInverse_surjInv htag
  have hc := Fintype.card_le_of_injective
    (fun y : {y : Bits k // ∀ i, y (τ i) = y i} => fun z : O => y.val (rep z)) (by
      intro y z he
      apply Subtype.ext
      funext i
      exact (hav y (hrep (tag i)).symm).trans ((congrFun he (tag i)).trans
        (hav z (hrep (tag i)).symm).symm))
  have hO : Fintype.card O = k - τ.support.card + τ.cycleType.card := by
    have hcard : τ.cycleFactorsFinset.card = τ.cycleType.card := by simp [cycleType_def]
    simp only [O, Fintype.card_sum, card_fixedPoints, sum_cycleType, Fintype.card_fin,
      Fintype.card_coe, hcard]
  have invariant (i : Fin k) : tag (τ i) = tag i := by
    by_cases hi : i ∈ τ.support
    · have hi' : τ i ∈ τ.support := by simpa using hi
      simp only [tag,dite_eq_left hi,dite_eq_left hi',Subtype.mk.injEq,Sum.inr.injEq,cycleOf_self_apply]
    · rw [notMem_support.mp hi]
  have expand (g : O → Bool) : ∀ i, g (tag (τ i)) = g (tag i) := fun i => congrArg g (invariant i)
  have rev := Fintype.card_le_of_injective
    (fun g : O → Bool => (⟨fun i => g (tag i), expand g⟩ : {y : Bits k // ∀ i, y (τ i) = y i})) (by
      intro f g eq
      funext j
      obtain ⟨i,rfl⟩ := htag j
      exact congrFun (congrArg Subtype.val eq) i)
  simpa only [Fintype.card_fun, Fintype.card_bool,hO] using le_antisymm hc rev

theorem distance_add_orbits {k : ℕ} (τ : Perm (Fin k)) :
    (τ.support.card - τ.cycleType.card) + (k - τ.support.card + τ.cycleType.card) = k := by
  classical
  have h₁ : τ.support.card ≤ k := by simpa using card_le_univ τ.support
  have h₂ : τ.cycleType.card ≤ τ.support.card := by
    rw [← sum_cycleType]
    generalize he : τ.cycleType = s
    have hs : ∀ a ∈ s, 1 ≤ a := fun a ha =>
      (by decide : 1 ≤ 2).trans (two_le_of_mem_cycleType (he ▸ ha))
    clear he
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      have ha := hs a (Multiset.mem_cons_self _ _)
      have hsum := ih fun b hb => hs b (Multiset.mem_cons_of_mem hb)
      simp only [Multiset.card_cons, Multiset.sum_cons]
      omega
  omega

open Finset Equiv Equiv.Perm
def bits (k : ℕ) : Finset (Fin k) ≃ Bits k where
  toFun s i := decide (i ∈ s)
  invFun x := univ.filter (fun i => x i = true)
  left_inv s := by ext i; simp
  right_inv x := by funext i; simp

def pairing {k : ℕ} (p : Perm (Fin k)) (x y : Bits k) : ℤ :=
  ∏ i : Fin k, (-1:ℤ) ^ (x i && y (p i)).toNat

lemma sum_support {k : ℕ} (p : Perm (Fin k)) (X Y : Finset (Fin k)) :
    (∑ i : Fin k, ((bits k X i) && (bits k Y (p i))).toNat) = ((X.image p) ∩ Y).card := by
  let S := X.filter (fun i => p i ∈ Y)
  have h : S.image p = X.image p ∩ Y := by ext j; simp [S]; aesop
  rw [←h,card_image_of_injective _ p.injective]
  have eq : S = univ.filter (fun i => i ∈ X ∧ p i ∈ Y) := by ext i; simp [S]
  rw [eq,Finset.card_filter]
  apply sum_congr rfl
  intro i _
  by_cases hx : i ∈ X <;> by_cases hy : p i ∈ Y <;> simp [bits,hx,hy]

lemma sign_pair {k : ℕ} (p : Perm (Fin k)) (X Y : Finset (Fin k)) :
    pairing p (bits k X) (bits k Y) = if ((X.image p) ∩ Y).card % 2 = 1 then -1 else 1 := by
  rw [pairing,prod_pow_eq_pow_sum,sum_support,neg_one_pow_eq_ite]
  by_cases h : ((X.image p) ∩ Y).card % 2 = 1 <;> simp_all [Nat.even_iff] <;> omega

lemma column {k : ℕ} (π σ : Perm (Fin k)) (y : Bits k) :
    (∑ x : Bits k, pairing π x y * pairing σ x y) =
      if ∀ i, y (π i) = y (σ i) then (2 : ℤ)^k else 0 := by
  classical
  simp only [pairing, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin k) (b : Bool) =>
    (-1 : ℤ)^((b && y (π i)).toNat) * (-1 : ℤ)^((b && y (σ i)).toNat))]
  have hb (i : Fin k) :
      (∑ b : Bool, (-1 : ℤ)^((b && y (π i)).toNat) * (-1 : ℤ)^((b && y (σ i)).toNat)) =
        if y (π i) = y (σ i) then 2 else 0 := by
    rw [show (univ : Finset Bool) = {false, true} by decide]
    cases y (π i) <;> cases y (σ i) <;> norm_num
  simp_rw [hb]
  by_cases h : ∀ i, y (π i) = y (σ i)
  · simp [h]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact prod_eq_zero (mem_univ i) (by simp [hi])

theorem gram {k : ℕ} (π σ : Perm (Fin k)) :
    (2:ℤ)^((σ⁻¹*π).support.card-(σ⁻¹*π).cycleType.card) *
    (∑ z : Bits k × Bits k, pairing π z.1 z.2 * pairing σ z.1 z.2) = 4^k := by
  classical
  let τ := σ⁻¹ * π
  let C := univ.filter (fun y : Bits k => ∀ i, y (π i) = y (σ i))
  let bij : C ≃ {y : Bits k // ∀ i, y (τ i) = y i} := {
    toFun := fun y => ⟨fun i => y.val (σ i),fun i => by
      simpa [τ,Perm.mul_apply] using (mem_filter.mp y.property).2 i⟩
    invFun := fun z => ⟨fun i => z.val (σ.symm i),mem_filter.mpr ⟨mem_univ _,fun i => by
      simpa [τ,Perm.mul_apply] using z.property i⟩⟩
    left_inv := fun y => by apply Subtype.ext; funext i; simp
    right_inv := fun y => by apply Subtype.ext; funext i; simp }
  have hc := Fintype.card_congr bij
  rw [Fintype.card_coe,fixed_card] at hc
  rw [Fintype.sum_prod_type_right]
  simp_rw [column, ← sum_filter]
  change _ * (∑ _ ∈ C, (2:ℤ)^k) = _
  rw [sum_const,nsmul_eq_mul,hc,Nat.cast_pow,Nat.cast_ofNat,←mul_assoc,←pow_add,distance_add_orbits τ,←mul_pow]
  norm_num

open Finset Equiv Equiv.Perm
abbrev Fixed {k : ℕ} (p : Perm (Fin k)) := {y : Bits k // ∀ i, y (p i) = y i}
def ins {k : ℕ} (p : Perm (Fin k)) (j : Fin (k+1)) : Perm (Fin (k+1)) :=
  decomposeFin.symm (j,p)

lemma inv_insert {k : ℕ} (p : Perm (Fin k)) (j : Fin (k+1)) (f : Bits (k+1)) :
    (∀ i, f (ins p j i) = f i) ↔
      f j = f 0 ∧ ∀ i, f (p i).succ = f i.succ := by
  have sw (i : Fin k) (h : f j = f 0) : f (swap 0 j i.succ) = f i.succ := by
    by_cases hj : i.succ = j
    · rw [hj,swap_apply_right,h]
    · rw [swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hj]
  constructor
  · intro h
    have eq : f j = f 0 := by simpa [ins] using h 0
    refine ⟨eq,fun i => ?_⟩
    simpa only [ins,decomposeFin_symm_apply_succ,sw _ eq] using h i.succ
  · rintro ⟨eq,h⟩ i
    refine Fin.cases (by simpa [ins] using eq) (fun i => ?_) i
    simpa only [ins,decomposeFin_symm_apply_succ,sw _ eq] using h i

def consBit {k : ℕ} (b : Bool) (f : Bits k) : Bits (k+1) := Fin.cases b f

def fixed_zero {k : ℕ} (p : Perm (Fin k)) : Fixed (ins p 0) ≃ Bool × Fixed p where
  toFun f := (f.val 0,⟨fun i => f.val i.succ,((inv_insert p 0 f.val).mp f.property).2⟩)
  invFun z := ⟨consBit z.1 z.2.val, (inv_insert p 0 (consBit z.1 z.2.val : Bits (k+1))).mpr ⟨rfl,z.2.property⟩⟩
  left_inv f := by apply Subtype.ext; funext i; exact Fin.cases rfl (fun _ => rfl) i
  right_inv z := rfl

def fixed_succ {k : ℕ} (p : Perm (Fin k)) (j : Fin k) : Fixed (ins p j.succ) ≃ Fixed p where
  toFun f := ⟨fun i => f.val i.succ,((inv_insert p j.succ f.val).mp f.property).2⟩
  invFun f := ⟨consBit (f.val j) f.val,(inv_insert p j.succ (consBit (f.val j) f.val : Bits (k+1))).mpr ⟨rfl,f.property⟩⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    exact Fin.cases ((inv_insert p j.succ _).mp f.property).1 (fun _ => rfl) i
  right_inv f := rfl

def cost {k : ℕ} (p : Perm (Fin k)) := p.support.card - p.cycleType.card
def orbits {k : ℕ} (p : Perm (Fin k)) := k - p.support.card + p.cycleType.card

lemma fixed_orbits {k : ℕ} (p : Perm (Fin k)) : Fintype.card (Fixed p) = 2 ^ orbits p := fixed_card p
lemma add_orbits {k : ℕ} (p : Perm (Fin k)) : cost p + orbits p = k := distance_add_orbits p

lemma cost_zero {k : ℕ} (p : Perm (Fin k)) : cost (ins p 0) = cost p := by
  have h := Fintype.card_congr (fixed_zero p)
  rw [Fintype.card_prod,Fintype.card_bool,fixed_orbits,fixed_orbits,mul_comm,←pow_succ] at h
  have e : orbits (ins p 0) = orbits p + 1 := Nat.pow_right_injective (by decide : 2 ≤ 2) h
  have := add_orbits (ins p 0)
  have := add_orbits p
  omega

lemma cost_succ {k : ℕ} (p : Perm (Fin k)) (j : Fin k) : cost (ins p j.succ) = cost p + 1 := by
  have h := Fintype.card_congr (fixed_succ p j)
  rw [fixed_orbits,fixed_orbits] at h
  have e : orbits (ins p j.succ) = orbits p := Nat.pow_right_injective (by decide : 2 ≤ 2) h
  have := add_orbits (ins p j.succ)
  have := add_orbits p
  omega

theorem cost_sum (k v : ℕ) : (∑ p : Perm (Fin k), v ^ cost p) =
    ∏ j ∈ range k, (1+j*v) := by
  induction k with
  | zero => simp [cost]
  | succ k ih =>
    rw [prod_range_succ,←ih,←Equiv.sum_comp (decomposeFin (n:=k)).symm]
    rw [Fintype.sum_prod_type_right]
    change (∑ p : Perm (Fin k), ∑ j : Fin (k+1), v ^ cost (ins p j)) = _
    simp only [Fin.sum_univ_succ,cost_zero,cost_succ,pow_succ,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [sum_add_distrib,←mul_sum,←sum_mul]
    simp only [Nat.cast_id]
    ring

theorem shifted_sum {k : ℕ} (π : Perm (Fin k)) (v : ℕ) :
    (∑ σ : Perm (Fin k), v^cost (σ⁻¹ * π)) = ∏ j ∈ range k, (1+j*v) := by
  let e : Perm (Perm (Fin k)) := (Equiv.inv _).trans (Equiv.mulRight π)
  exact (Equiv.sum_comp e (fun τ => v ^ cost τ)).trans (cost_sum k v)

end PEqualNP.Outside.L_lib_3080_aux.Algebra

namespace PEqualNP.Outside.L_lib_3080_aux

open Finset

abbrev Edges (n : ℕ) := Finset (Fin n × Fin n)

def near {n : ℕ} (B : Edges n) (r : Fin n) : Finset (Fin n) :=
  univ.filter fun l => (l,r) ∈ B

lemma mem_near {n} {B : Edges n} {l r : Fin n} : l ∈ near B r ↔ (l,r) ∈ B := by
  simp [near]

lemma near_sum {n} (B : Edges n) : ∑ r : Fin n, (near B r).card = B.card := by
  classical
  let f (r : Fin n) (l : Fin n) : Fin n × Fin n := (l,r)
  have h (r : Fin n) : Function.Injective (f r) := fun _ _ e => congrArg Prod.fst e
  have eq : (univ : Finset (Fin n)).biUnion (fun r => (near B r).image (f r)) = B := by
    ext ⟨l,r⟩
    simp [f, mem_near]
  conv_rhs => rw [← eq]
  rw [card_biUnion]
  · exact (sum_congr rfl fun r _ => card_image_of_injective _ (h r)).symm
  · intro a _ b _ different
    rw [Function.onFun,disjoint_left]
    rintro e ha hb
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    obtain ⟨y,_,same⟩ := mem_image.mp hb
    exact different (congrArg Prod.snd same).symm

def avoid {n} (G : Edges n) (L R : Finset (Fin n)) : Edges n :=
  G.filter (fun e => e.1 ∉ L ∧ e.2 ∉ R)

lemma mem_avoid {n} {G : Edges n} {L R : Finset (Fin n)} {l r : Fin n} :
    (l,r) ∈ avoid G L R ↔ (l,r) ∈ G ∧ l ∉ L ∧ r ∉ R := by simp [avoid]

lemma avoid_card {n} (G : Edges n) (L R : Finset (Fin n)) :
    G.card ≤ (avoid G L R).card + (L.card + R.card) * n := by
  classical
  let gone : Edges n := G \ avoid G L R
  have incl : gone ⊆ L ×ˢ univ ∪ univ ×ˢ R := by
    intro e h
    rcases e with ⟨l,r⟩
    obtain ⟨inG,notIn⟩ := mem_sdiff.mp h
    by_cases hl : l ∈ L
    · exact mem_union_left _ (mem_product.mpr ⟨hl,mem_univ _⟩)
    · have hr : r ∈ R := by
        by_contra no
        exact notIn (mem_avoid.mpr ⟨inG,hl,no⟩)
      exact mem_union_right _ (mem_product.mpr ⟨mem_univ _,hr⟩)
  have goneCard := (card_le_card incl).trans (card_union_le _ _)
  rw [card_product,card_product,card_univ,Fintype.card_fin,mul_comm n R.card,← add_mul] at goneCard
  have sep : (avoid G L R).card + gone.card = G.card := by
    have sub : avoid G L R ⊆ G := filter_subset _ _
    unfold gone
    rw [card_sdiff_of_subset sub]
    exact Nat.add_sub_of_le (card_le_card sub)
  omega

lemma dense_avoid {n} (G : Edges n) (hG : n*n ≤ 3*G.card)
    (L R : Finset (Fin n)) (budget : 12*(L.card+R.card) ≤ n) :
    n*n ≤ 4*(avoid G L R).card := by
  have lost := Nat.mul_le_mul_right n budget
  rw [mul_assoc] at lost
  have whole := avoid_card G L R
  omega

def rich {n} (B : Edges n) : Finset (Fin n) :=
  univ.filter (fun r => n ≤ 8*(near B r).card)

lemma rich_mem {n} {B : Edges n} {r : Fin n} : r ∈ rich B ↔ n ≤ 8*(near B r).card := by
  simp [rich]

lemma rich_many {n} (B : Edges n) (dense : n*n ≤ 4*B.card) : n ≤ 8*(rich B).card := by
  classical
  have nearLe (r : Fin n) : (near B r).card ≤ n := by
    simpa using card_le_card (subset_univ (near B r))
  have upper : ∀ r : Fin n,
      8*(near B r).card ≤ n + (if r ∈ rich B then 8*n else 0) := by
    intro r
    by_cases yes : r ∈ rich B
    · rw [if_pos yes]; have := nearLe r; omega
    · rw [if_neg yes,add_zero]
      exact le_of_not_ge (fun h => yes (rich_mem.mpr h))
  have h := sum_le_sum (s:=univ) (fun r (_ : r ∈ univ) => upper r)
  rw [← mul_sum,near_sum,sum_add_distrib] at h
  have term : (∑ r : Fin n, if r ∈ rich B then 8*n else 0) = (rich B).card*(8*n) := by
    rw [← sum_filter]
    simp
  rw [term] at h
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
  by_contra! bad
  have strict := Nat.mul_lt_mul_of_pos_right bad (by omega : 0 < n)
  nlinarith

lemma overlap_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    (N : β → Finset α) (H : Finset β) (m : ℕ)
    (hH : H.card ≤ m) (small : ∀ a b, a ≠ b → ((N a) ∩ (N b)).card ≤ 1) :
    (∑ r ∈ H, (N r).card) ≤ (H.biUnion N).card + m*H.card := by
  classical
  induction H using Finset.induction_on with
  | empty => simp
  | insert a H absent ih =>
    have smaller : H.card ≤ m := by rw [card_insert_of_notMem absent] at hH; omega
    have meet : N a ∩ H.biUnion N = H.biUnion (fun b => N a ∩ N b) := by
      ext x
      simp only [mem_inter, mem_biUnion]
      constructor
      · rintro ⟨ha,b,hb,hn⟩; exact ⟨b,hb,ha,hn⟩
      · rintro ⟨b,hb,ha,hn⟩; exact ⟨ha,b,hb,hn⟩
    have cardMeet : (N a ∩ H.biUnion N).card ≤ H.card := by
      rw [meet]
      refine card_biUnion_le.trans ?_
      simpa using sum_le_sum (fun b hb => small a b (fun eq => absent (eq ▸ hb)))
    rw [sum_insert absent,biUnion_insert, card_insert_of_notMem absent]
    have size := ih smaller
    have merge := card_union_add_card_inter (N a) (H.biUnion N)
    rw [Nat.mul_succ]
    omega

lemma has_rectangle {n} (large : 512 ≤ n) (B : Edges n) (dense : n*n ≤ 4*B.card) :
    ∃ a b x y : Fin n, a ≠ b ∧ x ≠ y ∧ (a,x) ∈ B ∧ (a,y) ∈ B ∧ (b,x) ∈ B ∧ (b,y) ∈ B := by
  classical
  by_contra missing
  have small (x y : Fin n) (different : x ≠ y) : (near B x ∩ near B y).card ≤ 1 := by
    by_contra! h
    rcases Finset.one_lt_card.mp h with ⟨a,ha,b,hb,ne⟩
    exact missing ⟨a,b,x,y,ne,different,mem_near.mp (mem_inter.mp ha).1,
      mem_near.mp (mem_inter.mp ha).2,mem_near.mp (mem_inter.mp hb).1,mem_near.mp (mem_inter.mp hb).2⟩
  have hrich := rich_many B dense
  obtain ⟨H,hsub,hc⟩ := exists_subset_card_eq (s:=rich B) (n:=16) (by omega)
  have rows := overlap_bound (near B) H 16 hc.le small
  have univLe : (H.biUnion (near B)).card ≤ n := by
    simpa using card_le_card (subset_univ (H.biUnion (near B)))
  have lower : ∑ _r ∈ H, n ≤ ∑ r ∈ H, 8*(near B r).card :=
    sum_le_sum fun r hr => rich_mem.mp (hsub hr)
  rw [← mul_sum] at lower
  simp only [sum_const,smul_eq_mul,hc] at lower rows
  omega

lemma snoc_inj {α : Type*} {r : ℕ} {f : Fin r → α} {x : α}
    (inj : Function.Injective f) (fresh : ∀ a, f a ≠ x) : Function.Injective (Fin.snoc f x) := by
  intro a b equal
  cases a using Fin.lastCases with
  | last =>
    cases b using Fin.lastCases with
    | last => rfl
    | cast b => simp only [Fin.snoc_last,Fin.snoc_castSucc] at equal
                exact (fresh b equal.symm).elim
  | cast a =>
    cases b using Fin.lastCases with
    | last => simp only [Fin.snoc_last,Fin.snoc_castSucc] at equal
              exact (fresh a equal).elim
    | cast b => simp only [Fin.snoc_castSucc] at equal
                exact congrArg Fin.castSucc (inj equal)

abbrev Pairing (n r : ℕ) := Fin r → Fin n × Fin n

def legal {n r} (A : Edges n) (L R : Finset (Fin n)) (u : Pairing n r) : Prop :=
  Function.Injective (fun a => (u a).1) ∧ Function.Injective (fun a => (u a).2) ∧
  ∀ a, u a ∈ avoid A L R

noncomputable def pairings {n} (A : Edges n) (L R : Finset (Fin n)) (r : ℕ) : Finset (Pairing n r) := by
  classical
  exact univ.filter (legal A L R)

lemma mem_pairings {n r} {A : Edges n} {L R : Finset (Fin n)} {u : Pairing n r} :
    u ∈ pairings A L R r ↔ legal A L R u := by
  classical
  simp [pairings]

def usedL {n r} (L : Finset (Fin n)) (u : Pairing n r) : Finset (Fin n) :=
  L ∪ univ.image (fun i => (u i).1)

def usedR {n r} (R : Finset (Fin n)) (u : Pairing n r) : Finset (Fin n) :=
  R ∪ univ.image (fun i => (u i).2)

lemma usedL_card {n r} (L : Finset (Fin n)) (u : Pairing n r) : (usedL L u).card ≤ L.card+r := by
  exact (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans (by simp)) _)

lemma usedR_card {n r} (R : Finset (Fin n)) (u : Pairing n r) : (usedR R u).card ≤ R.card+r := by
  exact (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans (by simp)) _)

lemma extension_legal {n r} {A : Edges n} {L R : Finset (Fin n)}
    {u : Pairing n r} {e : Fin n × Fin n} (lu : legal A L R u)
    (le : e ∈ avoid A (usedL L u) (usedR R u)) : legal A L R (Fin.snoc u e) := by
  rcases e with ⟨l,s⟩
  obtain ⟨le,lf,rf⟩ := mem_avoid.mp le
  have hleft : (fun i => (((Fin.snoc u (l,s)) : Pairing n (r+1)) i).1) = Fin.snoc (fun i => (u i).1) l := by
    funext i; cases i using Fin.lastCases <;> simp
  have hright : (fun i => (((Fin.snoc u (l,s)) : Pairing n (r+1)) i).2) = Fin.snoc (fun i => (u i).2) s := by
    funext i; cases i using Fin.lastCases <;> simp
  refine ⟨hleft.symm ▸ snoc_inj lu.1 ?_,hright.symm ▸ snoc_inj lu.2.1 ?_,?_⟩
  · intro i hi
    exact lf (mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,hi⟩))
  · intro i hi
    exact rf (mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,hi⟩))
  · intro i
    cases i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      exact mem_avoid.mpr ⟨le,fun h => lf (mem_union_left _ h),fun h => rf (mem_union_left _ h)⟩
    | cast i => simpa using lu.2.2 i

lemma pairing_step {n r} (A : Edges n) (hA : n*n ≤ 3*A.card)
    (L R : Finset (Fin n)) (room : 12*(L.card+R.card+2*r) ≤ n) :
    (pairings A L R r).card*(n*n) ≤ 4*(pairings A L R (r+1)).card := by
  classical
  let choose (u : Pairing n r) := avoid A (usedL L u) (usedR R u)
  let extensions := (pairings A L R r).sigma choose
  let append : (Σ _u : Pairing n r, Fin n × Fin n) → Pairing n (r+1) := fun a => Fin.snoc a.1 a.2
  have injective : Function.Injective append := by
    rintro ⟨u,e⟩ ⟨v,f⟩ eq
    have he : e=f := by simpa [append] using congrFun eq (Fin.last r)
    have hu : u=v := by
      funext i
      simpa [append] using congrFun eq (Fin.castSucc i)
    subst u; subst e; rfl
  have valid : extensions.image append ⊆ pairings A L R (r+1) := by
    intro v hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    obtain ⟨inPrev,inNext⟩ := mem_sigma.mp ha
    exact mem_pairings.mpr (extension_legal (mem_pairings.mp inPrev) inNext)
  have bound := card_le_card valid
  rw [card_image_of_injective _ injective, show extensions.card = ∑ u ∈ pairings A L R r, (choose u).card from card_sigma _ _] at bound
  have enough (u : Pairing n r) : n*n ≤ 4*(choose u).card := by
    apply dense_avoid A hA
    have hl := usedL_card L u
    have hr := usedR_card R u
    omega
  calc
    _ = ∑ _ ∈ pairings A L R r, n*n := by simp
    _ ≤ ∑ u ∈ pairings A L R r, 4*(choose u).card := sum_le_sum fun u _ => enough u
    _ ≤ _ := by rw [← mul_sum]; omega

lemma many_pairings {n} (A : Edges n) (hA : n*n ≤ 3*A.card)
    (L R : Finset (Fin n)) (r : ℕ) (room : 12*(L.card+R.card+2*r) ≤ n) :
    (n*n)^r ≤ 4^r*(pairings A L R r).card := by
  classical
  induction r with
  | zero =>
    have existsEmpty : (pairings A L R 0).Nonempty := ⟨Fin.elim0,mem_pairings.mpr
      ⟨fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩⟩
    simpa using card_pos.mpr existsEmpty
  | succ r ih =>
    have smaller : 12*(L.card+R.card+2*r) ≤ n := by omega
    rw [pow_succ,pow_succ]
    calc
      _ ≤ (4^r*(pairings A L R r).card)*(n*n) := Nat.mul_le_mul_right _ (ih smaller)
      _ = 4^r*((pairings A L R r).card*(n*n)) := by ac_rfl
      _ ≤ 4^r*(4*(pairings A L R (r+1)).card) := Nat.mul_le_mul_left _ (pairing_step A hA L R smaller)
      _ = _ := by ac_rfl

def trackImage {tracks k : ℕ} (turn : Fin tracks → Bool) (π : Equiv.Perm (Fin k))
    (b : Fin tracks) (i : Fin k) : Fin k := if turn b then π.symm i else π i

def trackMove {tracks k : ℕ} (turn : Fin tracks → Bool) (π : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin tracks × Fin k) where
  toFun p := (p.1,trackImage turn π p.1 p.2)
  invFun p := (p.1,trackImage turn π.symm p.1 p.2)
  left_inv p := by rcases p with ⟨b,i⟩; cases h : turn b <;> simp [trackImage,h]
  right_inv p := by rcases p with ⟨b,i⟩; cases h : turn b <;> simp [trackImage,h]

def reindex {tracks k : ℕ} (turn : Fin tracks → Bool) (π : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin (tracks*k)) :=
  finProdFinEquiv.symm.trans ((trackMove turn π).trans finProdFinEquiv)

lemma reindex_at {tracks k : ℕ} (turn : Fin tracks → Bool) (π : Equiv.Perm (Fin k))
    (b : Fin tracks) (i : Fin k) :
    reindex turn π (finProdFinEquiv (b,i)) = finProdFinEquiv (b,trackImage turn π b i) := by
  simp [reindex,trackMove]

def shifted {n r} (p : Equiv.Perm (Fin r)) : Equiv.Perm (Pairing n r) where
  toFun u i := ((u i).1,(u (p i)).2)
  invFun u i := ((u i).1,(u (p.symm i)).2)
  left_inv u := by funext i; simp
  right_inv u := by funext i; simp

noncomputable def family {n k tracks} (turn : Fin tracks → Bool) (A : Edges n) (L R : Finset (Fin n)) (u : Pairing n (tracks*k)) :
    Finset (Equiv.Perm (Fin k)) := by
  classical
  exact univ.filter (fun p => legal A L R (shifted (reindex turn p) u))

lemma family_mem {n k tracks} {turn : Fin tracks → Bool} {A : Edges n} {L R : Finset (Fin n)} {u : Pairing n (tracks*k)}
    {π : Equiv.Perm (Fin k)} : π ∈ family turn A L R u ↔ legal A L R (shifted (reindex turn π) u) := by
  classical
  simp [family]

noncomputable def movedPairings {n r} (A : Edges n) (L R : Finset (Fin n)) (p : Equiv.Perm (Fin r)) :
    Finset (Pairing n r) := by
  classical
  exact univ.filter fun u => legal A L R (shifted p u)

lemma count_shifted {n r} (A : Edges n) (L R : Finset (Fin n)) (p : Equiv.Perm (Fin r)) :
    (movedPairings A L R p).card = (pairings A L R r).card := by
  classical
  unfold movedPairings
  refine card_bij (fun u _ => shifted p u) ?_ ?_ ?_
  · intro u h; exact mem_pairings.mpr (mem_filter.mp h).2
  · intro a _ b _ same; exact (shifted p).injective same
  · intro u h
    refine ⟨(shifted p).symm u, mem_filter.mpr ⟨mem_univ _,?_⟩, (shifted p).apply_symm_apply u⟩
    simpa using mem_pairings.mp h

lemma average_family {n k tracks} (turn : Fin tracks → Bool) (pos : 0 < n) (A : Edges n) (hA : n*n ≤ 3*A.card)
    (L R : Finset (Fin n)) (room : 12*(L.card+R.card+2*(tracks*k)) ≤ n) :
    ∃ u : Pairing n (tracks*k), k.factorial ≤ 4^(tracks*k)*(family turn A L R u).card := by
  classical
  have totals : (∑ u : Pairing n (tracks*k), (family turn A L R u).card) =
      (Fintype.card (Equiv.Perm (Fin k)))*(pairings A L R (tracks*k)).card := by
    calc
      _ = ∑ u : Pairing n (tracks*k), ∑ p : Equiv.Perm (Fin k),
           if legal A L R (shifted (reindex turn p) u) then 1 else 0 := by
        apply sum_congr rfl
        intro u _
        simp [family, sum_boole]
      _ = ∑ p : Equiv.Perm (Fin k), ∑ u : Pairing n (tracks*k),
           if legal A L R (shifted (reindex turn p) u) then 1 else 0 := Finset.sum_comm
      _ = ∑ _p : Equiv.Perm (Fin k), (pairings A L R (tracks*k)).card := by
        refine sum_congr rfl fun p _ => ?_
        rw [sum_boole]
        simpa [movedPairings] using count_shifted A L R (reindex turn p)
      _ = _ := by simp
  have fcard : Fintype.card (Equiv.Perm (Fin k)) = k.factorial := by simp [Fintype.card_perm]
  have lc : Fintype.card (Pairing n (tracks*k)) ≤ 4^(tracks*k)*(pairings A L R (tracks*k)).card := by
    have hc := many_pairings A hA L R (tracks*k) room
    simpa [Fintype.card_fun,Fintype.card_prod] using hc
  by_contra! lack
  have some : (univ : Finset (Pairing n (tracks*k))).Nonempty := ⟨fun _ => (⟨0,pos⟩,⟨0,pos⟩),mem_univ _⟩
  have strict := sum_lt_sum_of_nonempty (s:=univ) some
    (fun (u : Pairing n (tracks*k)) _ => lack u)
  rw [← mul_sum,totals,fcard] at strict
  simp only [sum_const, card_univ, smul_eq_mul] at strict
  have hmul := Nat.mul_le_mul_right k.factorial lc
  have rearrange : (4^(tracks*k)*(pairings A L R (tracks*k)).card)*k.factorial =
      4^(tracks*k)*(k.factorial*(pairings A L R (tracks*k)).card) := by ac_rfl
  rw [rearrange] at hmul
  omega

lemma sender_labels {n k tracks} (turn : Fin tracks → Bool) (pos : 0 < n) (A : Edges n) (hA : n*n ≤ 3*A.card)
    (L R : Finset (Fin n)) (room : 12*(L.card+R.card+2*(tracks*k)) ≤ n) :
    ∃ (l r : (Fin tracks × Fin k) ↪ Fin n) (F : Finset (Equiv.Perm (Fin k))),
      k.factorial ≤ 4^(tracks*k)*F.card ∧ (∀ b i, l (b,i) ∉ L ∧ r (b,i) ∉ R) ∧
      ∀ π ∈ F, ∀ b i, (l (b,i),r (b,trackImage turn π b i)) ∈ A := by
  classical
  obtain ⟨u, bound⟩ := average_family turn pos A hA L R room
  let F := family turn A L R u
  have positive : 0 < F.card := by
    by_contra! zero
    have : F.card=0 := by omega
    change k.factorial ≤ 4^(tracks*k)*F.card at bound
    rw [this,mul_zero] at bound
    have := Nat.factorial_pos k
    omega
  obtain ⟨p, hp⟩ := card_pos.mp positive
  have legalP := family_mem.mp hp
  have left (x : Fin (tracks*k)) : (u x).1 ∉ L := (mem_avoid.mp (legalP.2.2 x)).2.1
  have right (x : Fin (tracks*k)) : (u x).2 ∉ R := by
    have h := (mem_avoid.mp (legalP.2.2 ((reindex turn p).symm x))).2.2
    simpa [shifted] using h
  have leftI : Function.Injective (fun x => (u x).1) := legalP.1
  have rightI : Function.Injective (fun x => (u x).2) := by
    intro a b eq
    have pinj : Function.Injective (fun x => (shifted (reindex turn p) u x).2) := legalP.2.1
    have h := @pinj ((reindex turn p).symm a) ((reindex turn p).symm b) (by simpa [shifted] using eq)
    exact (reindex turn p).symm.injective h
  let l := finProdFinEquiv.toEmbedding.trans ⟨fun x => (u x).1,leftI⟩
  let r := finProdFinEquiv.toEmbedding.trans ⟨fun x => (u x).2,rightI⟩
  refine ⟨l,r,F,bound,fun b i => ⟨left _,right _⟩,?_⟩
  intro π hπ b i
  have h := (mem_avoid.mp ((family_mem.mp hπ).2.2 (finProdFinEquiv (b,i)))).1
  simpa [l,r,shifted,reindex_at] using h

end PEqualNP.Outside.L_lib_3080_aux

namespace PEqualNP.Outside.L_lib_3080_aux

abbrev LocalLeft := Fin 36
abbrev LocalRight := Fin 36
abbrev LocalVertex := LocalLeft ⊕ LocalRight
abbrev LocalEdge := LocalLeft × LocalRight
abbrev SwitchSite := (LocalLeft × LocalLeft) × (LocalRight × LocalRight)

def columnLeft : List LocalLeft := [11, 12, 14, 16, 29, 30, 32, 34]

def columnRight : List LocalRight := [10, 11, 12, 15, 28, 29, 30, 33]

def isColumn : LocalVertex → Bool
  | .inl a => columnLeft.contains a
  | .inr a => columnRight.contains a

def localEntry : Fin 2 → LocalVertex :=
  ![.inl 1, .inl 0]

def localExit : Fin 2 → LocalVertex :=
  ![.inr 18, .inr 19]

def staticLocalEdges : List LocalEdge := [(5,2), (6,3), (7,4), (2,2), (7,7), (0,8), (9,8), (9,9), (8,9), (1,7), (10,6), (10,0), (4,1), (8,13), (13,13), (11,12), (2,14), (14,10), (3,16), (15,16), (12,15), (17,5), (17,17), (16,11), (11,10), (12,11), (23,20), (24,21), (25,22), (20,20), (25,25), (18,26), (27,26), (27,27), (26,27), (19,25), (28,24), (28,18), (22,19), (26,31), (31,31), (29,30), (20,32), (32,28), (21,34), (33,34), (30,33), (35,23), (35,35), (34,29), (18,1), (19,0)]

def senderLocalEdges : List LocalEdge := [(13,12), (14,14), (15,15), (16,17), (31,30), (32,32), (33,33), (34,35)]

def rowSwitchSites : List SwitchSite := [((3,4),(3,4)), ((5,6),(5,6)), ((21,22),(21,22)), ((23,24),(23,24))]

def columnSwitchSites : List SwitchSite := [((29,30),(28,29))]

def switchPair (s : SwitchSite) (x : Bool) : List LocalEdge :=
  if x then [(s.1.1,s.2.2),(s.1.2,s.2.1)] else [(s.1.1,s.2.1),(s.1.2,s.2.2)]

def localRecipe (x y : Bool) : Finset LocalEdge :=
  (staticLocalEdges ++ senderLocalEdges ++ rowSwitchSites.flatMap (fun s => switchPair s x) ++
    columnSwitchSites.flatMap (fun s => switchPair s y)).toFinset

def trace : Bool → Bool → Fin 2 → List LocalVertex

  | false, false, i => if i = 0 then

      [.inl 1, .inr 7, .inl 7, .inr 4, .inl 4, .inr 1, .inl 18, .inr 26, .inl 27, .inr 27, .inl 26, .inr 31, .inl 31, .inr 30, .inl 29, .inr 28, .inl 32, .inr 32, .inl 20, .inr 20, .inl 23, .inr 23, .inl 35, .inr 35, .inl 34, .inr 29, .inl 30, .inr 33, .inl 33, .inr 34, .inl 21, .inr 21, .inl 24, .inr 24, .inl 28, .inr 18]

    else [.inl 0, .inr 8, .inl 9, .inr 9, .inl 8, .inr 13, .inl 13, .inr 12, .inl 11, .inr 10, .inl 14, .inr 14, .inl 2, .inr 2, .inl 5, .inr 5, .inl 17, .inr 17, .inl 16, .inr 11, .inl 12, .inr 15, .inl 15, .inr 16, .inl 3, .inr 3, .inl 6, .inr 6, .inl 10, .inr 0, .inl 19, .inr 25, .inl 25, .inr 22, .inl 22, .inr 19]

  | false, true, i => if i = 0 then

      [.inl 1, .inr 7, .inl 7, .inr 4, .inl 4, .inr 1, .inl 18, .inr 26, .inl 27, .inr 27, .inl 26, .inr 31, .inl 31, .inr 30, .inl 29, .inr 29, .inl 34, .inr 35, .inl 35, .inr 23, .inl 23, .inr 20, .inl 20, .inr 32, .inl 32, .inr 28, .inl 30, .inr 33, .inl 33, .inr 34, .inl 21, .inr 21, .inl 24, .inr 24, .inl 28, .inr 18]

    else [.inl 0, .inr 8, .inl 9, .inr 9, .inl 8, .inr 13, .inl 13, .inr 12, .inl 11, .inr 10, .inl 14, .inr 14, .inl 2, .inr 2, .inl 5, .inr 5, .inl 17, .inr 17, .inl 16, .inr 11, .inl 12, .inr 15, .inl 15, .inr 16, .inl 3, .inr 3, .inl 6, .inr 6, .inl 10, .inr 0, .inl 19, .inr 25, .inl 25, .inr 22, .inl 22, .inr 19]

  | true, false, i => if i = 0 then

      [.inl 1, .inr 7, .inl 7, .inr 4, .inl 3, .inr 16, .inl 15, .inr 15, .inl 12, .inr 11, .inl 16, .inr 17, .inl 17, .inr 5, .inl 6, .inr 3, .inl 4, .inr 1, .inl 18, .inr 26, .inl 27, .inr 27, .inl 26, .inr 31, .inl 31, .inr 30, .inl 29, .inr 28, .inl 32, .inr 32, .inl 20, .inr 20, .inl 23, .inr 24, .inl 28, .inr 18]

    else [.inl 0, .inr 8, .inl 9, .inr 9, .inl 8, .inr 13, .inl 13, .inr 12, .inl 11, .inr 10, .inl 14, .inr 14, .inl 2, .inr 2, .inl 5, .inr 6, .inl 10, .inr 0, .inl 19, .inr 25, .inl 25, .inr 22, .inl 21, .inr 34, .inl 33, .inr 33, .inl 30, .inr 29, .inl 34, .inr 35, .inl 35, .inr 23, .inl 24, .inr 21, .inl 22, .inr 19]

  | true, true, i => if i = 0 then

      [.inl 1, .inr 7, .inl 7, .inr 4, .inl 3, .inr 16, .inl 15, .inr 15, .inl 12, .inr 11, .inl 16, .inr 17, .inl 17, .inr 5, .inl 6, .inr 3, .inl 4, .inr 1, .inl 18, .inr 26, .inl 27, .inr 27, .inl 26, .inr 31, .inl 31, .inr 30, .inl 29, .inr 29, .inl 34, .inr 35, .inl 35, .inr 23, .inl 24, .inr 21, .inl 22, .inr 19]

    else [.inl 0, .inr 8, .inl 9, .inr 9, .inl 8, .inr 13, .inl 13, .inr 12, .inl 11, .inr 10, .inl 14, .inr 14, .inl 2, .inr 2, .inl 5, .inr 6, .inl 10, .inr 0, .inl 19, .inr 25, .inl 25, .inr 22, .inl 21, .inr 34, .inl 33, .inr 33, .inl 30, .inr 28, .inl 32, .inr 32, .inl 20, .inr 20, .inl 23, .inr 24, .inl 28, .inr 18]

def toLocalEdge : LocalVertex × LocalVertex → Option LocalEdge
  | (.inl a,.inr b) => some (a,b)
  | (.inr b,.inl a) => some (a,b)
  | _ => none

def localSteps (p : List LocalVertex) : List LocalEdge :=
  (p.zip p.tail).filterMap toLocalEdge

def exitIndex (x y : Bool) (i : Fin 2) : Fin 2 :=
  if x && y then i.rev else i

theorem localRoutes (x y : Bool) :
    ((trace x y 0 ++ trace x y 1).Nodup ∧
      (trace x y 0 ++ trace x y 1).toFinset = Finset.univ) ∧
    ((localSteps (trace x y 0) ++ localSteps (trace x y 1)).Nodup ∧
      (localSteps (trace x y 0) ++ localSteps (trace x y 1)).toFinset = localRecipe x y) ∧
    ∀ i : Fin 2, (trace x y i).length = 36 ∧ (localSteps (trace x y i)).length = 35 ∧
      (trace x y i).head? = some (localEntry i) ∧
      (trace x y i).getLast? = some (localExit (exitIndex x y i)) := by
  cases x <;> cases y <;> decide +kernel

def rectVertices (s : SwitchSite) : List LocalVertex :=
  [.inl s.1.1,.inl s.1.2,.inr s.2.1,.inr s.2.2]

def senderVertices (e : LocalEdge) : List LocalVertex := [.inl e.1,.inr e.2]

theorem localRoles :
    senderLocalEdges.length = 8 ∧ rowSwitchSites.length = 4 ∧ columnSwitchSites.length = 1 ∧
    (∀ e ∈ staticLocalEdges, isColumn (.inl e.1) = isColumn (.inr e.2)) ∧
    (∀ e ∈ senderLocalEdges, isColumn (.inl e.1) ≠ isColumn (.inr e.2)) ∧
    (∀ s ∈ rowSwitchSites, ∀ v ∈ rectVertices s, isColumn v = false) ∧
    (∀ s ∈ columnSwitchSites, ∀ v ∈ rectVertices s, isColumn v = true) ∧
    (senderLocalEdges.flatMap senderVertices ++
      (rowSwitchSites ++ columnSwitchSites).flatMap rectVertices).Nodup ∧
    ∀ i : Fin 2, isColumn (localEntry i) = false ∧ isColumn (localExit i) = false := by
  refine ⟨by decide,by decide,by decide,?_,?_,?_,?_,by decide +kernel,by decide +kernel⟩
  · have test : staticLocalEdges.all (fun e =>
          decide (isColumn (.inl e.1) = isColumn (.inr e.2))) = true := by decide +kernel
    exact fun e h => of_decide_eq_true (List.all_eq_true.mp test e h)
  · have test : senderLocalEdges.all (fun e =>
          decide (isColumn (.inl e.1) ≠ isColumn (.inr e.2))) = true := by decide +kernel
    exact fun e h => of_decide_eq_true (List.all_eq_true.mp test e h)
  · have test : rowSwitchSites.all
        (fun s => (rectVertices s).all (fun v => decide (isColumn v = false))) = true := by decide +kernel
    exact fun s h v hv => of_decide_eq_true
      (List.all_eq_true.mp (List.all_eq_true.mp test s h) v hv)
  · have test : columnSwitchSites.all (fun s => (rectVertices s).all isColumn) = true := by decide +kernel
    exact fun s h v hv => List.all_eq_true.mp (List.all_eq_true.mp test s h) v hv

end PEqualNP.Outside.L_lib_3080_aux

namespace PEqualNP.Outside.L_lib_3080_aux.Placement

open Finset

abbrev Edges (n : ℕ) := Finset (Fin n × Fin n)

def near {n : ℕ} (B : Edges n) (r : Fin n) : Finset (Fin n) :=
  univ.filter fun l => (l,r) ∈ B

lemma mem_near {n} {B : Edges n} {l r : Fin n} : l ∈ near B r ↔ (l,r) ∈ B := by
  simp [near]

lemma near_sum {n} (B : Edges n) : ∑ r : Fin n, (near B r).card = B.card := by
  classical
  let f (r : Fin n) (l : Fin n) : Fin n × Fin n := (l,r)
  have h (r : Fin n) : Function.Injective (f r) := fun _ _ e => congrArg Prod.fst e
  have eq : (univ : Finset (Fin n)).biUnion (fun r => (near B r).image (f r)) = B := by
    ext ⟨l,r⟩
    simp [f, mem_near]
  conv_rhs => rw [← eq]
  rw [card_biUnion]
  · exact (sum_congr rfl fun r _ => card_image_of_injective _ (h r)).symm
  · intro a _ b _ different
    rw [Function.onFun,disjoint_left]
    rintro e ha hb
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    obtain ⟨y,_,same⟩ := mem_image.mp hb
    exact different (congrArg Prod.snd same).symm

def avoid {n} (G : Edges n) (L R : Finset (Fin n)) : Edges n :=
  G.filter (fun e => e.1 ∉ L ∧ e.2 ∉ R)

lemma mem_avoid {n} {G : Edges n} {L R : Finset (Fin n)} {l r : Fin n} :
    (l,r) ∈ avoid G L R ↔ (l,r) ∈ G ∧ l ∉ L ∧ r ∉ R := by simp [avoid]

lemma avoid_card {n} (G : Edges n) (L R : Finset (Fin n)) :
    G.card ≤ (avoid G L R).card + (L.card + R.card) * n := by
  classical
  let gone : Edges n := G \ avoid G L R
  have incl : gone ⊆ L ×ˢ univ ∪ univ ×ˢ R := by
    intro e h
    rcases e with ⟨l,r⟩
    obtain ⟨inG,notIn⟩ := mem_sdiff.mp h
    by_cases hl : l ∈ L
    · exact mem_union_left _ (mem_product.mpr ⟨hl,mem_univ _⟩)
    · have hr : r ∈ R := by
        by_contra no
        exact notIn (mem_avoid.mpr ⟨inG,hl,no⟩)
      exact mem_union_right _ (mem_product.mpr ⟨mem_univ _,hr⟩)
  have goneCard := (card_le_card incl).trans (card_union_le _ _)
  rw [card_product,card_product,card_univ,Fintype.card_fin,mul_comm n R.card,← add_mul] at goneCard
  have sep : (avoid G L R).card + gone.card = G.card := by
    have sub : avoid G L R ⊆ G := filter_subset _ _
    unfold gone
    rw [card_sdiff_of_subset sub]
    exact Nat.add_sub_of_le (card_le_card sub)
  omega

lemma dense_avoid {n q : ℕ} (G : Edges n) (dense : n*n ≤ (2*q)*G.card)
    (L R : Finset (Fin n)) (budget : (4*q)*(L.card+R.card) ≤ n) :
    n*n ≤ (4*q)*(avoid G L R).card := by
  have lost := Nat.mul_le_mul_right n budget
  have whole := Nat.mul_le_mul_left (4*q) (avoid_card G L R)
  rw [Nat.mul_add,← Nat.mul_assoc (4*q) (L.card+R.card) n] at whole
  have lower : 2*(n*n) ≤ (4*q)*G.card :=
    (Nat.mul_le_mul_left 2 dense).trans_eq (by ring)
  omega

theorem dense_rectangle {n q : ℕ} (pos : 0<n) (large : 32*q^2<n)
    (G : Edges n) (dense : n*n ≤ (4*q)*G.card) :
    ∃ a b x y : Fin n, a≠b ∧ x≠y ∧
      (a,x) ∈ G ∧ (a,y) ∈ G ∧ (b,x) ∈ G ∧ (b,y) ∈ G := by
  classical
  by_contra absent
  let Triple := Σ c : Fin n, ↥(near G c) × ↥(near G c)
  let target (x : Triple) : ↥G ⊕ (Fin n × Fin n) :=
    if x.2.1.val=x.2.2.val then
      Sum.inl ⟨(x.2.1.val,x.1),mem_near.mp x.2.1.property⟩
    else Sum.inr (x.2.1.val,x.2.2.val)
  have inj : Function.Injective target := by
    rintro ⟨r,a,b⟩ ⟨s,c,d⟩ same
    by_cases ab : a.val=b.val <;> by_cases cd : c.val=d.val
    · simp only [target,ite_eq_left ab,ite_eq_left cd,Sum.inl.injEq,Subtype.mk.injEq] at same
      obtain ⟨val,rs⟩ := Prod.mk.inj same
      subst s
      have ac : a=c := Subtype.ext val
      have bd : b=d := Subtype.ext (ab.symm.trans (val.trans cd))
      subst c
      subst d
      rfl
    · have bad : False := by simpa only [target,ite_eq_left ab,ite_eq_right cd,Sum.inl_ne_inr] using same
      exact bad.elim
    · have bad : False := by simpa only [target,ite_eq_right ab,ite_eq_left cd,Sum.inr_ne_inl] using same
      exact bad.elim
    · simp only [target,ite_eq_right ab,ite_eq_right cd,Sum.inr.injEq] at same
      obtain ⟨ac,bd⟩ := Prod.mk.inj same
      have rs : r=s := by
        by_contra different
        exact absent ⟨a.val,b.val,r,s,ab,different,mem_near.mp a.property,
          ac.symm ▸ mem_near.mp c.property,mem_near.mp b.property,bd.symm ▸ mem_near.mp d.property⟩
      subst s
      have h₁ : a=c := Subtype.ext ac
      have h₂ : b=d := Subtype.ext bd
      subst c
      subst d
      rfl
  have pairs := Fintype.card_le_of_injective target inj
  have total : ∑ r : Fin n, (near G r).card^2 ≤ G.card+n*n := by
    simpa [Triple,Fintype.card_sigma,Fintype.card_prod,pow_two] using pairs
  have cauchy := sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun r : Fin n => (near G r).card)
  have upper : G.card^2 ≤ n*(G.card+n*n) := by
    rw [near_sum,card_univ,Fintype.card_fin] at cauchy
    exact cauchy.trans (Nat.mul_le_mul_left n total)
  have gc : G.card ≤ n*n := by
    simpa [Fintype.card_prod] using card_le_univ G
  have impossible : n^4 ≤ (32*q^2)*n^3 := calc
    _ = (n*n)^2 := by ring
    _ ≤ ((4*q)*G.card)^2 := Nat.pow_le_pow_left dense _
    _ = (4*q)^2*G.card^2 := by ring
    _ ≤ (4*q)^2*(n*(G.card+n*n)) := Nat.mul_le_mul_left _ upper
    _ ≤ (4*q)^2*(n*(n*n+n*n)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right gc _))
    _ = _ := by ring
  rw [pow_succ] at impossible
  have contradiction : n ≤ 32*q^2 :=
    Nat.le_of_mul_le_mul_right (by simpa [Nat.mul_comm] using impossible) (pow_pos pos _)
  omega

end PEqualNP.Outside.L_lib_3080_aux.Placement

namespace PEqualNP.Outside.L_lib_3080_aux.Placement

open Finset

lemma snoc_ports {α : Type*} {r : ℕ} {f : Fin r → Bool → α} {g : Bool → α}
    (old : Function.Injective (fun x : Fin r × Bool => f x.1 x.2))
    (two : Function.Injective g) (fresh : ∀ i b c, f i b ≠ g c) :
    Function.Injective (fun x : Fin (r+1) × Bool => ((Fin.snoc f g) : Fin (r+1) → Bool → α) x.1 x.2) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ same
  cases i using Fin.lastCases with
  | last =>
    cases j using Fin.lastCases with
    | last => exact Prod.ext rfl (two (by simpa using same))
    | cast j => exact (fresh j c b (by simpa using same.symm)).elim
  | cast i =>
    cases j using Fin.lastCases with
    | last => exact (fresh i b c (by simpa using same)).elim
    | cast j =>
      have h : (i,b)=(j,c) := old (by simpa using same)
      have hc : b=c := congrArg (fun z : Fin r × Bool => z.2) h
      exact Prod.ext (congrArg Fin.castSucc (congrArg Prod.fst h)) hc

lemma reserve_switches {n q r : ℕ} (positive : 0 < n) (large : 32*q^2 < n)
    (B : Fin r → Edges n) (dense : ∀ i, n*n ≤ (2*q)*(B i).card)
    (L R : Finset (Fin n)) (room : (4*q)*(L.card+R.card+4*r) ≤ n) :
    ∃ (l rports : Fin r → Bool → Fin n), Function.Injective (fun x : Fin r × Bool => l x.1 x.2) ∧
      Function.Injective (fun x : Fin r × Bool => rports x.1 x.2) ∧
      (∀ i b, l i b ∉ L ∧ rports i b ∉ R) ∧ (∀ i b c, (l i b,rports i c) ∈ B i) := by
  classical
  induction r with
  | zero => exact ⟨Fin.elim0,Fin.elim0,fun x => x.1.elim0,fun x => x.1.elim0,fun i => i.elim0,fun i => i.elim0⟩
  | succ r ih =>
    have smaller : (4*q)*(L.card+R.card+4*r) ≤ n :=
      (Nat.mul_le_mul_left _ (by omega)).trans room
    obtain ⟨l,rp,il,ir,safe,edges⟩ :=
      ih (fun i => B i.castSucc) (fun i => dense i.castSucc) smaller
    let last := B (Fin.last r)
    let FL := L ∪ univ.image (fun x : Fin r × Bool => l x.1 x.2)
    let FR := R ∪ univ.image (fun x : Fin r × Bool => rp x.1 x.2)
    have leftCard : FL.card ≤ L.card + 2*r := by
      apply (card_union_le _ _).trans
      apply Nat.add_le_add_left
      refine card_image_le.trans ?_
      simp [mul_comm]
    have rightCard : FR.card ≤ R.card + 2*r := by
      apply (card_union_le _ _).trans
      apply Nat.add_le_add_left
      refine card_image_le.trans ?_
      simp [mul_comm]
    have increased : (4*q)*(FL.card+FR.card) ≤ n :=
      (Nat.mul_le_mul_left _ (by omega)).trans smaller
    have ample := dense_avoid last (dense (Fin.last r)) FL FR increased
    obtain ⟨a,b,x,y,dab,dxy,ax,ay,bx,byy⟩ := dense_rectangle positive large (avoid last FL FR) ample
    let ml (c : Bool) := bif c then b else a
    let mr (c : Bool) := bif c then y else x
    have hrect (j c : Bool) : (ml j,mr c) ∈ avoid last FL FR := by
      cases j <;> cases c <;> simp_all [ml,mr]
    have lnew (c : Bool) : ml c ∉ FL := (mem_avoid.mp (hrect c false)).2.1
    have rnew (c : Bool) : mr c ∉ FR := (mem_avoid.mp (hrect false c)).2.2
    have iln : Function.Injective ml := by intro p q h; cases p <;> cases q <;> simp_all [ml]
    have irn : Function.Injective mr := by intro p q h; cases p <;> cases q <;> simp_all [mr]
    refine ⟨Fin.snoc l ml,Fin.snoc rp mr,snoc_ports il iln ?_,snoc_ports ir irn ?_,?_,?_⟩
    · intro i j c same
      exact lnew c (mem_union_right _ (mem_image.mpr ⟨(i,j),mem_univ _,same⟩))
    · intro i j c same
      exact rnew c (mem_union_right _ (mem_image.mpr ⟨(i,j),mem_univ _,same⟩))
    · intro i c
      cases i using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last]
        exact ⟨fun h => lnew c (mem_union_left _ h),fun h => rnew c (mem_union_left _ h)⟩
      | cast i => simpa using safe i c
    · intro i b c
      cases i using Fin.lastCases with
      | last => simpa using (mem_avoid.mp (hrect b c)).1
      | cast i => simpa using edges i b c

end PEqualNP.Outside.L_lib_3080_aux.Placement

namespace PEqualNP.Outside.L_lib_3080_aux.Placement

open Finset

lemma extendToEquiv {α : Type*} [Fintype α] [DecidableEq α] {a : ℕ}
    (ha : a ≤ Fintype.card α) (p : Fin a ↪ α) :
    ∃ e : Fin (Fintype.card α) ≃ α, ∀ i : Fin a, e ⟨i.val, Nat.lt_of_lt_of_le i.isLt ha⟩ = p i := by
  classical
  let img : Finset α := univ.image p
  have himg : img.card = a := by
    rw [card_image_of_injective _ p.injective, card_univ, Fintype.card_fin]
  let rest : Finset α := univ \ img
  have hrest : rest.card = Fintype.card α - a := by
    rw [show rest = univ \ img from rfl, card_sdiff, inter_univ, card_univ, himg]
  let eqR : Fin (Fintype.card α - a) ≃ ↥rest :=
    (Fin.castOrderIso hrest.symm).toEquiv.trans rest.equivFin.symm
  let g : Fin (Fintype.card α) → α := fun i =>
    if h : i.val < a then p ⟨i.val, h⟩
    else (eqR ⟨i.val - a, by have := i.isLt; omega⟩).val
  have hg_inj : Function.Injective g := by
    intro i j hij
    by_cases hi : i.val < a <;> by_cases hj : j.val < a
    · have hli : g i = p ⟨i.val, hi⟩ := by simp [g, hi]
      have hlj : g j = p ⟨j.val, hj⟩ := by simp [g, hj]
      rw [hli, hlj] at hij
      have := p.injective hij
      exact Fin.ext (by simpa using congrArg Fin.val this)
    · exfalso
      have hli : g i = p ⟨i.val, hi⟩ := by simp [g, hi]
      have hlj : g j = (eqR ⟨j.val - a, by have := j.isLt; omega⟩).val := by simp [g, hj]
      rw [hli, hlj] at hij
      have hmem : p ⟨i.val, hi⟩ ∈ img := mem_image_of_mem _ (mem_univ _)
      have hnot : (eqR ⟨j.val - a, by have := j.isLt; omega⟩).val ∈ rest := (eqR _).property
      rw [← hij] at hnot
      exact (mem_sdiff.mp hnot).2 hmem
    · exfalso
      have hli : g i = (eqR ⟨i.val - a, by have := i.isLt; omega⟩).val := by simp [g, hi]
      have hlj : g j = p ⟨j.val, hj⟩ := by simp [g, hj]
      rw [hli, hlj] at hij
      have hmem : p ⟨j.val, hj⟩ ∈ img := mem_image_of_mem _ (mem_univ _)
      have hnot : (eqR ⟨i.val - a, by have := i.isLt; omega⟩).val ∈ rest := (eqR _).property
      rw [hij] at hnot
      exact (mem_sdiff.mp hnot).2 hmem
    · have hli : g i = (eqR ⟨i.val - a, by have := i.isLt; omega⟩).val := by simp [g, hi]
      have hlj : g j = (eqR ⟨j.val - a, by have := j.isLt; omega⟩).val := by simp [g, hj]
      rw [hli, hlj] at hij
      have hval : eqR ⟨i.val - a, by have := i.isLt; omega⟩ =
          eqR ⟨j.val - a, by have := j.isLt; omega⟩ := Subtype.ext hij
      have hfin := eqR.injective hval
      have hsub : i.val - a = j.val - a := congrArg Fin.val hfin
      exact Fin.ext (by omega)
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, by simp⟩
  refine ⟨Equiv.ofBijective g hbij, fun i => ?_⟩
  simp [Equiv.ofBijective_apply, g]

theorem extendPartial {A B T : Type} [Fintype A] [Fintype B] [Fintype T]
    (size : Fintype.card A = Fintype.card B) (keys : T ↪ A) (assigned : T ↪ B) :
    ∃ e : A ≃ B, ∀ t, e (keys t) = assigned t := by
  classical
  let c := Fintype.equivFin T
  have aSize := Fintype.card_le_of_injective _ keys.injective
  have bSize := Fintype.card_le_of_injective _ assigned.injective
  obtain ⟨ea,ha⟩ := extendToEquiv aSize (c.symm.toEmbedding.trans keys)
  obtain ⟨eb,hb⟩ := extendToEquiv bSize (c.symm.toEmbedding.trans assigned)
  let e := ea.symm.trans ((finCongr size).trans eb)
  refine ⟨e,fun t => ?_⟩
  let i := c t
  have a : ea ⟨i.val,Nat.lt_of_lt_of_le i.isLt aSize⟩ = keys t := by
    simpa only [Function.Embedding.trans_apply,Equiv.coe_toEmbedding,i,Equiv.symm_apply_apply] using ha i
  have b : eb ⟨i.val,Nat.lt_of_lt_of_le i.isLt bSize⟩ = assigned t := by
    simpa only [Function.Embedding.trans_apply,Equiv.coe_toEmbedding,i,Equiv.symm_apply_apply] using hb i
  change eb (finCongr size (ea.symm (keys t))) = assigned t
  rw [←a,Equiv.symm_apply_apply]
  exact (congrArg eb (Fin.ext rfl)).trans b

end PEqualNP.Outside.L_lib_3080_aux.Placement

namespace PEqualNP.Outside.L_lib_3080_aux.Placement

abbrev LocalSlot := Fin 8 ⊕ (Fin 5 × Bool)

def sendPort (u : Fin 8) : LocalEdge :=
  senderLocalEdges[u.val]'(by exact u.isLt)

def sites : List SwitchSite := rowSwitchSites ++ columnSwitchSites

def switchPort (u : Fin 5) : SwitchSite :=
  sites[u.val]'(by exact u.isLt)

def leftSlot : LocalSlot → Fin 36
  | .inl b => (sendPort b).1
  | .inr (s,i) => bif i then (switchPort s).1.2 else (switchPort s).1.1

def rightSlot : LocalSlot → Fin 36
  | .inl b => (sendPort b).2
  | .inr (s,i) => bif i then (switchPort s).2.2 else (switchPort s).2.1

theorem leftSlot_inj : Function.Injective leftSlot := by decide +kernel
theorem rightSlot_inj : Function.Injective rightSlot := by decide +kernel

def turn (b : Fin 8) : Bool := isColumn (.inl (sendPort b).1)

theorem oppositeSide (b : Fin 8) : isColumn (.inr (sendPort b).2) = !(turn b) := by
  revert b
  decide +kernel

abbrev Key (g k pad : ℕ) := (Fin g × Fin k × Fin 36) ⊕ Fin pad
abbrev SelectedKey (g k : ℕ) := Fin 2 ⊕ (Fin g × Fin k × LocalSlot)

def selected {g k pad : ℕ} (pins : Fin 2 ↪ Fin pad) (slot : LocalSlot ↪ Fin 36) :
    SelectedKey g k ↪ Key g k pad :=
  ((Equiv.sumComm _ _).toEmbedding).trans
    ((Function.Embedding.prodMap (Function.Embedding.refl _) ((Function.Embedding.prodMap
      (Function.Embedding.refl _) slot))).sumMap pins)

def rectAddress {g k : ℕ} : (Fin g × Fin k × Fin 5) ≃ Fin (g*(k*5)) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

end PEqualNP.Outside.L_lib_3080_aux.Placement

namespace PEqualNP.Outside.L_lib_3080_aux.Placement

open Finset

def bankEdges {n q : ℕ} (bank : Fin n × Fin n → Fin q) (b : Fin q) : Edges n :=
  univ.filter (fun e => bank e=b)

lemma mem_bankEdges {n q : ℕ} (bank : Fin n × Fin n → Fin q) {b : Fin q} {e : Fin n×Fin n} :
    e ∈ bankEdges bank b ↔ bank e=b := by simp [bankEdges]

def rectCoordinates {g k : ℕ} :
    (Fin g × Fin k × Fin 5 × Bool) ≃ (Fin (g*(k*5)) × Bool) where
  toFun x := (rectAddress (x.1,x.2.1,x.2.2.1),x.2.2.2)
  invFun x :=
    let a := rectAddress.symm x.1
    (a.1,a.2.1,a.2.2,x.2)
  left_inv := by rintro ⟨i,j,s,b⟩; simp
  right_inv := by rintro ⟨addr,b⟩; simp

def extractSites {g k : ℕ} :
    (Fin g × Fin k × LocalSlot) ≃
      (Fin g × Fin k × Fin 8) ⊕ (Fin g × Fin k × Fin 5 × Bool) where
  toFun
    | (i,j,.inl b) => .inl (i,j,b)
    | (i,j,.inr (s,b)) => .inr (i,j,s,b)
  invFun
    | .inl (i,j,b) => (i,j,.inl b)
    | .inr (i,j,s,b) => (i,j,.inr (s,b))
  left_inv := by rintro ⟨i,j,b | ⟨s,b⟩⟩ <;> rfl
  right_inv := by rintro (⟨i,j,b⟩ | ⟨i,j,s,b⟩) <;> rfl

def sendCoordinates {g k : ℕ} :
    (Fin g × Fin k × Fin 8) ≃ (Fin g × (Fin 8 × Fin k)) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)

def disjointCombine {A B C : Type} (f : A ↪ C) (g : B ↪ C)
    (apart : ∀ a b, f a≠g b) : A ⊕ B ↪ C where
  toFun := Sum.elim f g
  inj' := by
    rintro (a | b) (a' | b') h
    · exact congrArg Sum.inl (f.injective h)
    · exact (apart a b' h).elim
    · exact (apart a' b h.symm).elim
    · exact congrArg Sum.inr (g.injective h)

lemma placeRoom {n q g k : ℕ} (qp : 0<q) (size : 1024*q*(q+g*k) ≤ n) :
    (4*q)*(4+36*(g*k)) ≤ n := by
  have h : 4*(4+36*(g*k)) ≤ 1024*(q+g*k) := by omega
  calc
    _ = q*(4*(4+36*(g*k))) := by ring
    _ ≤ q*(1024*(q+g*k)) := Nat.mul_le_mul_left _ h
    _ = _ := by ring
    _ ≤ _ := size

lemma placeLarge {n q g k : ℕ} (qp : 0<q) (size : 1024*q*(q+g*k) ≤ n) :
    32*q^2<n := by
  have h : 1024*q*q ≤ n := (Nat.mul_le_mul_left _ (Nat.le_add_right q (g*k))).trans size
  have mul := Nat.mul_pos qp qp
  nlinarith only [h,mul]

end PEqualNP.Outside.L_lib_3080_aux.Placement

namespace PEqualNP.Outside.L_lib_3080_aux.Placement

open Finset

variable {n q g k pad : ℕ}

structure Placed (bank : Fin n × Fin n → Fin q) (src dst : Fin g → Fin q)
    (pinL pinR : Fin 2 ↪ Fin n) (keyL keyR : Fin 2 ↪ Fin pad) where
  left : Key g k pad ≃ Fin n
  right : Key g k pad ≃ Fin n
  perms : Fin g → Finset (Equiv.Perm (Fin k))
  budget : ∀ i, k.factorial ≤ 4^(8*k)*(perms i).card
  leftPin : ∀ j, left (.inr (keyL j)) = pinL j
  rightPin : ∀ j, right (.inr (keyR j)) = pinR j
  send : ∀ i π, π ∈ perms i → ∀ b j, bank
    (left (.inl (i,j,(sendPort b).1)),right (.inl (i,trackImage turn π b j,(sendPort b).2))) = src i
  rect : ∀ i j s b c, bank (left (.inl (i,j,leftSlot (.inr (s,b)))),
    right (.inl (i,j,rightSlot (.inr (s,c))))) = dst i

def sBank : Fin 1 → Fin 2 := fun _ => 0

def rBank : Fin 1 → Fin 2 := fun _ => 1

def bipartition (A : Edges n) (e : Fin n × Fin n) : Fin 2 := if e ∈ A then 0 else 1

lemma bankZero (A : Edges n) : bankEdges (bipartition A) 0 = A := by
  ext e
  by_cases h : e ∈ A <;> simp [mem_bankEdges,bipartition,h]

lemma bankOne (A : Edges n) : bankEdges (bipartition A) 1 = Aᶜ := by
  ext e
  by_cases h : e ∈ A <;> simp [mem_bankEdges,bipartition,h]

theorem placeTwo (A : Edges n) (pinL pinR : Fin 2 ↪ Fin n) (keyL keyR : Fin 2 ↪ Fin pad)
    (kp : 0 < k) (size : 1024*k ≤ n) (equal : k*36+pad=n)
    (senderDense : n*n ≤ 3*A.card) (receiverDense : n*n ≤ 3*Aᶜ.card) :
    Nonempty (Placed (k:=k) (bipartition A) sBank rBank pinL pinR keyL keyR) := by
  classical
  let bank := bipartition A
  let dst := rBank
  let src := sBank
  let takenL := univ.image pinL
  let takenR := univ.image pinR
  have tl : takenL.card ≤ 2 := card_image_le.trans (by simp)
  have tr : takenR.card ≤ 2 := card_image_le.trans (by simp)
  have large : 32*2^2<n := by norm_num; omega
  have np : 0<n := by omega
  have rectRoom : (4*2)*(takenL.card+takenR.card+4*(1*(k*5))) ≤ n := by omega
  let color (_i : Fin (1*(k*5))) := bankEdges bank 1
  have dense (i : Fin (1*(k*5))) : n*n ≤ (2*2)*(color i).card := by
    dsimp [color,bank]
    rw [bankOne]
    omega
  obtain ⟨lr,rr,lri,rri,rSafe,rEdges⟩ :=
    reserve_switches (q := 2) np large color dense takenL takenR rectRoom
  let usedL := takenL ∪ univ.image (fun x : Fin (1*(k*5)) × Bool => lr x.1 x.2)
  let usedR := takenR ∪ univ.image (fun x : Fin (1*(k*5)) × Bool => rr x.1 x.2)
  have ml : usedL.card ≤ takenL.card + 2*(1*(k*5)) :=
    (card_union_le _ _).trans (Nat.add_le_add_left
      (card_image_le.trans (by simp [Fintype.card_prod,Nat.mul_comm])) _)
  have mr : usedR.card ≤ takenR.card + 2*(1*(k*5)) :=
    (card_union_le _ _).trans (Nat.add_le_add_left
      (card_image_le.trans (by simp [Fintype.card_prod,Nat.mul_comm])) _)
  have sendRoom : 12*(usedL.card+usedR.card+2*(8*k)) ≤ n := by omega
  obtain ⟨l,r,F,fCount,safe,sender⟩ :=
    PEqualNP.Outside.L_lib_3080_aux.sender_labels turn np A senderDense usedL usedR sendRoom
  let ls (_i : Fin 1) (x : Fin 8 × Fin k) := l x
  let rs (_i : Fin 1) (x : Fin 8 × Fin k) := r x
  let P (_i : Fin 1) := F
  have lsi : Function.Injective (fun x : Fin 1 × (Fin 8 × Fin k) => ls x.1 x.2) := by
    rintro ⟨a,j⟩ ⟨b,i⟩ eq
    exact Prod.ext (Subsingleton.elim _ _) (l.injective eq)
  have rsi : Function.Injective (fun x : Fin 1 × (Fin 8 × Fin k) => rs x.1 x.2) := by
    rintro ⟨a,j⟩ ⟨b,i⟩ eq
    exact Prod.ext (Subsingleton.elim _ _) (r.injective eq)
  have sSafe (_i : Fin 1) (x : Fin 8 × Fin k) : l x ∉ usedL ∧ r x ∉ usedR := safe x.1 x.2
  have sCounts (_i : Fin 1) : k.factorial ≤ 4^(8*k)*F.card := fCount
  have sEdges (i : Fin 1) (p : Equiv.Perm (Fin k)) (hp : p ∈ P i) (b : Fin 8) (j : Fin k) :
      (ls i (b,j),rs i (b,trackImage turn p b j)) ∈ bankEdges bank (src i) := by
    change (l (b,j),r (b,trackImage turn p b j)) ∈ bankEdges (bipartition A) 0
    rw [bankZero]
    exact sender p hp b j
  let rectL := rectCoordinates.toEmbedding.trans ⟨fun x => lr x.1 x.2,lri⟩
  let rectR := rectCoordinates.toEmbedding.trans ⟨fun x => rr x.1 x.2,rri⟩
  let sendL := sendCoordinates.toEmbedding.trans ⟨fun x => ls x.1 x.2,lsi⟩
  let sendR := sendCoordinates.toEmbedding.trans ⟨fun x => rs x.1 x.2,rsi⟩
  have apartL (a : Fin 1 × Fin k × Fin 8) (b : Fin 1 × Fin k × Fin 5 × Bool) :
      sendL a ≠ rectL b := by
    rcases a with ⟨i,j,z⟩
    rcases b with ⟨i',j',z',p⟩
    intro same
    exact (sSafe i (z,j)).1 (mem_union_right _ (mem_image.mpr
      ⟨(rectAddress (i',j',z'),p),mem_univ _,same.symm⟩))
  have apartR (a : Fin 1 × Fin k × Fin 8) (b : Fin 1 × Fin k × Fin 5 × Bool) :
      sendR a ≠ rectR b := by
    rcases a with ⟨i,j,z⟩
    rcases b with ⟨i',j',z',p⟩
    intro same
    exact (sSafe i (z,j)).2 (mem_union_right _ (mem_image.mpr
      ⟨(rectAddress (i',j',z'),p),mem_univ _,same.symm⟩))
  let occupiedL := extractSites.toEmbedding.trans (disjointCombine sendL rectL apartL)
  let occupiedR := extractSites.toEmbedding.trans (disjointCombine sendR rectR apartR)
  have pinnedL (p : Fin 2) (a : Fin 1 × Fin k × LocalSlot) : pinL p ≠ occupiedL a := by
    rintro same
    have pinMem : pinL p ∈ takenL := mem_image.mpr ⟨p,mem_univ _,rfl⟩
    rcases a with ⟨i,j,b | ⟨s,b⟩⟩
    · exact (sSafe i (b,j)).1 (mem_union_left _ (Eq.mp (congrArg (fun v : Fin n => v ∈ takenL) same) pinMem))
    · exact (rSafe (rectAddress (i,j,s)) b).1 (Eq.mp (congrArg (fun v : Fin n => v ∈ takenL) same) pinMem)
  have pinnedR (p : Fin 2) (a : Fin 1 × Fin k × LocalSlot) : pinR p ≠ occupiedR a := by
    rintro same
    have pinMem : pinR p ∈ takenR := mem_image.mpr ⟨p,mem_univ _,rfl⟩
    rcases a with ⟨i,j,b | ⟨s,b⟩⟩
    · exact (sSafe i (b,j)).2 (mem_union_left _ (Eq.mp (congrArg (fun v : Fin n => v ∈ takenR) same) pinMem))
    · exact (rSafe (rectAddress (i,j,s)) b).2 (Eq.mp (congrArg (fun v : Fin n => v ∈ takenR) same) pinMem)
  have cardEq : Fintype.card (Key 1 k pad) = Fintype.card (Fin n) := by
    simpa only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Nat.one_mul] using equal
  obtain ⟨left,lBind⟩ := extendPartial cardEq
    (selected keyL ⟨leftSlot,leftSlot_inj⟩) (disjointCombine pinL occupiedL pinnedL)
  obtain ⟨right,rBind⟩ := extendPartial cardEq
    (selected keyR ⟨rightSlot,rightSlot_inj⟩) (disjointCombine pinR occupiedR pinnedR)
  have lPos (i : Fin 1) (j : Fin k) (slot : LocalSlot) :
      left (.inl (i,j,leftSlot slot)) = occupiedL (i,j,slot) := lBind (.inr (i,j,slot))
  have rPos (i : Fin 1) (j : Fin k) (slot : LocalSlot) :
      right (.inl (i,j,rightSlot slot)) = occupiedR (i,j,slot) := rBind (.inr (i,j,slot))
  refine ⟨⟨left,right,P,sCounts,fun j => lBind (.inl j),fun j => rBind (.inl j),?_,?_⟩⟩
  · intro i p hp b j
    change bank (left (.inl (i,j,leftSlot (.inl b))),
      right (.inl (i,trackImage turn p b j,rightSlot (.inl b)))) = src i
    rw [lPos,rPos]
    exact (mem_bankEdges bank).mp (sEdges i p hp b j)
  · intro i j s b c
    rw [lPos,rPos]
    have h := rEdges (rectAddress (i,j,s)) b c
    have h' : (lr (rectAddress (i,j,s)) b, rr (rectAddress (i,j,s)) c) ∈
        bankEdges bank (dst i) := by simpa only [color,dst,rBank] using h
    exact (mem_bankEdges bank).mp h'

end PEqualNP.Outside.L_lib_3080_aux.Placement

namespace PEqualNP.Outside.L_lib_3080_aux
abbrev PairQuery (I : Type) := (I → Bool) × (I → Bool)
end PEqualNP.Outside.L_lib_3080_aux

namespace PEqualNP.Outside.L_lib_3080_aux.Placement

open Finset Equiv

variable {n q g k pad : ℕ}
variable {bank : Fin n × Fin n → Fin q} {src dst : Fin g → Fin q}
variable {pinL pinR : Fin 2 ↪ Fin n} {keyL keyR : Fin 2 ↪ Fin pad}

def selectCoord (b : Bool) (p : Perm (Fin k)) (j : Fin k) : Fin k :=
  if b then p j else j

def leftAt (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (i : Fin g) (j : Fin k) (a : LocalLeft) : Fin n :=
  L.left (.inl (i,j,a))

def rightAt (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (i : Fin g) (j : Fin k) (b : LocalRight) : Fin n :=
  L.right (.inl (i,j,b))

def physical (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (i : Fin g) (p : Perm (Fin k)) (j : Fin k) : LocalVertex → Fin n ⊕ Fin n
  | .inl a => .inl (leftAt L i (selectCoord (isColumn (.inl a)) p j) a)
  | .inr b => .inr (rightAt L i (selectCoord (isColumn (.inr b)) p j) b)

def physicalEdge (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (i : Fin g) (p : Perm (Fin k)) (j : Fin k)
    (e : LocalEdge) : Fin n × Fin n :=
  (leftAt L i (selectCoord (isColumn (.inl e.1)) p j) e.1,
    rightAt L i (selectCoord (isColumn (.inr e.2)) p j) e.2)

lemma coord_inj (b : Bool) (p : Perm (Fin k)) : Function.Injective (selectCoord b p) := by
  cases b
  · exact fun _ _ h => h
  · exact p.injective

theorem allPlaces_inj (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (p : Fin g → Perm (Fin k)) :
    Function.Injective (fun v : Fin g × Fin k × LocalVertex => physical L v.1 (p v.1) v.2.1 v.2.2) := by
  rintro ⟨i,j,a | b⟩ ⟨u,v,c | d⟩ same
  · have eq := L.left.injective (Sum.inl.inj same)
    have first := Prod.mk.inj (Sum.inl.inj eq)
    have second := Prod.mk.inj first.2
    obtain rfl := first.1
    obtain rfl := second.2
    obtain rfl := coord_inj _ _ second.1
    rfl
  · cases same
  · cases same
  · have eq := L.right.injective (Sum.inr.inj same)
    have first := Prod.mk.inj (Sum.inl.inj eq)
    have second := Prod.mk.inj first.2
    obtain rfl := first.1
    obtain rfl := second.2
    obtain rfl := coord_inj _ _ second.1
    rfl

def staticBlock (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (i : Fin g) : Edges n :=
  univ.biUnion (fun j : Fin k => staticLocalEdges.toFinset.image (physicalEdge L i 1 j))

def sendBlock (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (i : Fin g) (p : Perm (Fin k)) : Edges n :=
  univ.biUnion (fun j : Fin k => senderLocalEdges.toFinset.image (physicalEdge L i p j))

def selectedSwitch (s : Fin 5) (toggle x : Bool) : LocalEdge :=
  (leftSlot (.inr (s,x)),rightSlot (.inr (s,x ^^ toggle)))

def placeSwitch (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (i : Fin g) (j : Fin k) (s : Fin 5) (toggle x : Bool) :
    Fin n × Fin n :=
  (leftAt L i j (selectedSwitch s toggle x).1,rightAt L i j (selectedSwitch s toggle x).2)

def rowBlock (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (i : Fin g) (x : Fin k → Bool) : Edges n :=
  univ.image (fun a : Fin k × Fin 4 × Bool => placeSwitch L i a.1 a.2.1.castSucc (x a.1) a.2.2)

def colBlock (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (i : Fin g) (y : Fin k → Bool) : Edges n :=
  univ.image (fun a : Fin k × Bool => placeSwitch L i a.1 (Fin.last 4) (y a.1) a.2)

def receiveBlock (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (i : Fin g) (x : PairQuery (Fin k)) : Edges n :=
  rowBlock L i x.1 ∪ colBlock L i x.2

lemma receive_bank (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (i : Fin g) (x : PairQuery (Fin k)) {e : Fin n×Fin n}
    (h : e ∈ receiveBlock L i x) : bank e=dst i := by
  rcases mem_union.mp h with h | h
  · obtain ⟨⟨j,s,b⟩,_,rfl⟩ := mem_image.mp h
    exact L.rect i j s.castSucc b (b ^^ x.1 j)
  · obtain ⟨⟨j,b⟩,_,rfl⟩ := mem_image.mp h
    exact L.rect i j (Fin.last 4) b (b ^^ x.2 j)

lemma everySend (e : LocalEdge) (h : e ∈ senderLocalEdges) :
    ∃ b : Fin 8, sendPort b=e := by
  obtain ⟨i,bd,eq⟩ := List.mem_iff_getElem.mp h
  exact ⟨⟨i,bd⟩,eq⟩

lemma physSender (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (i : Fin g) (p : Perm (Fin k)) (j : Fin k) (b : Fin 8)
    (hp : p ∈ L.perms i) : bank (physicalEdge L i p j (sendPort b)) = src i := by
  have ends := oppositeSide b
  have leftFlag : isColumn (.inl (sendPort b).1) = turn b := rfl
  cases h : turn b
  · simp only [h,Bool.not_false] at ends
    simpa only [physicalEdge,leftFlag,h,ends,selectCoord,Bool.false_eq_true,ite_false,ite_true,
      trackImage,Bool.cond_false,leftAt,rightAt] using L.send i p hp b j
  · simp only [h,Bool.not_true] at ends
    simpa only [physicalEdge,leftFlag,h,ends,selectCoord,Bool.false_eq_true,ite_false,ite_true,
      trackImage,Bool.cond_true,Equiv.symm_apply_apply,leftAt,rightAt] using L.send i p hp b (p j)

lemma send_bank (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (i : Fin g) (p : Perm (Fin k)) (hp : p ∈ L.perms i)
    {e : Fin n×Fin n} (h : e ∈ sendBlock L i p) : bank e=src i := by
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
  obtain ⟨v,mem,rfl⟩ := mem_image.mp hj
  obtain ⟨b,rfl⟩ := everySend v (List.mem_toFinset.mp mem)
  exact physSender L i p j b hp

end PEqualNP.Outside.L_lib_3080_aux.Placement

namespace PEqualNP.Outside.L_lib_3080_aux.Placement

open Finset Equiv

variable {n q g k pad : ℕ}
variable {bank : Fin n × Fin n → Fin q} {src dst : Fin g → Fin q}
variable {pinL pinR : Fin 2 ↪ Fin n} {keyL keyR : Fin 2 ↪ Fin pad}

lemma staticInvariant (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (i : Fin g) (p : Perm (Fin k)) (j : Fin k)
    (e : LocalEdge) (he : e ∈ staticLocalEdges) : physicalEdge L i p j e ∈ staticBlock L i := by
  have h := localRoles.2.2.2.1 e he
  apply mem_biUnion.mpr
  refine ⟨selectCoord (isColumn (.inl e.1)) p j,mem_univ _,mem_image.mpr ⟨e,List.mem_toFinset.mpr he,?_⟩⟩
  simp only [physicalEdge,←h]
  cases isColumn (.inl e.1) <;> rfl

lemma rowSites : rowSwitchSites = List.ofFn (fun s : Fin 4 => switchPort s.castSucc) := by
  decide +kernel

lemma colSites : columnSwitchSites = [switchPort (Fin.last 4)] := by
  decide +kernel

lemma selectedMem (s : Fin 5) (t : Bool) (e : LocalEdge)
    (h : e ∈ switchPair (switchPort s) t) : ∃ b, selectedSwitch s t b = e := by
  cases t <;> simp only [switchPair,Bool.false_eq_true,ite_false,ite_true,List.mem_cons,List.mem_nil_iff,
    or_false] at h
  all_goals
    rcases h with rfl | rfl
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩

lemma selectedRole (s : Fin 5) (t b : Bool) :
    isColumn (.inl (selectedSwitch s t b).1) = decide (s = Fin.last 4) ∧
    isColumn (.inr (selectedSwitch s t b).2) = decide (s = Fin.last 4) := by
  revert s t b
  decide +kernel

lemma physSwitch (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (i : Fin g) (p : Perm (Fin k)) (j : Fin k)
    (s : Fin 5) (t b : Bool) :
    physicalEdge L i p j (selectedSwitch s t b) =
      placeSwitch L i (selectCoord (decide (s = Fin.last 4)) p j) s t b := by
  simp only [physicalEdge, placeSwitch, (selectedRole s t b).1, (selectedRole s t b).2]

lemma recipe_mem (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (i : Fin g) (p : Perm (Fin k)) (j : Fin k)
    (xy : PairQuery (Fin k)) (e : LocalEdge) (he : e ∈ localRecipe (xy.1 j) (xy.2 (p j))) :
    physicalEdge L i p j e ∈ staticBlock L i ∪ sendBlock L i p ∪ receiveBlock L i xy := by
  have h := List.mem_toFinset.mp he
  simp only [localRecipe,List.mem_append,List.mem_flatMap] at h
  rcases h with ((h|h)|⟨s,hs,he⟩)|⟨s,hs,he⟩
  · exact mem_union_left _ (mem_union_left _ (staticInvariant L i p j e h))
  · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
      ⟨j,mem_univ _,mem_image_of_mem _ (List.mem_toFinset.mpr h)⟩))
  · rw [rowSites,List.mem_ofFn] at hs
    obtain ⟨a,rfl⟩ := hs
    obtain ⟨b,rfl⟩ := selectedMem a.castSucc _ _ he
    have ha : a.castSucc ≠ Fin.last 4 := Fin.castSucc_ne_last a
    rw [physSwitch]
    exact mem_union_right _ (mem_union_left _ (mem_image.mpr
      ⟨(j,a,b),mem_univ _,by simp only [selectCoord,ha,decide_false,Bool.false_eq_true,ite_false]⟩))
  · rw [colSites,List.mem_singleton] at hs
    subst s
    obtain ⟨b,rfl⟩ := selectedMem (Fin.last 4) _ _ he
    rw [physSwitch]
    exact mem_union_right _ (mem_union_right _ (mem_image.mpr
      ⟨(p j,b),mem_univ _,by simp [selectCoord]⟩))

lemma localChain (x y : Bool) (b : Fin 2) :
    (trace x y b).IsChain (fun u v => ∃ e ∈ localRecipe x y,
      (u = Sum.inl e.1 ∧ v = Sum.inr e.2) ∨ (u = Sum.inr e.2 ∧ v = Sum.inl e.1)) := by
  revert b
  cases x <;> cases y <;> decide +kernel

end PEqualNP.Outside.L_lib_3080_aux.Placement

namespace PEqualNP.Outside.L_lib_3080_aux.Placement

open Finset Equiv

variable {n q g k pad : ℕ}
variable {bank : Fin n × Fin n → Fin q} {src dst : Fin g → Fin q}
variable {pinL pinR : Fin 2 ↪ Fin n} {keyL keyR : Fin 2 ↪ Fin pad}

def mark (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (i : Fin g) (j h : Fin k) (a b : LocalSlot) : Fin n × Fin n :=
  (leftAt L i j (leftSlot a),rightAt L i h (rightSlot b))

lemma leftKey_eq (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) {i u : Fin g} {j v : Fin k} {a b : LocalLeft}
    (h : leftAt L i j a = leftAt L u v b) : i=u ∧ j=v ∧ a=b := by
  have e := Prod.mk.inj (Sum.inl.inj (L.left.injective h))
  exact ⟨e.1,(Prod.mk.inj e.2).1,(Prod.mk.inj e.2).2⟩

lemma rightKey_eq (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) {i u : Fin g} {j v : Fin k} {a b : LocalRight}
    (h : rightAt L i j a = rightAt L u v b) : i=u ∧ j=v ∧ a=b := by
  have e := Prod.mk.inj (Sum.inl.inj (L.right.injective h))
  exact ⟨e.1,(Prod.mk.inj e.2).1,(Prod.mk.inj e.2).2⟩

lemma slot_eq (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) {i u : Fin g} {j v h w : Fin k} {a b c d : LocalSlot}
    (eq : mark L i j h a b = mark L u v w c d) : i=u ∧ j=v ∧ h=w ∧ a=c ∧ b=d := by
  have l := leftKey_eq L (congrArg Prod.fst eq)
  have r := rightKey_eq L (congrArg Prod.snd eq)
  exact ⟨l.1,l.2.1,r.2.1,leftSlot_inj l.2.2,rightSlot_inj r.2.2⟩

lemma senderForm (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (i : Fin g) (p : Perm (Fin k)) (j : Fin k) (b : Fin 8) :
    physicalEdge L i p j (sendPort b) =
      mark L i (selectCoord (turn b) p j) (selectCoord (!(turn b)) p j) (.inl b) (.inl b) := by
  simp only [physicalEdge,mark,oppositeSide,turn]
  rfl

lemma notFixedSender (b : Fin 8) : (leftSlot (.inl b),rightSlot (.inl b)) ∉ staticLocalEdges := by
  revert b
  decide +kernel

lemma notFixedSwitch (s : Fin 5) (u v : Bool) :
    (leftSlot (.inr (s,u)),rightSlot (.inr (s,v))) ∉ staticLocalEdges := by
  revert s u v
  decide +kernel

lemma mark_not_static (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (i u : Fin g) (j h : Fin k) (a b : LocalSlot)
    (hf : (leftSlot a,rightSlot b) ∉ staticLocalEdges) :
    mark L i j h a b ∉ staticBlock L u := by
  intro mem
  obtain ⟨v,_,mem⟩ := mem_biUnion.mp mem
  obtain ⟨e,he,eq⟩ := mem_image.mp mem
  have l : e.1 = leftSlot a := (leftKey_eq L (congrArg Prod.fst eq)).2.2
  have r : e.2 = rightSlot b := (rightKey_eq L (congrArg Prod.snd eq)).2.2
  have h : e = (leftSlot a,rightSlot b) := Prod.ext l r
  exact hf (h ▸ List.mem_toFinset.mp he)

lemma markerSender (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (i u : Fin g) (p : Perm (Fin k)) (j h : Fin k) :
    mark L i j h (.inl 0) (.inl 0) ∈ sendBlock L u p ↔ i=u ∧ h=p j := by
  constructor
  · intro mem
    obtain ⟨v,_,mem⟩ := mem_biUnion.mp mem
    obtain ⟨e,he,eq⟩ := mem_image.mp mem
    obtain ⟨b,rfl⟩ := everySend e (List.mem_toFinset.mp he)
    rw [senderForm] at eq
    have z := slot_eq L eq
    have hb : b = 0 := Sum.inl.inj z.2.2.2.1
    subst b
    change u=i ∧ v=j ∧ p v=h ∧ _ at z
    exact ⟨z.1.symm,z.2.2.1.symm.trans (congrArg p z.2.1)⟩
  · rintro ⟨rfl,rfl⟩
    refine mem_biUnion.mpr ⟨j,mem_univ _,mem_image.mpr ⟨sendPort 0,?_,?_⟩⟩
    · exact List.mem_toFinset.mpr (List.getElem_mem (l:=senderLocalEdges) (n:=0) (by decide))
    · rw [senderForm]
      rfl

lemma switchForm (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (i : Fin g) (j : Fin k) (s : Fin 5) (b t : Bool) :
    placeSwitch L i j s t b = mark L i j j (.inr (s,b)) (.inr (s,b ^^ t)) := rfl

lemma termReceive (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) {i : Fin g} {xy : PairQuery (Fin k)} {e : Fin n×Fin n}
    (mem : e ∈ receiveBlock L i xy) :
    ∃ j s b, e = mark L i j j (.inr (s,b)) (.inr (s,b ^^
      (if s = Fin.last 4 then xy.2 j else xy.1 j))) := by
  rcases mem_union.mp mem with hr|hc
  · obtain ⟨⟨j,s,b⟩,_,rfl⟩ := mem_image.mp hr
    exact ⟨j,s.castSucc,b,by rw [switchForm,if_neg (Fin.castSucc_ne_last s)]⟩
  · obtain ⟨⟨j,b⟩,_,rfl⟩ := mem_image.mp hc
    exact ⟨j,Fin.last 4,b,by rw [switchForm,if_pos rfl]⟩

lemma markerReceive (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (i u : Fin g) (xy : PairQuery (Fin k)) (j : Fin k) (s : Fin 5) :
    mark L i j j (.inr (s,false)) (.inr (s,true)) ∈ receiveBlock L u xy ↔
      i=u ∧ (if s = Fin.last 4 then xy.2 j else xy.1 j)=true := by
  constructor
  · intro mem
    obtain ⟨v,a,b,eq⟩ := termReceive L mem
    obtain ⟨rfl,rfl,_,left,right⟩ := slot_eq L eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj left)
    exact ⟨rfl,by simpa using (Prod.mk.inj (Sum.inr.inj right)).2.symm⟩
  · rintro ⟨rfl,bit⟩
    by_cases hs : s = Fin.last 4
    · subst s
      change xy.2 j = true at bit
      exact mem_union_right _ (mem_image.mpr
        ⟨(j,false),mem_univ _,by simp only [switchForm,Prod.fst,Prod.snd,bit,Bool.false_xor]⟩)
    · let a : Fin 4 := ⟨s.val,Nat.lt_of_le_of_ne (Nat.le_of_lt_succ s.isLt) (fun h => hs (Fin.ext h))⟩
      have eq : a.castSucc = s := Fin.ext rfl
      rw [if_neg hs] at bit
      exact mem_union_left _ (mem_image.mpr
        ⟨(j,a,false),mem_univ _,by simp only [switchForm,Prod.fst,Prod.snd,eq,bit,Bool.false_xor]⟩)

end PEqualNP.Outside.L_lib_3080_aux.Placement

namespace PEqualNP.Outside.L_lib_3080_aux.PathComposition

open Finset

structure Block (α : Type*) (R : α → α → Prop) where
  length : ℕ
  path : Fin 2 → List α
  length_eq : ∀ b, (path b).length = length
  together : (path 0 ++ path 1).Nodup
  chained : ∀ b, (path b).IsChain R
  entrance : Fin 2 → α
  exit : Fin 2 → α
  step : Equiv.Perm (Fin 2)
  head_eq : ∀ b, (path b).head? = some (entrance b)
  last_eq : ∀ b, (path b).getLast? = some (exit (step b))

namespace Block

variable {α : Type*} {R : α → α → Prop}

lemma path_ne_nil (P : Block α R) (b : Fin 2) : P.path b ≠ [] := by
  intro z
  have h := P.head_eq b
  simp [z] at h

lemma side_pair (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

lemma stepDistinct (p : Equiv.Perm (Fin 2)) : p 0 ≠ p 1 := by
  exact fun e => (by decide : (0 : Fin 2) ≠ 1) (p.injective e)

lemma permPaths (P : Block α R) (e : Equiv.Perm (Fin 2)) :
    List.Perm (P.path (e 0) ++ P.path (e 1)) (P.path 0 ++ P.path 1) := by
  rcases side_pair (e 0) with h₀ | h₀ <;> rcases side_pair (e 1) with h₁ | h₁
  · exact (stepDistinct e (h₀.trans h₁.symm)).elim
  · simp [h₀,h₁]
  · simpa only [h₀,h₁] using List.perm_append_comm (l₁ := P.path 1) (l₂ := P.path 0)
  · exact (stepDistinct e (h₀.trans h₁.symm)).elim

lemma interleave (P Q : Block α R) :
    List.Perm ((P.path 0 ++ Q.path (P.step 0)) ++ (P.path 1 ++ Q.path (P.step 1)))
      ((P.path 0 ++ P.path 1) ++ (Q.path 0 ++ Q.path 1)) := by
  have move := ((List.perm_append_comm (l₁ := Q.path (P.step 0)) (l₂ := P.path 1)).append_right
    (Q.path (P.step 1))).append_left (P.path 0)
  have reform : List.Perm ((P.path 0 ++ Q.path (P.step 0)) ++ (P.path 1 ++ Q.path (P.step 1)))
      ((P.path 0 ++ P.path 1) ++ (Q.path (P.step 0) ++ Q.path (P.step 1))) := by
    simpa only [List.append_assoc] using move
  exact reform.trans ((Q.permPaths P.step).append_left _)

variable [DecidableEq α]

def support (P : Block α R) : Finset α := (P.path 0 ++ P.path 1).toFinset

lemma mem_support (P : Block α R) (x : α) : x ∈ P.support ↔ ∃ b, x ∈ P.path b := by
  simp only [support,List.mem_toFinset,List.mem_append]
  constructor
  · rintro (h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
  · rintro ⟨b,hb⟩
    rcases side_pair b with rfl|rfl
    · exact Or.inl hb
    · exact Or.inr hb

def splice (P Q : Block α R) (apart : Disjoint P.support Q.support)
    (link : ∀ b : Fin 2, R (P.exit b) (Q.entrance b)) : Block α R where
  length := P.length + Q.length
  path b := P.path b ++ Q.path (P.step b)
  length_eq b := by simp [P.length_eq,Q.length_eq]
  together := by
    apply (P.interleave Q).nodup_iff.mpr
    refine P.together.append Q.together ?_
    intro x xp xq
    exact Finset.disjoint_left.mp apart (List.mem_toFinset.mpr xp) (List.mem_toFinset.mpr xq)
  chained b := by
    apply (P.chained b).append (Q.chained (P.step b))
    intro a ha c hc
    rw [P.last_eq] at ha
    rw [Q.head_eq] at hc
    simp only [Option.mem_some_iff] at ha hc
    subst a; subst c; exact link (P.step b)
  entrance := P.entrance
  exit := Q.exit
  step := P.step.trans Q.step
  head_eq b := by rw [List.head?_append_of_ne_nil _ (P.path_ne_nil b),P.head_eq]
  last_eq b := by
    rw [List.getLast?_append_of_ne_nil _ (Q.path_ne_nil (P.step b)),Q.last_eq]
    rfl

lemma splice_support (P Q : Block α R) (apart) (link) :
    (splice P Q apart link).support = P.support ∪ Q.support := by
  ext x
  simp only [support, splice, List.mem_toFinset,Finset.mem_union]
  exact (P.interleave Q).mem_iff.trans List.mem_append

def lastBlock (P : Block α R) : List (Block α R) → Block α R
  | [] => P
  | Q::rest => lastBlock Q rest

def effect : List (Block α R) → Equiv.Perm (Fin 2)
  | [] => Equiv.refl _
  | P::rest => P.step.trans (effect rest)

def connected (P Q : Block α R) : Prop := ∀ b, R (P.exit b) (Q.entrance b)

def separate (P Q : Block α R) : Prop := Disjoint P.support Q.support

theorem concatenate (P : Block α R) (more : List (Block α R))
    (links : (P::more).IsChain connected) (distinct : (P::more).Pairwise separate) :
    ∃ W : Block α R,
      W.length = ((P::more).map (·.length)).sum ∧
      W.entrance = P.entrance ∧ W.exit = (lastBlock P more).exit ∧ W.step = effect (P::more) ∧
      ∀ x, x ∈ W.support ↔ ∃ B ∈ P::more, x ∈ B.support := by
  induction more generalizing P with
  | nil => exact ⟨P, by simp, rfl, rfl, by simp [effect], fun x => by simp⟩
  | cons Q rest ih =>
    have link : connected P Q := (List.isChain_cons.mp links).1 _ (by simp)
    have d := List.pairwise_cons.mp distinct
    obtain ⟨V,len,enter,leave,route,keys⟩ := ih Q links.tail d.2
    have apart : Disjoint P.support V.support := by
      apply Finset.disjoint_left.mpr
      intro x xp xv
      obtain ⟨B,hB,hx⟩ := (keys x).mp xv
      exact Finset.disjoint_left.mp (d.1 B hB) xp hx
    have pvc : ∀ b, R (P.exit b) (V.entrance b) := by simpa [connected,enter] using link
    refine ⟨splice P V apart pvc, ?_,rfl,?_,?_,?_⟩
    · simp [splice,len]
    · exact leave
    · simp [splice,route,effect]
    · intro x
      rw [splice_support,Finset.mem_union,keys]
      constructor
      · rintro (xp | ⟨B,hB,hx⟩)
        · exact ⟨P,by simp,xp⟩
        · exact ⟨B,List.mem_cons_of_mem _ hB,hx⟩
      · rintro ⟨B,hB,hx⟩
        rcases List.mem_cons.mp hB with rfl | hB
        · exact Or.inl hx
        · exact Or.inr ⟨B,hB,hx⟩

end Block

def switch (flag : Bool) : Equiv.Perm (Fin 2) :=
  if flag then Equiv.swap 0 1 else Equiv.refl _

lemma switch_trans (a b : Bool) : (switch a).trans (switch b) = switch (a ^^ b) := by
  cases a <;> cases b <;> apply Equiv.ext <;> intro i <;> fin_cases i <;> decide +kernel

end PEqualNP.Outside.L_lib_3080_aux.PathComposition
namespace PEqualNP.Outside.L_lib_3080_aux.PathComposition.Block

variable {α : Type*} {R : α → α → Prop}

def indexOf (P : Block α R) {a : ℕ} (len : P.length = a) (p : Fin 2 × Fin a) : α :=
  (P.path p.1).get ⟨p.2.val,by rw [P.length_eq,len]; exact p.2.isLt⟩

lemma index_mem (P : Block α R) {a : ℕ} (len : P.length = a) (p : Fin 2 × Fin a) :
    indexOf P len p ∈ P.path p.1 := List.get_mem _ _

lemma index_inj (P : Block α R) {a : ℕ} (len : P.length = a) : Function.Injective (indexOf P len) := by
  rintro ⟨b,i⟩ ⟨c,j⟩ same
  have bEq : b = c := by
    by_contra n
    have hi := index_mem P len ⟨b,i⟩
    have hj := index_mem P len ⟨c,j⟩
    have dis := P.together.disjoint
    rcases side_pair b with rfl | rfl <;> rcases side_pair c with rfl | rfl
    · exact n rfl
    · exact dis hi (same.symm ▸ hj)
    · exact dis hj (same ▸ hi)
    · exact n rfl
  subst c
  have hn : (P.path b).Nodup := by
    rcases side_pair b with rfl|rfl
    · exact P.together.of_append_left
    · exact P.together.of_append_right
  have h := hn.injective_get same
  exact Prod.ext rfl (Fin.ext (congrArg (fun x : Fin (P.path b).length => x.val) h))

lemma index_first (P : Block α R) {a : ℕ} (len : P.length = a+1) (b : Fin 2) :
    indexOf P len (b,0) = P.entrance b := by
  have hz : 0 < (P.path b).length := by rw [P.length_eq,len]; omega
  have h := P.head_eq b
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hz] at h
  exact Option.some.inj h

lemma index_last (P : Block α R) {a : ℕ} (len : P.length = a+1) (b : Fin 2) :
    indexOf P len (b,Fin.last a) = P.exit (P.step b) := by
  have hz : a < (P.path b).length := by rw [P.length_eq,len]; omega
  have hi : (P.path b).length - 1 = a := by rw [P.length_eq,len]; omega
  have h := P.last_eq b
  rw [List.getLast?_eq_getElem?, hi, List.getElem?_eq_getElem hz] at h
  exact Option.some.inj h

lemma index_adj (P : Block α R) {a : ℕ} (len : P.length = a+1) (b : Fin 2) (i : Fin a) :
    R (indexOf P len (b,i.castSucc)) (indexOf P len (b,i.succ)) := by
  have hi : i.val+1 < (P.path b).length := by rw [P.length_eq,len]; omega
  exact List.isChain_iff_getElem.mp (P.chained b) i.val hi

lemma numbered [Fintype α] (P : Block α R) {a : ℕ} (len : P.length = a+1)
    (count : Fintype.card α = 2*(a+1)) :
    ∃ f : Fin 2 × Fin (a+1) ≃ α,
      (∀ b, f (b,0) = P.entrance b ∧ f (b,Fin.last a) = P.exit (P.step b)) ∧
      ∀ b (i : Fin a), R (f (b,i.castSucc)) (f (b,i.succ)) := by
  classical
  have hb : Function.Bijective (indexOf P len) := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨index_inj P len, by simp [count]⟩
  exact ⟨Equiv.ofBijective _ hb,fun b => ⟨index_first P len b,index_last P len b⟩,index_adj P len⟩

end PEqualNP.Outside.L_lib_3080_aux.PathComposition.Block
namespace PEqualNP.Outside.L_lib_3080_aux.PathComposition

variable {n q : ℕ}

abbrev Pads (n q : ℕ) := (Fin 2 × Fin (q+1)) ↪ Fin n

def padPoint (left right : Pads n q) (b : Fin 2) (i : Fin (2*(q+1))) : Fin n ⊕ Fin n :=
  let j : Fin (q+1) := ⟨i.val / 2, by have h := i.isLt;omega⟩
  if i.val % 2 = 0 then Sum.inl (left (b,j)) else Sum.inr (right (b,j))

lemma padPoint_inj (left right : Pads n q) :
    Function.Injective (fun z : Fin 2 × Fin (2*(q+1)) => padPoint left right z.1 z.2) := by
  rintro ⟨b,i⟩ ⟨c,j⟩ equal
  dsimp only at equal
  have hi := i.isLt
  have hj := j.isLt
  by_cases ip : i.val % 2 = 0 <;> by_cases jp : j.val % 2 = 0
  · simp only [padPoint,ip,jp,ite_true,Sum.inl.injEq] at equal
    have h := left.injective equal
    exact Prod.ext (congrArg (fun v : Fin 2 × Fin (q+1) => v.1) h) (Fin.ext (by
      change i.val = j.val
      have ht := congrArg (fun v : Fin 2 × Fin (q+1) => v.2.val) h
      change i.val/2 = j.val/2 at ht
      omega))
  · simp [padPoint,ip,jp] at equal
  · simp [padPoint,ip,jp] at equal
  · simp only [padPoint,ip,jp,ite_false,Sum.inr.injEq] at equal
    have h := right.injective equal
    exact Prod.ext (congrArg (fun v : Fin 2 × Fin (q+1) => v.1) h) (Fin.ext (by
      change i.val = j.val
      have ht := congrArg (fun v : Fin 2 × Fin (q+1) => v.2.val) h
      change i.val/2 = j.val/2 at ht
      omega))

lemma pad_adj {R : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → Prop} (left right : Pads n q)
    (along : ∀ (b : Fin 2) (j : Fin (q+1)), R (Sum.inl (left (b,j))) (Sum.inr (right (b,j))))
    (across : ∀ (b : Fin 2) (j : Fin q), R (Sum.inr (right (b,j.castSucc))) (Sum.inl (left (b,j.succ))))
    (b : Fin 2) (i : ℕ) (hi : i+1 < 2*(q+1)) :
    R (padPoint left right b ⟨i,by omega⟩) (padPoint left right b ⟨i+1,hi⟩) := by
  by_cases even : i % 2 = 0
  · have odd : (i+1) % 2 ≠ 0 := by omega
    have half : (i+1)/2 = i/2 := by omega
    have eqIdx : (⟨(i+1)/2,by omega⟩ : Fin (q+1)) = ⟨i/2,by omega⟩ := Fin.ext half
    simp only [padPoint,even,odd,ite_true,ite_false,eqIdx]
    exact along b ⟨i/2,by omega⟩
  · have en : (i+1) % 2 = 0 := by omega
    have rj : i/2 < q := by omega
    let j : Fin q := ⟨i/2,rj⟩
    have eqI : (⟨i/2,by omega⟩ : Fin (q+1)) = j.castSucc := rfl
    have eqJ : (⟨(i+1)/2,by omega⟩ : Fin (q+1)) = j.succ := Fin.ext (by dsimp [j]; omega)
    simp only [padPoint,even,en,ite_true,ite_false,eqI,eqJ]
    exact across b j

def padBlock {R : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → Prop} (left right : Pads n q)
    (along : ∀ (b : Fin 2) (j : Fin (q+1)), R (Sum.inl (left (b,j))) (Sum.inr (right (b,j))))
    (across : ∀ (b : Fin 2) (j : Fin q), R (Sum.inr (right (b,j.castSucc))) (Sum.inl (left (b,j.succ)))) :
    Block (Fin n ⊕ Fin n) R where
  length := 2*(q+1)
  path b := List.ofFn (padPoint left right b)
  length_eq _ := List.length_ofFn
  together := by
    apply List.Nodup.append
    · apply List.nodup_ofFn_ofInjective
      intro i j eq
      exact congrArg Prod.snd (padPoint_inj left right (a₁ := ((0 : Fin 2),i)) (a₂ := (0,j)) eq)
    · apply List.nodup_ofFn_ofInjective
      intro i j eq
      exact congrArg Prod.snd (padPoint_inj left right (a₁ := ((1 : Fin 2),i)) (a₂ := (1,j)) eq)
    · intro x x₀ x₁
      obtain ⟨i,hi⟩ := (List.mem_ofFn' _ _).mp x₀
      obtain ⟨j,hj⟩ := (List.mem_ofFn' _ _).mp x₁
      exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.fst
        (padPoint_inj left right (a₁ := ((0 : Fin 2),i)) (a₂ := (1,j)) (hi.trans hj.symm)))
  chained b := by
    rw [List.isChain_iff_getElem]
    intro i h
    simp only [List.length_ofFn] at h
    simp only [List.getElem_ofFn]
    exact pad_adj left right along across b i h
  entrance b := Sum.inl (left (b,0))
  exit b := Sum.inr (right (b,Fin.last q))
  step := Equiv.refl _
  head_eq b := by
    have lt : 0 < (List.ofFn (padPoint left right b)).length := by simp
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem lt,List.getElem_ofFn]
    simp [padPoint]
  last_eq b := by
    rw [List.getLast?_eq_getElem?,List.length_ofFn]
    have lt : 2*(q+1)-1 < (List.ofFn (padPoint left right b)).length := by simp; omega
    rw [List.getElem?_eq_getElem lt,List.getElem_ofFn]
    have modEq : (2*(q+1)-1) % 2 ≠ 0 := by omega
    have idxEq : (⟨(2*(q+1)-1)/2,by omega⟩ : Fin (q+1)) = Fin.last q := Fin.ext (by dsimp;omega)
    simp [padPoint,modEq,idxEq]

end PEqualNP.Outside.L_lib_3080_aux.PathComposition
namespace PEqualNP.Outside.L_lib_3080_aux.PathFrame

abbrev Vm (m : ℕ) := Fin (2*m+2)
abbrev Em (m : ℕ) := Vm m × Vm m

def IsPathWitness {m : ℕ} (s l t r : Vm m) (D : Finset (Em m))
    (f : (Fin 2 × Fin (2 * m + 2)) ≃ (Vm m ⊕ Vm m)) : Prop :=
  f (0, 0) = Sum.inl s ∧ f (1, 0) = Sum.inl l ∧
  ((f (0, Fin.last (2 * m + 1)) = Sum.inr t ∧ f (1, Fin.last (2 * m + 1)) = Sum.inr r) ∨
   (f (0, Fin.last (2 * m + 1)) = Sum.inr r ∧ f (1, Fin.last (2 * m + 1)) = Sum.inr t)) ∧
  ∀ (j : Fin 2) (i : Fin (2 * m + 1)), ∃ e ∈ D,
    (f (j, i.castSucc) = Sum.inl e.1 ∧ f (j, i.succ) = Sum.inr e.2) ∨
    (f (j, i.castSucc) = Sum.inr e.2 ∧ f (j, i.succ) = Sum.inl e.1)

noncomputable def pathEdgeOf {m : ℕ} {s l t r : Vm m} {D : Finset (Em m)}
    {f : (Fin 2 × Fin (2 * m + 2)) ≃ (Vm m ⊕ Vm m)} (hf : IsPathWitness s l t r D f)
    (ji : Fin 2 × Fin (2 * m + 1)) : Em m :=
  Classical.choose (hf.2.2.2 ji.1 ji.2)

lemma pathEdgeOf_spec {m : ℕ} {s l t r : Vm m} {D : Finset (Em m)}
    {f : (Fin 2 × Fin (2 * m + 2)) ≃ (Vm m ⊕ Vm m)} (hf : IsPathWitness s l t r D f)
    (ji : Fin 2 × Fin (2 * m + 1)) :
    pathEdgeOf hf ji ∈ D ∧
    ((f (ji.1, ji.2.castSucc) = Sum.inl (pathEdgeOf hf ji).1 ∧
      f (ji.1, ji.2.succ) = Sum.inr (pathEdgeOf hf ji).2) ∨
     (f (ji.1, ji.2.castSucc) = Sum.inr (pathEdgeOf hf ji).2 ∧
      f (ji.1, ji.2.succ) = Sum.inl (pathEdgeOf hf ji).1)) :=
  Classical.choose_spec (hf.2.2.2 ji.1 ji.2)

lemma pathEdgeOf_injective {m : ℕ} {s l t r : Vm m} {D : Finset (Em m)}
    {f : (Fin 2 × Fin (2 * m + 2)) ≃ (Vm m ⊕ Vm m)} (hf : IsPathWitness s l t r D f) :
    Function.Injective (pathEdgeOf hf) := by
  rintro ⟨j1, i1⟩ ⟨j2, i2⟩ heq
  have h1 := (pathEdgeOf_spec hf (j1, i1)).2
  have h2 := (pathEdgeOf_spec hf (j2, i2)).2
  rw [heq] at h1
  rcases h1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases h2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
  · have h := f.injective (a1.trans a2.symm)
    rcases Prod.mk.inj h with ⟨rfl, hi⟩
    exact Prod.ext rfl (Fin.ext (by simpa using congrArg Fin.val hi))
  · have ha := f.injective (a1.trans b2.symm)
    have hb := f.injective (b1.trans a2.symm)
    have h1v := congrArg (fun p => p.2.val) ha
    have h2v := congrArg (fun p => p.2.val) hb
    simp at h1v h2v; omega
  · have ha := f.injective (b1.trans a2.symm)
    have hb := f.injective (a1.trans b2.symm)
    have h1v := congrArg (fun p => p.2.val) ha
    have h2v := congrArg (fun p => p.2.val) hb
    simp at h1v h2v; omega
  · have h := f.injective (a1.trans a2.symm)
    rcases Prod.mk.inj h with ⟨rfl, hi⟩
    exact Prod.ext rfl (Fin.ext (by simpa using congrArg Fin.val hi))

lemma edges_eq_image_pathEdgeOf {m : ℕ} {s l t r : Vm m} {D : Finset (Em m)}
    (hcard : D.card = 2 * (2 * m + 1))
    {f : (Fin 2 × Fin (2 * m + 2)) ≃ (Vm m ⊕ Vm m)} (hf : IsPathWitness s l t r D f) :
    D = (Finset.univ : Finset (Fin 2 × Fin (2 * m + 1))).image (pathEdgeOf hf) := by
  have hsub : (Finset.univ : Finset (Fin 2 × Fin (2 * m + 1))).image (pathEdgeOf hf) ⊆ D := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨ji, _, rfl⟩
    exact (pathEdgeOf_spec hf ji).1
  have hcard_img : ((Finset.univ : Finset (Fin 2 × Fin (2 * m + 1))).image (pathEdgeOf hf)).card =
      2 * (2 * m + 1) := by
    rw [Finset.card_image_of_injective _ (pathEdgeOf_injective hf), Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hcard_img])).symm

def Good {m : ℕ} (s t : Vm m) (D : Finset (Em m)) : Prop :=
  ∃ (c p : Fin 3) (left right : Vm m → Fin 3), c ≠ p ∧ left s ≠ p ∧ right t ≠ p ∧
    (∀ i, left i ≠ c ∧ right i ≠ c) ∧ ∀ e ∈ D, left e.1 ≠ right e.2

lemma good_iff_crossed {m : ℕ} {s l t r : Vm m} (htr : t ≠ r) {D : Finset (Em m)}
    (hcard : D.card = 2 * (2 * m + 1))
    {f : (Fin 2 × Fin (2 * m + 2)) ≃ (Vm m ⊕ Vm m)} (hf : IsPathWitness s l t r D f) :
    Good s t D ↔ f (0, Fin.last (2 * m + 1)) = Sum.inr r := by
  constructor
  · rintro ⟨c, p, left, right, hcp, hls, hrt, hnc, hedge⟩
    let col : Vm m ⊕ Vm m → Fin 3 := Sum.elim left right
    have hcol_nc : ∀ x, col x ≠ c := by
      rintro (u | v)
      · exact (hnc u).1
      · exact (hnc v).2
    have hcol_adj : ∀ (i : Fin (2 * m + 1)), col (f (0, i.castSucc)) ≠ col (f (0, i.succ)) := by
      intro i
      rcases hf.2.2.2 0 i with ⟨e, heD, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · rw [h1, h2]; exact hedge e heD
      · rw [h1, h2]; exact (hedge e heD).symm
    have halt : ∀ (i : Fin (2 * m + 2)), col (f (0, i)) = p ↔ i.val % 2 = 1 := by
      intro i
      induction i using Fin.induction with
      | zero =>
        rw [hf.1]
        simpa [col] using hls
      | succ k ih =>
        have hneq := hcol_adj k
        have hnc1 := hcol_nc (f (0, k.castSucc))
        have hnc2 := hcol_nc (f (0, k.succ))
        have hflip : col (f (0, k.succ)) = p ↔ col (f (0, k.castSucc)) ≠ p := by
          generalize ha : col (f (0, k.castSucc)) = a
          generalize hb : col (f (0, k.succ)) = b
          fin_cases c <;> fin_cases p <;> fin_cases a <;> fin_cases b <;> simp_all
        rw [hflip]
        simp only [ne_eq, ih, Fin.val_castSucc, Fin.val_succ]
        omega
    have hlast : col (f (0, Fin.last (2 * m + 1))) = p := by
      rw [halt]
      simp
    rcases hf.2.2.1 with ⟨ht0, _⟩ | ⟨hr0, _⟩
    · rw [ht0] at hlast
      exact (hrt hlast).elim
    · exact hr0
  · intro hr0
    have ht1 : f (1, Fin.last (2 * m + 1)) = Sum.inr t := by
      rcases hf.2.2.1 with ⟨ht0, _⟩ | ⟨_, ht1⟩
      · rw [hr0] at ht0
        exact (htr (Sum.inr.inj ht0).symm).elim
      · exact ht1
    let col : Vm m ⊕ Vm m → Fin 3 := fun x =>
      let ji := f.symm x
      if (ji.1.val + ji.2.val) % 2 = 0 then 2 else 1
    refine ⟨0, 1, fun u => col (Sum.inl u), fun v => col (Sum.inr v),
      by decide, ?_, ?_, ?_, ?_⟩
    · have h0 : f.symm (Sum.inl s) = (0, 0) := by
        rw [← hf.1]; exact f.symm_apply_apply _
      simp [col, h0]
    · have h1 : f.symm (Sum.inr t) = (1, Fin.last (2 * m + 1)) := by
        rw [← ht1]; exact f.symm_apply_apply _
      have hev : (1 + (2 * m + 1)) % 2 = 0 := by omega
      simp [col, h1, hev]
    · intro i
      constructor <;> (dsimp only [col]; split_ifs <;> decide)
    · intro e heD
      rw [edges_eq_image_pathEdgeOf hcard hf] at heD
      rcases Finset.mem_image.mp heD with ⟨⟨j, i⟩, _, rfl⟩
      have hspec := (pathEdgeOf_spec hf (j, i)).2
      rcases hspec with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hs1 : f.symm (Sum.inl (pathEdgeOf hf (j, i)).1) = (j, i.castSucc) := by
          rw [← h1]; exact f.symm_apply_apply _
        have hs2 : f.symm (Sum.inr (pathEdgeOf hf (j, i)).2) = (j, i.succ) := by
          rw [← h2]; exact f.symm_apply_apply _
        simp only [col, hs1, hs2, Fin.val_castSucc, Fin.val_succ]
        split_ifs with ha hb
        · omega
        · decide
        · decide
        · omega
      · have hs1 : f.symm (Sum.inl (pathEdgeOf hf (j, i)).1) = (j, i.succ) := by
          rw [← h2]; exact f.symm_apply_apply _
        have hs2 : f.symm (Sum.inr (pathEdgeOf hf (j, i)).2) = (j, i.castSucc) := by
          rw [← h1]; exact f.symm_apply_apply _
        simp only [col, hs1, hs2, Fin.val_castSucc, Fin.val_succ]
        split_ifs with ha hb
        · omega
        · decide
        · decide
        · omega

open PathComposition

def edgeRelation {m : ℕ} (D : Finset (Em m)) (u v : Vm m ⊕ Vm m) : Prop :=
  ∃ e ∈ D, (u = Sum.inl e.1 ∧ v = Sum.inr e.2) ∨ (u = Sum.inr e.2 ∧ v = Sum.inl e.1)

lemma witnessLower {m : ℕ} {s l t r : Vm m} {D : Finset (Em m)}
    {f : (Fin 2 × Fin (2*m+2)) ≃ (Vm m ⊕ Vm m)} (fit : IsPathWitness s l t r D f) :
    2*(2*m+1) ≤ D.card := by
  classical
  have incl : (Finset.univ : Finset (Fin 2 × Fin (2*m+1))).image (pathEdgeOf fit) ⊆ D := by
    intro e he
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he
    exact (pathEdgeOf_spec fit j).1
  have h := Finset.card_le_card incl
  rw [Finset.card_image_of_injective _ (pathEdgeOf_injective fit),Finset.card_univ,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h
  exact h

lemma fromBlock {m : ℕ} {s l t r : Vm m} (ht : t ≠ r) {D : Finset (Em m)}
    (P : Block (Vm m ⊕ Vm m) (edgeRelation D)) (len : P.length = 2*m+2)
    (ent₀ : P.entrance 0 = Sum.inl s) (ent₁ : P.entrance 1 = Sum.inl l)
    (ex₀ : P.exit 0 = Sum.inr t) (ex₁ : P.exit 1 = Sum.inr r)
    (b : Bool) (act : P.step = switch b) (upper : D.card ≤ 2*(2*m+1)) :
    D.card = 2*(2*m+1) ∧ (∃ f, IsPathWitness s l t r D f) ∧ (Good s t D ↔ b = true) := by
  have length' : P.length = (2*m+1)+1 := by omega
  have card : Fintype.card (Vm m ⊕ Vm m) = 2*((2*m+1)+1) := by
    simp [Vm,Fintype.card_sum]
    omega
  obtain ⟨f,ends,walk⟩ := Block.numbered P length' card
  have f₀ : f (0,0) = Sum.inl s := (ends 0).1.trans ent₀
  have f₁ : f (1,0) = Sum.inl l := (ends 1).1.trans ent₁
  have end₀ : f (0,Fin.last (2*m+1)) = if b then Sum.inr r else Sum.inr t := by
    rw [(ends 0).2,act]
    cases b <;> simp [switch,ex₀,ex₁]
  have end₁ : f (1,Fin.last (2*m+1)) = if b then Sum.inr t else Sum.inr r := by
    rw [(ends 1).2,act]
    cases b <;> simp [switch,ex₀,ex₁]
  have fit : IsPathWitness s l t r D f := by
    refine ⟨f₀,f₁,?_,walk⟩
    cases b
    · exact Or.inl ⟨end₀,end₁⟩
    · exact Or.inr ⟨end₀,end₁⟩
  have dcard := Nat.le_antisymm upper (witnessLower fit)
  refine ⟨dcard,⟨f,fit⟩,?_⟩
  rw [good_iff_crossed ht dcard fit,end₀]
  cases b <;> simp [ht]

end PEqualNP.Outside.L_lib_3080_aux.PathFrame

namespace PEqualNP.Outside.L_lib_3080_aux.Protocol

open Finset Equiv

def bitSign (b : Bool) : ℝ := if b then -1 else 1

lemma bitSign_square (b : Bool) : bitSign b ^ 2 = 1 := by
  cases b <;> norm_num [bitSign]

lemma bitSign_abs (b : Bool) : |bitSign b| = 1 := by
  cases b <;> norm_num [bitSign]

def querySign {K : Type} [Fintype K] (p : Perm K) (x y : K → Bool) : ℝ :=
  ∏ i, bitSign (x i && y (p i))

lemma bitSign_false : bitSign false = 1 := by norm_num [bitSign]
lemma bitSign_true : bitSign true = -1 := by norm_num [bitSign]

lemma sign_xor (u v : Bool) : bitSign (u ^^ v) = bitSign u * bitSign v := by
  cases u <;> cases v <;> norm_num [bitSign]

lemma bitSign_inj : Function.Injective bitSign := by
  intro a b h
  cases a <;> cases b <;> norm_num [bitSign] at h <;> rfl

lemma signProd {I : Type} (s : Finset I) (a : I → Bool) :
    ∃ b, ∏ i ∈ s, bitSign (a i) = bitSign b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨false,by simp [bitSign]⟩
  | insert i s h ih =>
    obtain ⟨b,hb⟩ := ih
    exact ⟨a i ^^ b,by rw [prod_insert h,hb,sign_xor]⟩

lemma signOfAbs (v : ℝ) (h : |v|=1) : ∃ b, bitSign b=v := by
  rcases abs_eq (by norm_num : (0:ℝ)≤1) |>.mp h with h|h
  · exact ⟨false,bitSign_false.trans h.symm⟩
  · exact ⟨true,bitSign_true.trans h.symm⟩

noncomputable def signBit (v : ℝ) : Bool := decide (v = -1)

lemma signBit_right (b : Bool) : signBit (bitSign b) = b := by
  cases b <;> norm_num [signBit,bitSign]

lemma signBit_left (v : ℝ) (h : |v|=1) : bitSign (signBit v)=v := by
  obtain ⟨b,rfl⟩ := signOfAbs v h
  rw [signBit_right]

variable {g k q : ℕ}
abbrev Inputs (P : Fin g → Finset (Perm (Fin k))) :=
  (∀ i, ↥(P i)) × (Fin g → PairQuery (Fin k))

def perm {P : Fin g → Finset (Perm (Fin k))} (a : Inputs P) (i : Fin g) :
    Perm (Fin k) := a.1 i

def blockScore {P : Fin g → Finset (Perm (Fin k))} (a : Inputs P) (i : Fin g) : ℝ :=
  querySign (perm a i) (a.2 i).1 (a.2 i).2

noncomputable def score {P : Fin g → Finset (Perm (Fin k))} (a : Inputs P) : ℝ :=
  ∏ i, blockScore a i

end PEqualNP.Outside.L_lib_3080_aux.Protocol

namespace PEqualNP.Outside.L_lib_3080_aux.Placement

open Finset Equiv
open PEqualNP.Outside.L_lib_3080_aux.PathComposition

variable {n q g k pad : ℕ}
variable {bank : Fin n × Fin n → Fin q} {src dst : Fin g → Fin q}
variable {pinL pinR : Fin 2 ↪ Fin n} {keyL keyR : Fin 2 ↪ Fin pad}

def cfgEdges (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (extra : Edges n) (p : Fin g → Perm (Fin k))
    (xy : Fin g → PairQuery (Fin k)) : Edges n :=
  extra ∪ univ.biUnion (fun i : Fin g => staticBlock L i ∪ sendBlock L i (p i) ∪ receiveBlock L i (xy i))

def edgeRel (D : Edges n) (u v : Fin n ⊕ Fin n) : Prop :=
  ∃ e ∈ D, (u = Sum.inl e.1 ∧ v = Sum.inr e.2) ∨ (u = Sum.inr e.2 ∧ v = Sum.inl e.1)

lemma tileInjective (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (p : Fin g → Perm (Fin k)) (i : Fin g) (j : Fin k) :
    Function.Injective (physical L i (p i) j) := by
  intro u v eq
  exact congrArg (fun w : Fin g × Fin k × LocalVertex => w.2.2) (allPlaces_inj L p
    (a₁:=(i,j,u)) (a₂:=(i,j,v)) eq)

lemma traceChain (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (extra : Edges n) (p : Fin g → Perm (Fin k))
    (xy : Fin g → PairQuery (Fin k)) (i : Fin g) (j : Fin k) (b : Fin 2) :
    ((trace ((xy i).1 j) ((xy i).2 (p i j)) b).map (physical L i (p i) j)).IsChain
      (edgeRel (cfgEdges L extra p xy)) := by
  refine List.isChain_map_of_isChain (physical L i (p i) j) ?_ (localChain _ _ b)
  intro u v h
  obtain ⟨e,he,ord|ord⟩ := h
  all_goals
    refine ⟨physicalEdge L i (p i) j e, ?_, ?_⟩
    · exact mem_union_right _ (mem_biUnion.mpr
          ⟨i,mem_univ _,recipe_mem L i (p i) j (xy i) e he⟩)
  · exact Or.inl ⟨by rw [ord.1];rfl, by rw [ord.2];rfl⟩
  · exact Or.inr ⟨by rw [ord.1];rfl, by rw [ord.2];rfl⟩

lemma terminalMap (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (i : Fin g) (p : Perm (Fin k)) (j : Fin k) (b : Fin 2) :
    physical L i p j (localEntry b) = physical L i 1 j (localEntry b) ∧
    physical L i p j (localExit b) = physical L i 1 j (localExit b) := by
  fin_cases b <;> exact ⟨rfl,rfl⟩

lemma localStep_eq (x y : Bool) (b : Fin 2) : exitIndex x y b = switch (x && y) b := by
  cases x <;> cases y <;> fin_cases b <;> decide +kernel

def tile (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (extra : Edges n) (p : Fin g → Perm (Fin k))
    (xy : Fin g → PairQuery (Fin k)) (i : Fin g) (j : Fin k) :
    Block (Fin n ⊕ Fin n) (edgeRel (cfgEdges L extra p xy)) where
  length := 36
  path b := (trace ((xy i).1 j) ((xy i).2 (p i j)) b).map (physical L i (p i) j)
  length_eq b := by rw [List.length_map]; exact ((localRoutes _ _).2.2 b).1
  together := by
    rw [←List.map_append]
    exact ((localRoutes _ _).1.1).map (tileInjective L p i j)
  chained b := traceChain L extra p xy i j b
  entrance b := physical L i 1 j (localEntry b)
  exit b := physical L i 1 j (localExit b)
  step := switch ((xy i).1 j && (xy i).2 (p i j))
  head_eq b := by
    rw [List.head?_map,((localRoutes _ _).2.2 b).2.2.1,Option.map_some,(terminalMap L i (p i) j b).1]
  last_eq b := by
    rw [List.getLast?_map,((localRoutes _ _).2.2 b).2.2.2,Option.map_some,localStep_eq,
      (terminalMap L i (p i) j _).2]

lemma tileSupport (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (extra : Edges n) (p : Fin g → Perm (Fin k))
    (xy : Fin g → PairQuery (Fin k)) (i : Fin g) (j : Fin k) (v : Fin n ⊕ Fin n)
    (h : v ∈ (tile L extra p xy i j).support) :
    ∃ a : LocalVertex, physical L i (p i) j a=v := by
  obtain ⟨b,hb⟩ := (Block.mem_support _ _).mp h
  obtain ⟨w,_,eq⟩ := List.mem_map.mp hb
  exact ⟨w,eq⟩

lemma tilesDisjoint (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (extra : Edges n) (p : Fin g → Perm (Fin k))
    (xy : Fin g → PairQuery (Fin k)) (ij uv : Fin g × Fin k) (h : ij ≠ uv) :
    Disjoint (tile L extra p xy ij.1 ij.2).support (tile L extra p xy uv.1 uv.2).support := by
  apply disjoint_left.mpr
  intro v h₁ h₂
  obtain ⟨a,ha⟩ := tileSupport L extra p xy _ _ v h₁
  obtain ⟨b,hb⟩ := tileSupport L extra p xy _ _ v h₂
  have eq := allPlaces_inj L p (a₁:=(ij.1,ij.2,a)) (a₂:=(uv.1,uv.2,b)) (ha.trans hb.symm)
  exact h (congrArg (fun w : Fin g × Fin k × LocalVertex => (w.1,w.2.1)) eq)

end PEqualNP.Outside.L_lib_3080_aux.Placement

namespace PEqualNP.Outside.L_lib_3080_aux.Placement

open Finset Equiv Protocol

variable {n q g k pad : ℕ}
variable {bank : Fin n × Fin n → Fin q} {src dst : Fin g → Fin q}
variable {pinL pinR : Fin 2 ↪ Fin n} {keyL keyR : Fin 2 ↪ Fin pad}

def payloadGraph (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (extra : Edges n) (a : Inputs L.perms) : Edges n :=
  cfgEdges L extra (perm a) a.2

lemma filter_view (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (extra : Edges n) (c : Fin q → Prop) [DecidablePred c]
    (a b : Inputs L.perms)
    (hs : ∀ i, c (src i) → a.1 i = b.1 i) (hr : ∀ i, c (dst i) → a.2 i = b.2 i) :
    (payloadGraph L extra a).filter (fun e => c (bank e)) =
      (payloadGraph L extra b).filter (fun e => c (bank e)) := by
  have incl (a b : Inputs L.perms) (hs : ∀ i, c (src i) → a.1 i = b.1 i)
      (hr : ∀ i, c (dst i) → a.2 i = b.2 i) :
      (payloadGraph L extra a).filter (fun e => c (bank e)) ⊆
        (payloadGraph L extra b).filter (fun e => c (bank e)) := by
    intro e h
    obtain ⟨mem,bc⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨?_,bc⟩
    rcases mem_union.mp mem with fix|var
    · exact mem_union_left _ fix
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp var
      refine mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ i,?_⟩)
      rcases mem_union.mp hi with save|rec
      · rcases mem_union.mp save with static|s
        · exact mem_union_left _ (mem_union_left _ static)
        · have hc := hs i (send_bank L i (perm a i) (a.1 i).property s ▸ bc)
          exact mem_union_left _ (mem_union_right _ (show e ∈ sendBlock L i (perm b i) by simpa only [perm,hc] using s))
      · have hc := hr i (receive_bank L i _ rec ▸ bc)
        exact mem_union_right _ (hc ▸ rec)
  exact Subset.antisymm (incl a b hs hr) (incl b a (fun i h=> (hs i h).symm) (fun i h=> (hr i h).symm))

lemma sender_in_graph (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (extra : Edges n)
    (extraFree : ∀ i j h a b, mark L i j h a b ∉ extra)
    (a : Inputs L.perms) (i : Fin g) (j h : Fin k) :
    mark L i j h (.inl 0) (.inl 0) ∈ payloadGraph L extra a ↔ h=perm a i j := by
  constructor
  · intro e
    rcases mem_union.mp e with ext|e
    · exact (extraFree i j h _ _ ext).elim
    obtain ⟨u,_,hu⟩ := mem_biUnion.mp e
    rcases mem_union.mp hu with fixedOrSent|receive
    · rcases mem_union.mp fixedOrSent with fixed|send
      · exact (mark_not_static L i u j h _ _ (notFixedSender 0) fixed).elim
      · obtain ⟨rfl,h⟩ := (markerSender L i u _ j h).mp send
        exact h
    · obtain ⟨v,s,b,eq⟩ := termReceive L receive
      cases (slot_eq L eq).2.2.2.1
  · intro e
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,
      mem_union_left _ (mem_union_right _ ((markerSender L i i _ j h).mpr ⟨rfl,e⟩))⟩)

lemma receiver_in_graph (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (extra : Edges n)
    (extraFree : ∀ i j h a b, mark L i j h a b ∉ extra)
    (a : Inputs L.perms) (i : Fin g) (j : Fin k) (s : Fin 5) :
    mark L i j j (.inr (s,false)) (.inr (s,true)) ∈ payloadGraph L extra a ↔
      (if s=Fin.last 4 then (a.2 i).2 j else (a.2 i).1 j)=true := by
  constructor
  · intro e
    rcases mem_union.mp e with ext|e
    · exact (extraFree i j j _ _ ext).elim
    obtain ⟨u,_,hu⟩ := mem_biUnion.mp e
    rcases mem_union.mp hu with fixedOrSent|receive
    · rcases mem_union.mp fixedOrSent with fixed|send
      · exact (mark_not_static L i u j j _ _ (notFixedSwitch s false true) fixed).elim
      · obtain ⟨v,_,hv⟩ := mem_biUnion.mp send
        obtain ⟨e,he,eq⟩ := mem_image.mp hv
        obtain ⟨t,rfl⟩ := everySend e (List.mem_toFinset.mp he)
        rw [senderForm] at eq
        cases (slot_eq L eq).2.2.2.1
    · obtain ⟨rfl,h⟩ := (markerReceive L i u _ j s).mp receive
      exact h
  · intro e
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,
      mem_union_right _ ((markerReceive L i i _ j s).mpr ⟨rfl,e⟩)⟩)

lemma sender_decode (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (extra : Edges n)
    (extraFree : ∀ i j h a b, mark L i j h a b ∉ extra)
    (a b : Inputs L.perms) (i : Fin g)
    (same : (payloadGraph L extra a).filter (fun e => bank e = src i) =
      (payloadGraph L extra b).filter (fun e => bank e = src i)) : a.1 i = b.1 i := by
  apply Subtype.ext
  apply Equiv.ext
  intro j
  let e := mark L i j (perm a i j) (.inl 0) (.inl 0)
  have sm : e ∈ sendBlock L i (perm a i) := (markerSender L i i _ _ _).mpr ⟨rfl,rfl⟩
  have ec := send_bank L i (perm a i) (a.1 i).property sm
  have mem : e ∈ (payloadGraph L extra a).filter (fun e => bank e = src i) :=
    mem_filter.mpr ⟨(sender_in_graph L extra extraFree a i j _).mpr rfl,ec⟩
  rw [same] at mem
  exact (sender_in_graph L extra extraFree b i j _).mp ((mem_filter.mp mem).1)

lemma receiver_decode (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (extra : Edges n)
    (extraFree : ∀ i j h a b, mark L i j h a b ∉ extra)
    (a b : Inputs L.perms) (i : Fin g)
    (same : (payloadGraph L extra a).filter (fun e => bank e = dst i) =
      (payloadGraph L extra b).filter (fun e => bank e = dst i)) : a.2 i = b.2 i := by
  have entry (j : Fin k) (s : Fin 5) :
      (if s=Fin.last 4 then (a.2 i).2 j else (a.2 i).1 j) =
      (if s=Fin.last 4 then (b.2 i).2 j else (b.2 i).1 j) := by
    let e := mark L i j j (.inr (s,false)) (.inr (s,true))
    have es : bank e=dst i := L.rect i j s false true
    have common : e ∈ payloadGraph L extra a ↔ e ∈ payloadGraph L extra b := by
      have reform (x : Inputs L.perms) : e ∈ (payloadGraph L extra x).filter
          (fun e => bank e=dst i) ↔ e ∈ payloadGraph L extra x := by simp [es]
      rw [←reform a,←reform b,same]
    have hit := (receiver_in_graph L extra extraFree a i j s).symm.trans
      (common.trans (receiver_in_graph L extra extraFree b i j s))
    exact Bool.eq_iff_iff.mpr hit
  apply Prod.ext
  · funext j
    have h := entry j 0
    exact h
  · funext j
    have h := entry j (Fin.last 4)
    simpa only [ite_true] using h

lemma graph_inj (L : (Placed (k:=k) bank src dst pinL pinR keyL keyR)) (extra : Edges n)
    (extraFree : ∀ i j h a b, mark L i j h a b ∉ extra) :
    Function.Injective (payloadGraph L extra) := by
  intro a b h
  exact Prod.ext (funext fun i => sender_decode L extra extraFree a b i (by rw [h]))
    (funext fun i => receiver_decode L extra extraFree a b i (by rw [h]))

end PEqualNP.Outside.L_lib_3080_aux.Placement

namespace PEqualNP.Outside.L_lib_3080_aux.Placement

open Finset Equiv
open PEqualNP.Outside.L_lib_3080_aux.PathComposition

variable {n q g k a d : ℕ}
variable {bank : Fin n × Fin n → Fin q} {src dst : Fin g → Fin q}
variable {pinL pinR : Fin 2 ↪ Fin n}

def leadKey (a : ℕ) : (Fin 2 × Fin (a+1)) ↪ Fin (2*(a+2)) :=
  finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb (by omega))

def trailKey (a : ℕ) : Fin 2 ↪ Fin (2*(a+2)) :=
  ⟨fun b => ⟨2*(a+1)+b.val,by have := b.isLt; omega⟩,
    fun b c h => Fin.ext (by have z := congrArg Fin.val h; dsimp at z; omega)⟩

def firstPinKey (a : ℕ) : Fin 2 ↪ Fin (2*(a+2)) :=
  ⟨fun b => leadKey a (b,0),fun _ _ h => congrArg Prod.fst (Function.Embedding.injective _ h)⟩

lemma leadTrail (a : ℕ) (u : Fin 2 × Fin (a+1)) (b : Fin 2) :
    leadKey a u ≠ trailKey a b := by
  intro h
  have lt := (finProdFinEquiv u).isLt
  have he := congrArg Fin.val h
  change (finProdFinEquiv u).val = 2*(a+1)+b.val at he
  omega

def enterLeft (b : Fin 2) : LocalLeft := if b=0 then 1 else 0
def leaveRight (b : Fin 2) : LocalRight := if b=0 then 18 else 19

lemma localEnds (b : Fin 2) :
    localEntry b = .inl (enterLeft b) ∧ localExit b = .inr (leaveRight b) := by
  fin_cases b <;> exact ⟨rfl,rfl⟩

lemma terminalNotSlot (b : Fin 2) (s : LocalSlot) :
    enterLeft b ≠ leftSlot s ∧ leaveRight b ≠ rightSlot s := by
  revert b s
  decide +kernel

def coordAt (width : g*k=d+1) : Fin (d+1) ≃ Fin g × Fin k :=
  (finCongr width.symm).trans finProdFinEquiv.symm

def entryAt (L : (Placed (k:=k) bank src dst pinL pinR (firstPinKey a) (trailKey a))) (width : g*k=d+1) (i : Fin (d+1)) (b : Fin 2) : Fin n :=
  leftAt L (coordAt width i).1 (coordAt width i).2 (enterLeft b)

def exitAt (L : (Placed (k:=k) bank src dst pinL pinR (firstPinKey a) (trailKey a))) (width : g*k=d+1) (i : Fin (d+1)) (b : Fin 2) : Fin n :=
  rightAt L (coordAt width i).1 (coordAt width i).2 (leaveRight b)

def leadPad (a : ℕ) (e : Key g k (2*(a+2)) ≃ Fin n) : Pads n a :=
  (leadKey a).trans (Function.Embedding.inr.trans e.toEmbedding)

def trailPad (a : ℕ) (e : Key g k (2*(a+2)) ≃ Fin n) : Pads n 0 :=
  ⟨fun t => e (.inr (trailKey a t.1)),by
    intro t u h
    apply Prod.ext ((trailKey a).injective (Sum.inr.inj (e.injective h)))
    exact Fin.ext (by have := t.2.isLt; have := u.2.isLt; omega)⟩

def leadStraight (L : (Placed (k:=k) bank src dst pinL pinR (firstPinKey a) (trailKey a))) : Edges n :=
  univ.image (fun u : Fin 2 × Fin (a+1) => (leadPad a L.left u,leadPad a L.right u))

def leadCross (L : (Placed (k:=k) bank src dst pinL pinR (firstPinKey a) (trailKey a))) : Edges n :=
  univ.image (fun u : Fin 2 × Fin a =>
    (leadPad a L.left (u.1,u.2.succ),leadPad a L.right (u.1,u.2.castSucc)))

def intoTiles (L : (Placed (k:=k) bank src dst pinL pinR (firstPinKey a) (trailKey a))) (width : g*k=d+1) : Edges n :=
  univ.image (fun b : Fin 2 => (entryAt L width 0 b,leadPad a L.right (b,Fin.last a)))

def betweenTiles (L : (Placed (k:=k) bank src dst pinL pinR (firstPinKey a) (trailKey a))) (width : g*k=d+1) : Edges n :=
  univ.image (fun u : Fin 2 × Fin d =>
    (entryAt L width u.2.succ u.1,exitAt L width u.2.castSucc u.1))

def outOfTiles (L : (Placed (k:=k) bank src dst pinL pinR (firstPinKey a) (trailKey a))) (width : g*k=d+1) : Edges n :=
  univ.image (fun b : Fin 2 => (trailPad a L.left (b,0),exitAt L width (Fin.last d) b))

def trailStraight (L : (Placed (k:=k) bank src dst pinL pinR (firstPinKey a) (trailKey a))) : Edges n :=
  univ.image (fun b : Fin 2 => (trailPad a L.left (b,0),trailPad a L.right (b,0)))

def extras (L : (Placed (k:=k) bank src dst pinL pinR (firstPinKey a) (trailKey a))) (width : g*k=d+1) : Edges n :=
  leadStraight L ∪ (leadCross L ∪ (intoTiles L width ∪
    (betweenTiles L width ∪ (outOfTiles L width ∪ trailStraight L))))

lemma markedOutside (L : (Placed (k:=k) bank src dst pinL pinR (firstPinKey a) (trailKey a))) (width : g*k=d+1)
    (i : Fin g) (j h : Fin k) (u v : LocalSlot) : mark L i j h u v ∉ extras L width := by
  intro H
  rcases mem_union.mp H with H|H
  · obtain ⟨b,_,e⟩ := mem_image.mp H
    cases L.left.injective (congrArg Prod.fst e)
  rcases mem_union.mp H with H|H
  · obtain ⟨b,_,e⟩ := mem_image.mp H
    cases L.left.injective (congrArg Prod.fst e)
  rcases mem_union.mp H with H|H
  · obtain ⟨b,_,e⟩ := mem_image.mp H
    cases L.right.injective (congrArg Prod.snd e)
  rcases mem_union.mp H with H|H
  · obtain ⟨⟨b,z⟩,_,e⟩ := mem_image.mp H
    exact (terminalNotSlot b u).1 (leftKey_eq L (congrArg Prod.fst e)).2.2
  rcases mem_union.mp H with H|H
  · obtain ⟨b,_,e⟩ := mem_image.mp H
    cases L.left.injective (congrArg Prod.fst e)
  · obtain ⟨b,_,e⟩ := mem_image.mp H
    cases L.left.injective (congrArg Prod.fst e)

end PEqualNP.Outside.L_lib_3080_aux.Placement

namespace PEqualNP.Outside.L_lib_3080_aux.Placement

open Finset Equiv Protocol
open PEqualNP.Outside.L_lib_3080_aux.PathComposition

variable {n q g k a d : ℕ}
variable {bank : Fin n × Fin n → Fin q} {src dst : Fin g → Fin q}
variable {pinL pinR : Fin 2 ↪ Fin n}

lemma forwardEdge {D : Edges n} {e : Fin n × Fin n} (h : e ∈ D) :
    edgeRel D (Sum.inl e.1) (Sum.inr e.2) := ⟨e,h,Or.inl ⟨rfl,rfl⟩⟩

lemma backwardEdge {D : Edges n} {e : Fin n × Fin n} (h : e ∈ D) :
    edgeRel D (Sum.inr e.2) (Sum.inl e.1) := ⟨e,h,Or.inr ⟨rfl,rfl⟩⟩

abbrev BlockFor (L : (Placed (k:=k) bank src dst pinL pinR (firstPinKey a) (trailKey a))) (w : g*k=d+1) (p : Inputs L.perms) :=
  Block (Fin n ⊕ Fin n) (edgeRel (payloadGraph L (extras L w) p))

def graphLead (L : (Placed (k:=k) bank src dst pinL pinR (firstPinKey a) (trailKey a))) (w : g*k=d+1) (p : Inputs L.perms) : BlockFor L w p :=
  padBlock (leadPad a L.left) (leadPad a L.right)
    (fun b j => forwardEdge (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ (b,j))))))
    (fun b j => backwardEdge (mem_union_left _
      (mem_union_right _ (mem_union_left _ (mem_image_of_mem _ (mem_univ (b,j)))))))

def graphTrail (L : (Placed (k:=k) bank src dst pinL pinR (firstPinKey a) (trailKey a))) (w : g*k=d+1) (p : Inputs L.perms) : BlockFor L w p :=
  padBlock (trailPad a L.left) (trailPad a L.right)
    (fun b j => forwardEdge (mem_union_left _
      (mem_union_right _ (mem_union_right _ (mem_union_right _
        (mem_union_right _ (mem_union_right _ (mem_image_of_mem _ (mem_univ b)))))))))
    (fun _ j => j.elim0)

def graphTile (L : (Placed (k:=k) bank src dst pinL pinR (firstPinKey a) (trailKey a))) (w : g*k=d+1) (p : Inputs L.perms) (i : Fin (d+1)) :
    BlockFor L w p :=
  tile L (extras L w) (perm p) p.2 (coordAt w i).1 (coordAt w i).2

lemma tileEntrance (L : (Placed (k:=k) bank src dst pinL pinR (firstPinKey a) (trailKey a))) (w : g*k=d+1) (p : Inputs L.perms) (i : Fin (d+1)) (b : Fin 2) :
    (graphTile L w p i).entrance b = Sum.inl (entryAt L w i b) := by
  change physical L _ _ _ (localEntry b) = _
  rw [(localEnds b).1]
  fin_cases b <;> rfl

lemma tileExit (L : (Placed (k:=k) bank src dst pinL pinR (firstPinKey a) (trailKey a))) (w : g*k=d+1) (p : Inputs L.perms) (i : Fin (d+1)) (b : Fin 2) :
    (graphTile L w p i).exit b = Sum.inr (exitAt L w i b) := by
  change physical L _ _ _ (localExit b) = _
  rw [(localEnds b).2]
  fin_cases b <;> rfl

lemma enterTiles (L : (Placed (k:=k) bank src dst pinL pinR (firstPinKey a) (trailKey a))) (w : g*k=d+1) (p : Inputs L.perms) :
    Block.connected (graphLead L w p) (graphTile L w p 0) := by
  intro b
  rw [tileEntrance]
  exact backwardEdge (mem_union_left _
    (mem_union_right _ (mem_union_right _ (mem_union_left _ (mem_image_of_mem _ (mem_univ b))))))

lemma linkTiles (L : (Placed (k:=k) bank src dst pinL pinR (firstPinKey a) (trailKey a))) (w : g*k=d+1) (p : Inputs L.perms) (j : Fin d) :
    Block.connected (graphTile L w p j.castSucc) (graphTile L w p j.succ) := by
  intro b
  rw [tileExit,tileEntrance]
  exact backwardEdge (mem_union_left _
    (mem_union_right _ (mem_union_right _ (mem_union_right _
      (mem_union_left _ (mem_image_of_mem _ (mem_univ (b,j))))))))

lemma leaveTiles (L : (Placed (k:=k) bank src dst pinL pinR (firstPinKey a) (trailKey a))) (w : g*k=d+1) (p : Inputs L.perms) :
    Block.connected (graphTile L w p (Fin.last d)) (graphTrail L w p) := by
  intro b
  rw [tileExit]
  exact backwardEdge (mem_union_left _
    (mem_union_right _ (mem_union_right _ (mem_union_right _
      (mem_union_right _ (mem_union_left _ (mem_image_of_mem _ (mem_univ b))))))))

lemma byPadSupport {u : ℕ} {R : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → Prop}
    (left right : Pads n u) (along across) (x : Fin n ⊕ Fin n)
    (h : x ∈ (padBlock (R:=R) left right along across).support) :
    (∃ z, x = Sum.inl (left z)) ∨ (∃ z, x = Sum.inr (right z)) := by
  obtain ⟨b,hb⟩ := (Block.mem_support _ _).mp h
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp hb
  change padPoint left right b i = x at hi
  by_cases par : (i : ℕ)%2=0
  · exact Or.inl ⟨_,(by simpa only [padPoint,par,ite_true] using hi.symm)⟩
  · exact Or.inr ⟨_,(by simpa only [padPoint,par,ite_false] using hi.symm)⟩

lemma tileSeparateLead (L : (Placed (k:=k) bank src dst pinL pinR (firstPinKey a) (trailKey a))) (w : g*k=d+1) (p : Inputs L.perms) (i : Fin (d+1)) :
    Block.separate (graphTile L w p i) (graphLead L w p) := by
  apply disjoint_left.mpr
  intro v ht hl
  obtain ⟨u,hu⟩ := tileSupport L _ _ _ _ _ _ ht
  have hp := byPadSupport (leadPad a L.left) (leadPad a L.right) _ _ v hl
  cases u <;> rcases hp with ⟨z,rfl⟩|⟨z,rfl⟩
  · cases L.left.injective (Sum.inl.inj hu)
  · cases hu
  · cases hu
  · cases L.right.injective (Sum.inr.inj hu)

lemma tileSeparateTrail (L : (Placed (k:=k) bank src dst pinL pinR (firstPinKey a) (trailKey a))) (w : g*k=d+1) (p : Inputs L.perms) (i : Fin (d+1)) :
    Block.separate (graphTile L w p i) (graphTrail L w p) := by
  apply disjoint_left.mpr
  intro v ht hl
  obtain ⟨u,hu⟩ := tileSupport L _ _ _ _ _ _ ht
  have hp := byPadSupport (trailPad a L.left) (trailPad a L.right) _ _ v hl
  cases u <;> rcases hp with ⟨z,rfl⟩|⟨z,rfl⟩
  · cases L.left.injective (Sum.inl.inj hu)
  · cases hu
  · cases hu
  · cases L.right.injective (Sum.inr.inj hu)

lemma padSeparate (L : (Placed (k:=k) bank src dst pinL pinR (firstPinKey a) (trailKey a))) (w : g*k=d+1) (p : Inputs L.perms) :
    Block.separate (graphLead L w p) (graphTrail L w p) := by
  apply disjoint_left.mpr
  intro v ha hb
  have ha' := byPadSupport (leadPad a L.left) (leadPad a L.right) _ _ v ha
  have hb' := byPadSupport (trailPad a L.left) (trailPad a L.right) _ _ v hb
  rcases ha' with ⟨u,rfl⟩|⟨u,rfl⟩ <;> rcases hb' with ⟨z,h⟩|⟨z,h⟩
  · exact leadTrail a u z.1 (Sum.inr.inj (L.left.injective (Sum.inl.inj h)))
  · cases h
  · cases h
  · exact leadTrail a u z.1 (Sum.inr.inj (L.right.injective (Sum.inr.inj h)))

end PEqualNP.Outside.L_lib_3080_aux.Placement

namespace PEqualNP.Outside.L_lib_3080_aux.Placement

open Finset Equiv Protocol
open PEqualNP.Outside.L_lib_3080_aux.PathComposition

variable {n q g k a d : ℕ}
variable {bank : Fin n × Fin n → Fin q} {src dst : Fin g → Fin q}
variable {pinL pinR : Fin 2 ↪ Fin n}

lemma lastAdded {V : Type} {R : V → V → Prop} (A C : Block V R) (rest : List (Block V R)) :
    Block.lastBlock A (rest ++ [C])=C := by
  induction rest generalizing A with
  | nil => rfl
  | cons B rest ih => exact ih B

lemma effect_append {V : Type} {R : V → V → Prop} (x y : List (Block V R)) :
    Block.effect (x++y) = (Block.effect x).trans (Block.effect y) := by
  induction x with
  | nil => apply Equiv.ext; simp [Block.effect]
  | cons B x ih => simp [Block.effect,ih,Equiv.trans_assoc]

lemma ofFnEffect {V : Type} {R : V → V → Prop} {c : ℕ}
    (f : Fin c → Block V R) (b : Fin c → Bool) (hb : ∀ i, (f i).step=switch (b i)) :
    Block.effect (List.ofFn f) = switch (signBit (∏ i, bitSign (b i))) := by
  induction c with
  | zero => simp [List.ofFn_zero,Block.effect,←bitSign_false,signBit_right,switch]
  | succ c ih =>
    rw [List.ofFn_succ,Block.effect,hb,ih (fun i=>f i.succ) (fun i=>b i.succ) (fun i=>hb i.succ),
      switch_trans,Fin.prod_univ_succ]
    obtain ⟨v,hv⟩ := signProd (univ : Finset (Fin c)) (fun i=>b i.succ)
    rw [hv,signBit_right,←sign_xor,signBit_right]

lemma graph_effect (L : (Placed (k:=k) bank src dst pinL pinR (firstPinKey a) (trailKey a))) (w : g*k=d+1) (p : Inputs L.perms) :
    Block.effect (graphLead L w p :: (List.ofFn (graphTile L w p) ++ [graphTrail L w p])) =
      switch (signBit (score p)) := by
  rw [Block.effect,effect_append,Block.effect,Block.effect]
  change _ = _
  simp only [graphLead,graphTrail,padBlock,Equiv.refl_trans,Equiv.trans_refl]
  let b (i : Fin (d+1)) := (p.2 (coordAt w i).1).1 (coordAt w i).2 &&
    (p.2 (coordAt w i).1).2 (perm p (coordAt w i).1 (coordAt w i).2)
  rw [ofFnEffect _ b (fun _=>rfl)]
  have eq := Fintype.prod_equiv (coordAt w)
    (fun i=>bitSign (b i))
    (fun z : Fin g × Fin k=>bitSign ((p.2 z.1).1 z.2 && (p.2 z.1).2 (perm p z.1 z.2)))
    (fun _=>rfl)
  rw [eq,Fintype.prod_prod_type]
  rfl

theorem canSpan (L : (Placed (k:=k) bank src dst pinL pinR (firstPinKey a) (trailKey a))) (w : g*k=d+1) (p : Inputs L.perms) :
    ∃ B : BlockFor L w p, B.length=36*(d+1)+2*(a+2) ∧
      (∀ b, B.entrance b = Sum.inl (pinL b) ∧ B.exit b = Sum.inr (pinR b)) ∧
      B.step = switch (signBit (score p)) := by
  let tiles := List.ofFn (graphTile L w p)
  have len : tiles.length=d+1 := List.length_ofFn
  have hn : tiles ≠ [] := by intro h; rw [h] at len; simp at len
  have head : tiles.head? = some (graphTile L w p 0) := by
    rw [List.head?_eq_getElem?]
    simp [tiles,List.getElem?_ofFn]
  have last : tiles.getLast? = some (graphTile L w p (Fin.last d)) := by
    rw [List.getLast?_eq_getElem?,len]
    have z : d + 1 - 1 = d := by omega
    rw [z]
    change (List.ofFn (graphTile L w p))[d]? = _
    rw [List.getElem?_ofFn,dif_pos (Nat.lt_succ_self d)]
    rfl
  have tileChain : tiles.IsChain Block.connected :=
    List.isChain_ofFn.mpr (fun i hi => linkTiles L w p ⟨i,by omega⟩)
  have chain : (graphLead L w p :: (tiles ++ [graphTrail L w p])).IsChain Block.connected := by
    apply List.isChain_cons.mpr
    refine ⟨?_,tileChain.append (List.IsChain.singleton _) ?_⟩
    · intro B hB
      rw [List.head?_append_of_ne_nil _ hn,head] at hB
      obtain rfl := Option.mem_some_iff.mp hB
      exact enterTiles L w p
    · intro B hB C hC
      rw [last] at hB
      obtain rfl := Option.mem_some_iff.mp hB
      change C ∈ Option.some (graphTrail L w p) at hC
      obtain rfl := Option.mem_some_iff.mp hC
      exact leaveTiles L w p
  have separateTiles : tiles.Pairwise Block.separate := by
    apply List.pairwise_ofFn.mpr
    intro i j h
    exact tilesDisjoint L _ _ _ _ _ (fun e=>h.ne ((coordAt w).injective e))
  have sep : (graphLead L w p :: (tiles ++ [graphTrail L w p])).Pairwise Block.separate := by
    apply List.pairwise_cons.mpr
    refine ⟨?_,List.pairwise_append.mpr ⟨separateTiles,by simp,?_⟩⟩
    · intro B hB
      rcases List.mem_append.mp hB with ht|ht
      · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
        exact (tileSeparateLead L w p i).symm
      · obtain rfl := List.mem_singleton.mp ht
        exact padSeparate L w p
    · intro B hb C hc
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
      obtain rfl := List.mem_singleton.mp hc
      exact tileSeparateTrail L w p i
  obtain ⟨B,hB,enter,leave,step,_⟩ := Block.concatenate (graphLead L w p)
    (tiles ++ [graphTrail L w p]) chain sep
  have lengths : (tiles.map (·.length)).sum=36*(d+1) := by
    dsimp only [tiles]
    rw [List.map_ofFn]
    change (List.ofFn (fun _ : Fin (d+1)=>36)).sum=_
    simp [List.ofFn_const,Nat.mul_comm] <;> omega
  refine ⟨B,?_,?_,step.trans (graph_effect L w p)⟩
  · rw [hB,List.map_cons,List.sum_cons,List.map_append,List.sum_append,lengths]
    change 2*(a+1)+(36*(d+1)+(2+0))=_
    omega
  · intro b
    rw [enter,leave,lastAdded]
    exact ⟨congrArg Sum.inl (L.leftPin b),congrArg Sum.inr (L.rightPin b)⟩

end PEqualNP.Outside.L_lib_3080_aux.Placement

namespace PEqualNP.Outside.L_lib_3080_aux.Placement

open Finset Equiv Protocol
open PEqualNP.Outside.L_lib_3080_aux.PathFrame

variable {n q g k a d : ℕ}
variable {bank : Fin n × Fin n → Fin q} {src dst : Fin g → Fin q}
variable {pinL pinR : Fin 2 ↪ Fin n}

lemma imageCap {A X : Type} [Fintype A] [DecidableEq X] (f : A → X) :
    (univ.image f).card ≤ Fintype.card A :=
  card_image_le.trans_eq card_univ

lemma unionCap {A X : Type} [Fintype A] [DecidableEq X] (F : A → Finset X) (k : ℕ)
    (h : ∀ i, (F i).card≤k) : (univ.biUnion F).card ≤ Fintype.card A * k := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ i : A,k := sum_le_sum (fun i _=>h i)
    _ = _ := by simp

lemma extrasCap (L : (Placed (k:=k) bank src dst pinL pinR (firstPinKey a) (trailKey a))) (w : g*k=d+1) :
    (extras L w).card ≤ 4*(a+1)+2*d+4 := by
  have l₀ : (leadStraight L).card ≤ 2*(a+1) :=
    (imageCap _).trans_eq (by simp [Fintype.card_prod])
  have l₁ : (leadCross L).card ≤ 2*a :=
    (imageCap _).trans_eq (by simp [Fintype.card_prod])
  have in₀ : (intoTiles L w).card ≤ 2 := (imageCap _).trans_eq (by simp)
  have in₁ : (betweenTiles L w).card ≤ 2*d :=
    (imageCap _).trans_eq (by simp [Fintype.card_prod])
  have o₀ : (outOfTiles L w).card ≤ 2 := (imageCap _).trans_eq (by simp)
  have o₁ : (trailStraight L).card ≤ 2 := (imageCap _).trans_eq (by simp)
  have u := card_union_le (leadStraight L)
      (leadCross L ∪ (intoTiles L w ∪ (betweenTiles L w ∪ (outOfTiles L w ∪ trailStraight L))))
  have v := card_union_le (leadCross L)
      (intoTiles L w ∪ (betweenTiles L w ∪ (outOfTiles L w ∪ trailStraight L)))
  have w₀ := card_union_le (intoTiles L w) (betweenTiles L w ∪ (outOfTiles L w ∪ trailStraight L))
  have w₁ := card_union_le (betweenTiles L w) (outOfTiles L w ∪ trailStraight L)
  have z := card_union_le (outOfTiles L w) (trailStraight L)
  change (leadStraight L ∪ (leadCross L ∪ (intoTiles L w ∪
    (betweenTiles L w ∪ (outOfTiles L w ∪ trailStraight L))))).card ≤ _
  omega

lemma localEdgesCap (L : (Placed (k:=k) bank src dst pinL pinR (firstPinKey a) (trailKey a))) (p : Inputs L.perms) (i : Fin g) :
    (staticBlock L i ∪ sendBlock L i (perm p i) ∪ receiveBlock L i (p.2 i)).card ≤ 70*k := by
  have s₀ : (staticBlock L i).card ≤ k*52 := by
    apply (unionCap _ 52 ?_).trans_eq
    · simp
    · intro j
      exact card_image_le.trans ((List.toFinset_card_le (l:=staticLocalEdges)).trans (by decide))
  have s₁ : (sendBlock L i (perm p i)).card ≤ k*8 := by
    apply (unionCap _ 8 ?_).trans_eq
    · simp
    · intro j
      exact card_image_le.trans ((List.toFinset_card_le (l:=senderLocalEdges)).trans (by decide))
  have r₀ : (rowBlock L i (p.2 i).1).card ≤ k*8 :=
    (imageCap _).trans_eq (by simp [Fintype.card_prod,Fintype.card_bool])
  have r₁ : (colBlock L i (p.2 i).2).card ≤ k*2 :=
    (imageCap _).trans_eq (by simp [Fintype.card_prod,Fintype.card_bool])
  have h₀ := card_union_le (staticBlock L i) (sendBlock L i (perm p i))
  have h₁ := card_union_le (rowBlock L i (p.2 i).1) (colBlock L i (p.2 i).2)
  have h₂ := card_union_le (staticBlock L i ∪ sendBlock L i (perm p i)) (receiveBlock L i (p.2 i))
  unfold receiveBlock at h₂ ⊢ ⊢
  omega

lemma graphCap (L : (Placed (k:=k) bank src dst pinL pinR (firstPinKey a) (trailKey a))) (w : g*k=d+1) (p : Inputs L.perms) :
    (payloadGraph L (extras L w) p).card ≤ 2*(36*(d+1)+2*(a+2))-2 := by
  have h := card_union_le (extras L w)
    (univ.biUnion (fun i : Fin g=>staticBlock L i ∪ sendBlock L i (perm p i) ∪ receiveBlock L i (p.2 i)))
  have c := unionCap _ (70*k) (localEdgesCap L p)
  have e := extrasCap L w
  simp only [Fintype.card_fin] at c
  have eq : g*(70*k)=70*(d+1) := by rw [←w]; ring
  rw [eq] at c
  unfold payloadGraph cfgEdges
  omega

end PEqualNP.Outside.L_lib_3080_aux.Placement
namespace PEqualNP.Outside.L_lib_3080_aux

open Finset Equiv
open Placement Protocol

abbrev Query (k : ℕ) := Finset (Fin k) × Finset (Fin k)

def pinPair {n : ℕ} (s l : Fin n) (h : s ≠ l) : Fin 2 ↪ Fin n :=
  ⟨fun b => if b = 0 then s else l,by
    intro a b eq
    fin_cases a <;> fin_cases b <;> simp_all⟩

def queryBits {k : ℕ} (u : Query k) : PairQuery (Fin k) :=
  (Algebra.bits k u.1, Algebra.bits k u.2)

lemma queryBits_injective {k : ℕ} : Function.Injective (queryBits (k:=k)) :=
  ((Algebra.bits k).prodCongr (Algebra.bits k)).injective

def hits {k : ℕ} (p : Equiv.Perm (Fin k)) (q : Query k) : Prop :=
  (q.1.image p ∩ q.2).card % 2 = 1

noncomputable def postedHits {k : ℕ} (p : Equiv.Perm (Fin k)) (q : Query k) : Prop :=
  letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
  (q.1.image p ∩ q.2).card % 2 = 1

lemma postedHits_eq {k : ℕ} (p : Equiv.Perm (Fin k)) (q : Query k) : postedHits p q = hits p q := by
  unfold postedHits hits
  congr 3 <;> ext i <;> simp

def oneInput {k : ℕ} {P : Fin 1 → Finset (Equiv.Perm (Fin k))}
    (π : ↥(P 0)) (u : Query k) : Inputs P :=
  ((fun i => Subsingleton.elim 0 i ▸ π),fun _ => queryBits u)

lemma oneInput_perm {k : ℕ} {P : Fin 1 → Finset (Equiv.Perm (Fin k))}
    (π : ↥(P 0)) (u : Query k) (i : Fin 1) : perm (oneInput π u) i = π.val := by
  have e : i=0 := Subsingleton.elim _ _
  subst i
  rfl

lemma oneInput_score {k : ℕ} {P : Fin 1 → Finset (Equiv.Perm (Fin k))}
    (π : ↥(P 0)) (u : Query k) : score (oneInput π u) = bitSign (decide ((u.1.image π.val ∩ u.2).card % 2 = 1)) := by
  rw [score,Fin.prod_univ_one]
  simp only [blockScore,querySign,oneInput_perm]
  have lift (b : Bool) : bitSign b = (-1 : ℝ)^b.toNat := by cases b <;> norm_num [bitSign]
  change (∏ j : Fin k, bitSign (Algebra.bits k u.1 j && Algebra.bits k u.2 (π.val j))) = _
  simp_rw [lift]
  rw [Finset.prod_pow_eq_pow_sum,Algebra.sum_support]
  rw [neg_one_pow_eq_ite]
  by_cases h : (u.1.image π.val ∩ u.2).card % 2 = 1 <;> simp_all [Nat.even_iff]

noncomputable def postedCompl {n} (A : Edges n) : Edges n :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Aᶜ

lemma postedCompl_eq {n} (A : Edges n) : postedCompl A=Aᶜ := by
  ext e
  simp [postedCompl]

noncomputable def postedUnion {n} (A B : Edges n) : Edges n :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  A ∪ B

lemma postedUnion_eq {n} (A B : Edges n) : postedUnion A B=A∪B := by
  ext e
  simp [postedUnion]

section Transport

variable {m k a d : ℕ}
variable {A : Edges (2*m+2)} {s l t r : Fin (2*m+2)}

abbrev SplitPlacement (A : Edges (2*m+2)) (k a : ℕ)
    (s l t r : Fin (2*m+2)) (hs : s≠l) (ht : t≠r) :=
  Placed (k:=k) (bipartition A) sBank rBank (pinPair s l hs) (pinPair t r ht)
    (firstPinKey a) (trailKey a)

variable {hs : s≠l} {ht : t≠r}

def inputGraph (L : SplitPlacement A k a s l t r hs ht) (w : 1*k=d+1)
    (π : ↥(L.perms 0)) (u : Query k) : Edges (2*m+2) :=
  payloadGraph L (extras L w) (oneInput π u)

lemma graph_witness (L : SplitPlacement A k a s l t r hs ht) (w : 1*k=d+1)
    (size : 36*(d+1)+2*(a+2)=2*m+2) (π : ↥(L.perms 0)) (u : Query k) :
    (inputGraph L w π u).card = 2*(2*m+1) ∧
      (∃ f, PathFrame.IsPathWitness s l t r (inputGraph L w π u) f) ∧
      (PathFrame.Good s t (inputGraph L w π u) ↔ (u.1.image π.val ∩ u.2).card % 2 = 1) := by
  obtain ⟨B,len,ends,act⟩ := canSpan L w (oneInput π u)
  have upper := graphCap L w (oneInput π u)
  rw [size] at upper
  have behavior : B.step = PathComposition.switch (decide ((u.1.image π.val ∩ u.2).card % 2 = 1)) := by
    rw [act,oneInput_score,signBit_right]
  have contract := PathFrame.fromBlock ht B (len.trans size)
    (ends 0).1 (ends 1).1 (ends 0).2 (ends 1).2 _ behavior (by omega)
  exact ⟨contract.1,contract.2.1,contract.2.2.trans (by simp only [decide_eq_true_eq])⟩

def onlyBank {n : ℕ} (A : Edges n) (b : Fin 2) (D : Edges n) : Edges n :=
  D.filter (fun e => bipartition A e=b)

lemma bank_parts {n : ℕ} (A D : Edges n) : onlyBank A 0 D ∪ onlyBank A 1 D = D := by
  ext e
  simp only [onlyBank,mem_union,mem_filter]
  constructor
  · rintro (h|h) <;> exact h.1
  · intro h
    by_cases eA : e∈A
    · exact Or.inl ⟨h,by simp [bipartition,eA]⟩
    · exact Or.inr ⟨h,by simp [bipartition,eA]⟩

lemma onlyBank_subset {n : ℕ} (A D : Edges n) (b : Fin 2) :
    onlyBank A b D ⊆ bankEdges (bipartition A) b :=
  fun _ h => (mem_bankEdges _).mpr (mem_filter.mp h).2

lemma onlyBank_sender (L : SplitPlacement A k a s l t r hs ht) (w : 1*k=d+1)
    (π : ↥(L.perms 0)) (u v : Query k) :
    onlyBank A 0 (inputGraph L w π u) = onlyBank A 0 (inputGraph L w π v) := by
  apply filter_view L (extras L w) (fun b : Fin 2 => b=0) (oneInput π u) (oneInput π v)
  · intros
    rfl
  · intro i h
    change (1 : Fin 2)=0 at h
    contradiction

lemma onlyBank_receiver (L : SplitPlacement A k a s l t r hs ht) (w : 1*k=d+1)
    (π σ : ↥(L.perms 0)) (u : Query k) :
    onlyBank A 1 (inputGraph L w π u) = onlyBank A 1 (inputGraph L w σ u) := by
  apply filter_view L (extras L w) (fun b : Fin 2 => b=1) (oneInput π u) (oneInput σ u)
  · intro i h
    change (0 : Fin 2)=1 at h
    contradiction
  · intros
    rfl

noncomputable def senderMap (L : SplitPlacement A k a s l t r hs ht) (w : 1*k=d+1)
    (u : Query k) (π : Equiv.Perm (Fin k)) : Edges (2*m+2) := by
  classical
  exact if h : π ∈ L.perms 0 then onlyBank A 0 (inputGraph L w ⟨π,h⟩ u) else ∅

def receiverMap (L : SplitPlacement A k a s l t r hs ht) (w : 1*k=d+1)
    (π : ↥(L.perms 0)) (u : Query k) : Edges (2*m+2) :=
  onlyBank A 1 (inputGraph L w π u)

lemma senderMap_apply (L : SplitPlacement A k a s l t r hs ht) (w : 1*k=d+1)
    (π : ↥(L.perms 0)) (u v : Query k) :
    senderMap L w u π.val = onlyBank A 0 (inputGraph L w π v) := by
  unfold senderMap
  rw [dif_pos π.property]
  exact onlyBank_sender L w π u v

lemma receiverMap_apply (L : SplitPlacement A k a s l t r hs ht) (w : 1*k=d+1)
    (π σ : ↥(L.perms 0)) (u : Query k) :
    receiverMap L w σ u = onlyBank A 1 (inputGraph L w π u) :=
  onlyBank_receiver L w σ π u

lemma senderMap_inj (L : SplitPlacement A k a s l t r hs ht) (w : 1*k=d+1) (u : Query k) :
    Set.InjOn (senderMap L w u) ↑(L.perms 0) := by
  intro π p σ q e
  have h := sender_decode L (extras L w) (markedOutside L w)
    (oneInput ⟨π,p⟩ u) (oneInput ⟨σ,q⟩ u) 0
    ((senderMap_apply L w ⟨π,p⟩ u u).symm.trans (e.trans (senderMap_apply L w ⟨σ,q⟩ u u)))
  exact congrArg Subtype.val h

lemma receiverMap_inj (L : SplitPlacement A k a s l t r hs ht) (w : 1*k=d+1)
    (π : ↥(L.perms 0)) : Function.Injective (receiverMap L w π) := by
  intro u v e
  apply queryBits_injective
  exact receiver_decode L (extras L w) (markedOutside L w) (oneInput π u) (oneInput π v) 0 e

lemma graph_parts (L : SplitPlacement A k a s l t r hs ht) (w : 1*k=d+1)
    (σ π : ↥(L.perms 0)) (u v : Query k) :
    senderMap L w v π.val ∪ receiverMap L w σ u = inputGraph L w π u := by
  rw [senderMap_apply L w π v u,receiverMap_apply L w π σ u,bank_parts]

end Transport

end PEqualNP.Outside.L_lib_3080_aux

open PEqualNP.Outside.L_lib_3080_aux PEqualNP.Outside.L_lib_3080_aux.Placement in
theorem PEqualNP.Outside.L_lib_3080 : (letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
∀ m : ℕ,
  let len := 2*m+1
  let n := len+1
  let V := Fin n
  let E := V × V
  ∀ s l t r : V, s ≠ l → t ≠ r →
  let F := Finset.univ.filter (fun D : Finset E =>
    D.card = 2*len ∧ ∃ f : (Fin 2 × Fin (len+1)) ≃ (V ⊕ V),
      f (0,0) = Sum.inl s ∧ f (1,0) = Sum.inl l ∧
      ((f (0,Fin.last len) = Sum.inr t ∧ f (1,Fin.last len) = Sum.inr r) ∨
       (f (0,Fin.last len) = Sum.inr r ∧ f (1,Fin.last len) = Sum.inr t)) ∧
      ∀ (j : Fin 2) (i : Fin len), ∃ e ∈ D,
        (f (j,i.castSucc) = Sum.inl e.1 ∧ f (j,i.succ) = Sum.inr e.2) ∨
        (f (j,i.castSucc) = Sum.inr e.2 ∧ f (j,i.succ) = Sum.inl e.1))
  let good := fun D : Finset E =>
    ∃ (c p : Fin 3) (left right : V → Fin 3), c ≠ p ∧ left s ≠ p ∧ right t ≠ p ∧
      (∀ i, left i ≠ c ∧ right i ≠ c) ∧ ∀ e ∈ D, left e.1 ≠ right e.2
  ∀ (k : ℕ) (A : Finset E), 0 < k → 1024*k ≤ n →
    n*n ≤ 3*A.card → n*n ≤ 3*Aᶜ.card →
    let I := Fin k
    let dist := fun (π σ : Equiv.Perm I) =>
      let τ := σ⁻¹ * π
      τ.support.card - τ.cycleType.card
    let Z := Finset I × Finset I
    ∃ (G : Finset (Equiv.Perm I)) (P : Equiv.Perm I → Finset E) (Q : Z → Finset E),
      k.factorial ≤ 4^(8*k)*G.card ∧ Set.InjOn P (↑G) ∧ Function.Injective Q ∧
      (∀ π ∈ G, P π ⊆ A) ∧ (∀ z, Q z ⊆ Aᶜ) ∧
      (∀ π ∈ G, ∀ z : Z, P π ∪ Q z ∈ F ∧
        (good (P π ∪ Q z) ↔ (z.1.image π ∩ z.2).card % 2 = 1)) ∧
      let sig := fun (π : Equiv.Perm I) (z : Z) => if good (P π ∪ Q z) then (-1 : ℤ) else 1
      (∀ π ∈ G, ∀ σ ∈ G, (2 : ℤ)^(dist π σ) * (∑ z : Z, sig π z * sig σ z) = (4 : ℤ)^k) ∧
      ∀ (π : Equiv.Perm I) (v : ℕ), (∑ σ : Equiv.Perm I, v^(dist π σ)) =
        ∏ j ∈ Finset.range k, (1+j*v)) := by
  intro m
  dsimp only
  intro s l t r hs ht k A kp room senderDense receiverDense
  classical
  let a := m-18*k-1
  let d := k-1
  have size : k*36+2*(a+2)=2*m+2 := by dsimp [a]; omega
  have width : 1*k=d+1 := by dsimp [d]; omega
  have size' : 36*(d+1)+2*(a+2)=2*m+2 := by omega
  have receiverDense' : (2*m+2)*(2*m+2) ≤ 3*Aᶜ.card := by
    change (2*m+2)*(2*m+2) ≤ 3*(postedCompl A).card at receiverDense
    simpa only [postedCompl_eq] using receiverDense
  obtain ⟨L⟩ := placeTwo A (pinPair s l hs) (pinPair t r ht) (firstPinKey a) (trailKey a)
    kp room size senderDense receiverDense'
  let U := L.perms 0
  have budget : k.factorial ≤ 4^(8*k)*U.card := L.budget 0
  have nonempty : U.Nonempty := by
    apply Finset.card_pos.mp
    by_contra! z
    have h := Nat.factorial_pos k
    rw [Nat.eq_zero_of_le_zero z,Nat.mul_zero] at budget
    omega
  let σ := nonempty.choose
  have hσ : σ ∈ U := nonempty.choose_spec
  let q₀ : Query k := (∅,∅)
  let P := senderMap L width q₀
  let Q := receiverMap L width ⟨σ,hσ⟩
  have pinj : Set.InjOn P ↑U := senderMap_inj L width q₀
  have qinj : Function.Injective Q := receiverMap_inj L width ⟨σ,hσ⟩
  have parts : ∀ π (hp : π∈U) q, P π ∪ Q q = inputGraph L width ⟨π,hp⟩ q := by
    intro π hp q
    exact graph_parts L width ⟨σ,hσ⟩ ⟨π,hp⟩ q q₀
  refine ⟨U,P,Q,budget,pinj,qinj,?_,?_,?_,?_,?_⟩
  · intro π hπ
    rw [show P π = onlyBank A 0 (inputGraph L width ⟨π,hπ⟩ q₀) from
      senderMap_apply L width ⟨π,hπ⟩ q₀ q₀]
    simpa only [bankZero] using onlyBank_subset A (inputGraph L width ⟨π,hπ⟩ q₀) 0
  · intro q
    change receiverMap L width ⟨σ,hσ⟩ q ⊆ postedCompl A
    rw [postedCompl_eq,←bankOne A]
    exact onlyBank_subset A _ 1
  · intro π hπ q
    change postedUnion (P π) (Q q) ∈ _ ∧
      (PathFrame.Good s t (postedUnion (P π) (Q q)) ↔ postedHits π q)
    rw [postedUnion_eq,parts π hπ q,postedHits_eq]
    obtain ⟨card,shape,lookup⟩ := graph_witness L width size' ⟨π,hπ⟩ q
    refine ⟨?_,lookup⟩
    exact (@Finset.mem_filter _ (fun D => D.card=2*(2*m+1) ∧ ∃ f, PathFrame.IsPathWitness s l t r D f)
      (fun Z => Classical.propDecidable _) _ _).mpr ⟨Finset.mem_univ _,card,shape⟩
  · intro π hπ ρ hρ
    have sign (p : Equiv.Perm (Fin k)) (h : p ∈ U) (q : Query k) :
        (if PathFrame.Good s t (postedUnion (P p) (Q q)) then (-1:ℤ) else 1) =
          Algebra.pairing p (Algebra.bits k q.1) (Algebra.bits k q.2) := by
      rw [postedUnion_eq,parts p h q,Algebra.sign_pair,(graph_witness L width size' ⟨p,h⟩ q).2.2]
      congr! 12
    let e := (Algebra.bits k).prodCongr (Algebra.bits k)
    have total := e.sum_comp (fun z => Algebra.pairing π z.1 z.2 * Algebra.pairing ρ z.1 z.2)
    have goal := Algebra.gram π ρ
    rw [←total] at goal
    simp only [e,Equiv.prodCongr_apply] at goal
    convert goal using 2
    · congr! 20
    apply Finset.sum_congr (by ext; simp)
    intro q _
    change (if PathFrame.Good s t (postedUnion (P π) (Q q)) then (-1:ℤ) else 1) *
      (if PathFrame.Good s t (postedUnion (P ρ) (Q q)) then (-1:ℤ) else 1) = _
    rw [sign π hπ,sign ρ hρ]
    cases q
    rfl
  · intro π v
    convert Algebra.shifted_sum π v using 1
    apply Finset.sum_congr (by ext; simp)
    intro ρ _
    unfold Algebra.cost
    congr! 20
