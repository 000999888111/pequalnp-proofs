import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2891

open Finset

abbrev Edge (n : ℕ) := {ij : Fin n × Fin n // ij.1 < ij.2}

abbrev Key (n : ℕ) := Fin n ⊕ Edge n

def first {n : ℕ} (e : Edge n) : Fin n := e.val.1

def second {n : ℕ} (e : Edge n) : Fin n := e.val.2

abbrev Ops (K : Type*) (N : ℕ) := Fin N → K ⊕ (Fin N × Fin N)

def IsChild {K : Type*} {N : ℕ} (op : Ops K N) (a p : Fin N) : Prop :=
  ∃ i j, op p = .inr (i,j) ∧ (a = i ∨ a = j)

def Good {n : ℕ} (bits : Key n → Bool) : Prop :=
  ∀ e : Edge n, bits (.inr e) = true → bits (.inl (first e)) = false ∧ bits (.inl (second e)) = false

def Law {K Z : Type*} {N : ℕ} (op : Ops K N) (rd : Fin N → Bool → Z) (mix : Fin N → Z → Z → Z)
    (bits : K → Bool) (val : Fin N → Z) : Prop :=
  ∀ j, val j = (op j).elim (fun z => rd j (bits z)) (fun p => mix j (val p.1) (val p.2))

lemma law_unique {K Z : Type*} {N : ℕ} {op : Ops K N} {rd : Fin N → Bool → Z}
    {mix : Fin N → Z → Z → Z} {bits : K → Bool} {v₁ v₂ : Fin N → Z}
    (lt : ∀ j a b, op j = Sum.inr (a,b) → a.val < j.val ∧ b.val < j.val ∧ a ≠ b)
    (h₁ : Law op rd mix bits v₁) (h₂ : Law op rd mix bits v₂) : v₁ = v₂ := by
  funext j
  induction j using WellFounded.induction ((measure Fin.val).wf) with
  | h j ih =>
    rw [h₁ j,h₂ j]
    cases h : op j with
    | inl z => rfl
    | inr p =>
      obtain ⟨a,b⟩ := p
      have hlt := lt j a b h
      change mix j (v₁ a) (v₁ b) = mix j (v₂ a) (v₂ b)
      rw [ih a hlt.1, ih b hlt.2.1]

noncomputable def boundary {K : Type*} {N : ℕ} (op : Ops K N) (r : Finset (Fin N)) : Finset (Fin N) := by
  classical
  exact univ.filter (fun i => ∃ j, IsChild op i j ∧ (i ∈ r ↔ j ∉ r))

lemma boundary_mem {K : Type*} {N : ℕ} {op : Ops K N} {r : Finset (Fin N)} {i : Fin N} :
    i ∈ boundary op r ↔ ∃ j, IsChild op i j ∧ (i ∈ r ↔ j ∉ r) := by
  classical
  unfold boundary
  rw [mem_filter]
  exact ⟨And.right,fun h => ⟨mem_univ _,h⟩⟩

lemma law_splice {K Z : Type*} {N : ℕ} {op : Ops K N} {rd : Fin N → Bool → Z}
    {mix : Fin N → Z → Z → Z} {r : Finset (Fin N)} {bits₁ bits₂ bits₃ : K → Bool}
    {v₁ v₂ : Fin N → Z} (h₁ : Law op rd mix bits₁ v₁) (h₂ : Law op rd mix bits₂ v₂)
    (heq : ∀ j ∈ boundary op r, v₁ j = v₂ j)
    (hbits : ∀ j z, op j = Sum.inl z → bits₃ z = if j ∈ r then bits₁ z else bits₂ z) :
    Law op rd mix bits₃ (fun j => if j ∈ r then v₁ j else v₂ j) := by
  intro j
  have use (i : Fin N) (hi : IsChild op i j) :
      (if i ∈ r then v₁ i else v₂ i) = if j ∈ r then v₁ i else v₂ i := by
    by_cases hj : j ∈ r <;> by_cases hi' : i ∈ r
    · simp [hj, hi']
    · have h := heq i (boundary_mem.mpr ⟨j,hi,by simp [hj,hi']⟩)
      simp [hj,hi',h]
    · have h := heq i (boundary_mem.mpr ⟨j,hi,by simp [hj,hi']⟩)
      simp [hj,hi',h]
    · simp [hj,hi']
  cases hh : op j with
  | inl z =>
    have e₁ := h₁ j
    have e₂ := h₂ j
    rw [hh] at e₁ e₂
    simp only [Sum.elim_inl] at e₁ e₂ ⊢
    rw [hbits j z hh, e₁, e₂]
    split <;> rfl
  | inr p =>
    rcases p with ⟨a,b⟩
    have e₁ := h₁ j
    have e₂ := h₂ j
    rw [hh] at e₁ e₂
    simp only [Sum.elim_inr] at e₁ e₂ ⊢
    rw [use a ⟨a,b,hh,Or.inl rfl⟩, use b ⟨a,b,hh,Or.inr rfl⟩, e₁, e₂]
    split <;> rfl

set_option maxHeartbeats 500000 in
lemma privateEdgeWidth {n N w : ℕ} {op : Ops (Key n) N} {rd : Fin N → Bool → Fin (2^w)}
    {mix : Fin N → Fin (2^w) → Fin (2^w) → Fin (2^w)} {out : Fin (2^w) → Bool}
    (root : Fin N) (r : Finset (Fin N)) (D : Finset (Edge n)) (pick : ↥D → Fin n)
    (lt : ∀ j a b, op j = Sum.inr (a,b) → a.val < j.val ∧ b.val < j.val ∧ a ≠ b)
    (haveval : ∀ b : Key n → Bool, ∃ val, Law op rd mix b val ∧ (out (val root) = true ↔ Good b))
    (edgelocal : ∀ e ∈ D, ∀ j, op j = Sum.inl (Sum.inr e) → j ∈ r)
    (vertexfar : ∀ (e : ↥D) j, op j = Sum.inl (Sum.inl (pick e)) → j ∉ r)
    (separate : ∀ (d e : ↥D), (pick d = first e.val ∨ pick d = second e.val) → d = e)
    (touch : ∀ (d : ↥D), pick d = first d.val ∨ pick d = second d.val) :
    D.card ≤ w*(boundary op r).card := by
  classical
  let bits (x y : ↥D → Bool) : Key n → Bool := Sum.elim
    (fun a => decide (∃ e : ↥D, pick e = a ∧ y e = false))
    (fun a => decide (∃ e : ↥D, e.val = a ∧ x e = true))
  let val (x : ↥D → Bool) := Classical.choose (haveval (bits x x))
  have law (x : ↥D → Bool) : Law op rd mix (bits x x) (val x) :=
    (Classical.choose_spec (haveval (bits x x))).1
  have correct (x : ↥D → Bool) : out (val x root) = true ↔ Good (bits x x) :=
    (Classical.choose_spec (haveval (bits x x))).2
  have good (x : ↥D → Bool) : Good (bits x x) := by
    intro e he
    have hh : ∃ d : ↥D, d.val = e ∧ x d = true := of_decide_eq_true he
    obtain ⟨d,rfl,hd⟩ := hh
    constructor <;> apply decide_eq_false <;> rintro ⟨a,ha,hfalse⟩
    · have eq := separate a d (Or.inl ha)
      subst a
      simp [hd] at hfalse
    · have eq := separate a d (Or.inr ha)
      subst a
      simp [hd] at hfalse
  have allcross (x y : ↥D → Bool) (hmsg : ∀ j ∈ boundary op r, val x j = val y j) :
      Good (bits x y) := by
    obtain ⟨v,hv,hcorrect⟩ := haveval (bits x y)
    have hb : ∀ j z, op j = Sum.inl z → bits x y z = if j ∈ r then bits x x z else bits y y z := by
      intro j z hz
      cases z with
      | inl a =>
        by_cases h : ∃ e : ↥D, pick e = a
        · obtain ⟨e,rfl⟩ := h
          have hs := vertexfar e j hz
          change bits y y (Sum.inl (pick e)) = _
          simp [hs]
        · have he : ∀ (p : ↥D → Bool), bits x p (Sum.inl a) = false := by
            intro p
            exact decide_eq_false (fun ⟨e,he,_⟩ => h ⟨e,he⟩)
          have hz' : bits y y (Sum.inl a) = false := by
            exact decide_eq_false (fun ⟨e,he,_⟩ => h ⟨e,he⟩)
          simp [he,hz']
      | inr a =>
        by_cases h : a ∈ D
        · have hs := edgelocal a h j hz
          change bits x x (Sum.inr a) = _
          simp [hs]
        · have hnone : ∀ (p : ↥D → Bool), ¬∃ e : ↥D, e.val = a ∧ p e = true := by
            intro p
            rintro ⟨e,rfl,_⟩
            exact h e.property
          have hz₁ : bits x y (.inr a) = false := decide_eq_false (hnone x)
          have hz₂ : bits x x (.inr a) = false := decide_eq_false (hnone x)
          have hz₃ : bits y y (.inr a) = false := decide_eq_false (hnone y)
          rw [hz₁,hz₂,hz₃,ite_self]
    have hsplice := law_splice (law x) (law y) hmsg hb
    have eq := law_unique lt hv hsplice
    apply hcorrect.mp
    rw [eq]
    by_cases h : root ∈ r
    · simp only [h,ite_true]
      exact (correct x).mpr (good x)
    · simp only [h,ite_false]
      exact (correct y).mpr (good y)
  let transcript (x : ↥D → Bool) : ↥(boundary op r) → Fin (2^w) := fun i => val x i
  have inj : Function.Injective transcript := by
    intro x y same
    have hmsg : ∀ j ∈ boundary op r, val x j = val y j := fun i hi => congrFun same ⟨i,hi⟩
    have noCross (x y : ↥D → Bool) (h : Good (bits x y)) (e : ↥D) : x e = true → y e = true := by
      intro hx
      by_contra hnot
      have hy : y e = false := Bool.eq_false_iff.mpr hnot
      have he : bits x y (Sum.inr e.val) = true := decide_eq_true ⟨e,rfl,hx⟩
      have hp : bits x y (Sum.inl (pick e)) = true := decide_eq_true ⟨e,rfl,hy⟩
      rcases touch e with hp' | hp' <;> rw [hp'] at hp
      · rw [(h _ he).1] at hp
        contradiction
      · rw [(h _ he).2] at hp
        contradiction
    funext e
    have h₁ := noCross x y (allcross x y hmsg) e
    have h₂ := noCross y x (allcross y x (fun j hj => (hmsg j hj).symm)) e
    cases hx : x e <;> cases hy : y e <;> simp only [hx,hy] at h₁ h₂ ⊢
    all_goals first | exact h₁ True.intro | exact h₂ True.intro | exact (h₁ True.intro).symm | exact (h₂ True.intro).symm
  have hc := Fintype.card_le_of_injective transcript inj
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    Fintype.card_coe,Fintype.card_coe,← pow_mul] at hc
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc

def endpoints {n : ℕ} (e : Edge n) : Finset (Fin n) := {first e, second e}

lemma endpoints_card {n : ℕ} (e : Edge n) : (endpoints e).card ≤ 2 := by
  exact Finset.card_insert_le .. |>.trans (by simp)

lemma privateEdges {n : ℕ} (F : Finset (Edge n)) (U : Finset (Fin n))
    (cover : U ⊆ F.biUnion endpoints) :
    ∃ (D : Finset (Edge n)), D ⊆ F ∧ U.card ≤ 2*D.card ∧
      ∃ pick : ↥D → Fin n, (∀ e, pick e ∈ U ∧ pick e ∈ endpoints e.val) ∧
        ∀ (d e : ↥D), pick d ∈ endpoints e.val → d = e := by
  classical
  let options := F.powerset.filter (fun D => U ⊆ D.biUnion endpoints)
  have nonempty : options.Nonempty := ⟨F,by simpa [options] using cover⟩
  obtain ⟨D,hD,hmin⟩ := options.exists_max_image (fun D => OrderDual.toDual D.card) nonempty
  have hDF : D ⊆ F := Finset.mem_powerset.mp (Finset.mem_filter.mp hD).1
  have hDU : U ⊆ D.biUnion endpoints := (Finset.mem_filter.mp hD).2
  have hcard : U.card ≤ 2*D.card := by
    apply (Finset.card_le_card hDU).trans
    calc
      (D.biUnion endpoints).card ≤ ∑ e ∈ D, (endpoints e).card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ D, (2 : ℕ) := Finset.sum_le_sum (fun e _ => endpoints_card e)
      _ = 2*D.card := by simp [Nat.mul_comm]
  have witness (d : ↥D) : ∃ x ∈ U, x ∈ endpoints d.val ∧ x ∉ (D.erase d.val).biUnion endpoints := by
    by_contra! h
    have hsub : U ⊆ (D.erase d.val).biUnion endpoints := by
      intro x hx
      obtain ⟨e,he,het⟩ := Finset.mem_biUnion.mp (hDU hx)
      by_cases eq : e = d.val
      · exact h x hx (eq ▸ het)
      · exact Finset.mem_biUnion.mpr ⟨e,Finset.mem_erase.mpr ⟨eq,he⟩,het⟩
    have he : D.erase d.val ∈ options := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hDF),hsub⟩
    have hle : D.card ≤ (D.erase d.val).card := hmin _ he
    have hcard' := Finset.card_erase_add_one d.property
    omega
  choose pick hpU hpE hpNot using witness
  refine ⟨D,hDF,hcard,pick,fun e => ⟨hpU e,hpE e⟩,?_⟩
  intro d e he
  by_contra h
  apply hpNot d
  exact Finset.mem_biUnion.mpr ⟨e.val,Finset.mem_erase.mpr ⟨fun he => h (Subtype.ext he.symm),e.property⟩,he⟩

lemma edge_set_bounded {n : ℕ} (D : Finset (Edge n)) (V : Finset (Fin n))
    (hV : D.biUnion endpoints ⊆ V) : D.card ≤ V.card * V.card := by
  classical
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun e => e.val) ?_ (fun _ _ _ _ h => Subtype.ext h)
  intro e he
  apply Finset.mem_product.mpr
  refine ⟨hV (Finset.mem_biUnion.mpr ⟨e,he,?_⟩),hV (Finset.mem_biUnion.mpr ⟨e,he,?_⟩)⟩ <;> simp [endpoints,first,second]

lemma region_bound {n N w : ℕ} {op : Ops (Key n) N} {rd : Fin N → Bool → Fin (2^w)}
    {mix : Fin N → Fin (2^w) → Fin (2^w) → Fin (2^w)} {out : Fin (2^w) → Bool}
    (root : Fin N) (r : Finset (Fin N)) (F : Finset (Edge n)) (L : Finset (Fin n))
    (lt : ∀ j a b, op j = Sum.inr (a,b) → a.val < j.val ∧ b.val < j.val ∧ a ≠ b)
    (haveval : ∀ b : Key n → Bool, ∃ val, Law op rd mix b val ∧ (out (val root) = true ↔ Good b))
    (edgelocal : ∀ e ∈ F, ∀ j, op j = Sum.inl (Sum.inr e) → j ∈ r)
    (vertexlocal : ∀ j ∈ r, ∀ x, op j = Sum.inl (Sum.inl x) → x ∈ L)
    (hL : L.card ≤ w+1) (hbd : (boundary op r).card ≤ 2) :
    F.card ≤ 25 * (w+1)^2 := by
  classical
  let U := (F.biUnion endpoints) \ L
  obtain ⟨D,hDF,cardU,pick,hpick,hsep⟩ := privateEdges F U (Finset.sdiff_subset)
  have localD (e : Edge n) (he : e ∈ D) := edgelocal e (hDF he)
  have far : ∀ (e : ↥D) j, op j = Sum.inl (Sum.inl (pick e)) → j ∉ r := by
    intro e j hj hjr
    exact (Finset.mem_sdiff.mp (hpick e).1).2 (vertexlocal j hjr (pick e) hj)
  have separate : ∀ (d e : ↥D), (pick d = first e.val ∨ pick d = second e.val) → d = e := by
    intro d e h
    apply hsep
    simpa [endpoints] using h
  have touch : ∀ (d : ↥D), pick d = first d.val ∨ pick d = second d.val :=
    fun d => by simpa [endpoints] using (hpick d).2
  have hw := privateEdgeWidth root r D pick lt haveval localD far separate touch
  have hu : U.card ≤ 4*w := by
    have := Nat.mul_le_mul_left w hbd
    rw [Nat.mul_comm w 2] at this
    omega
  let V := L ∪ U
  have vcover : F.biUnion endpoints ⊆ V := by
    intro x hx
    by_cases h : x ∈ L
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx,h⟩)
  have hv := Finset.card_union_le L U
  have hv' : V.card ≤ 5*(w+1) := by change V.card ≤ _ at hv; omega
  have mul := Nat.mul_le_mul hv' hv'
  have square : (5*(w+1))*(5*(w+1)) = 25*(w+1)^2 := by ring
  exact (edge_set_bounded F V vcover).trans (mul.trans_eq square)

abbrev Earlier {K : Type*} {N : ℕ} (op : Ops K N) : Prop :=
  ∀ j a b, op j = Sum.inr (a,b) → a.val < j.val ∧ b.val < j.val ∧ a ≠ b

noncomputable def parentSet {K : Type*} {N : ℕ} (op : Ops K N) (i : Fin N) : Finset (Fin N) := by
  classical
  exact univ.filter (IsChild op i)

lemma parent_mem {K : Type*} {N : ℕ} {op : Ops K N} {a p : Fin N} : p ∈ parentSet op a ↔ IsChild op a p := by
  classical
  simp [parentSet]

def ParentLaw {K : Type*} {N : ℕ} (op : Ops K N) (root : Fin N) : Prop :=
  ∀ i, (parentSet op i).card = if i = root then 0 else 1

lemma parent_unique {K : Type*} {N : ℕ} {op : Ops K N} {root : Fin N} (hp : ParentLaw op root)
    {a p q : Fin N} (h₁ : IsChild op a p) (h₂ : IsChild op a q) : p = q := by
  classical
  have hm₁ := parent_mem.mpr h₁
  have hm₂ := parent_mem.mpr h₂
  have h := hp a
  by_cases eq : a = root
  · rw [if_pos eq,card_eq_zero] at h
    rw [h] at hm₁
    exact (notMem_empty _ hm₁).elim
  · rw [if_neg eq,card_eq_one] at h
    obtain ⟨v,hv⟩ := h
    rw [hv,mem_singleton] at hm₁ hm₂
    exact hm₁.trans hm₂.symm

lemma parent_exists {K : Type*} {N : ℕ} {op : Ops K N} {root : Fin N} (hp : ParentLaw op root)
    {a : Fin N} (h : a ≠ root) : ∃ p, IsChild op a p := by
  have e := hp a
  rw [if_neg h] at e
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < (parentSet op a).card by omega)
  exact ⟨p,parent_mem.mp hp⟩

def children {K : Type*} {N : ℕ} (op : Ops K N) (j : Fin N) : Finset (Fin N) :=
  (op j).elim (fun _ => ∅) (fun ab => {ab.1,ab.2})

lemma child_mem {K : Type*} {N : ℕ} {op : Ops K N} {a p : Fin N} : a ∈ children op p ↔ IsChild op a p := by
  unfold children IsChild
  cases h : op p with
  | inl lab => simp
  | inr prod => rcases prod with ⟨i,j⟩; simp

lemma child_lt {K : Type*} {N : ℕ} {op : Ops K N} (h : Earlier op) {a p : Fin N} (hc : IsChild op a p) :
    a.val < p.val := by
  obtain ⟨i,j,hh,hi|hj⟩ := hc
  · exact hi ▸ (h p i j hh).1
  · exact hj ▸ (h p i j hh).2.1

lemma children_size {K : Type*} {N : ℕ} (op : Ops K N) (j : Fin N) : (children op j).card ≤ 2 := by
  unfold children
  cases h : op j with
  | inl _ => simp
  | inr prod =>
    rcases prod with ⟨i,j⟩
    exact Finset.card_insert_le .. |>.trans (by simp)

lemma child_sum {K : Type*} {N : ℕ} {op : Ops K N} {root : Fin N} (hp : ParentLaw op root)
    (f : Fin N → ℕ) : (∑ j, ∑ i ∈ children op j, f i) + f root = ∑ j, f j := by
  classical
  have hsum : (∑ j, ∑ i ∈ children op j, f i) = ∑ i, (parentSet op i).card * f i := by
    calc
      _ = ∑ j : Fin N, ∑ i : Fin N, if IsChild op i j then f i else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        have he : children op j = univ.filter (fun i => IsChild op i j) := by
          ext i
          simp [child_mem]
        rw [he,Finset.sum_filter]
      _ = ∑ i : Fin N, ∑ j : Fin N, if IsChild op i j then f i else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [parentSet, ← Finset.sum_filter]
        simp [Nat.mul_comm]
  rw [hsum]
  have hsum' : (∑ i, (parentSet op i).card * f i) = ∑ i ∈ univ.erase root, f i := by
    rw [show (univ.erase root : Finset (Fin N)) = univ.filter (fun i => i ≠ root) by ext i; simp,
      Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    rw [hp]
    by_cases he : i = root <;> simp [he]
  rw [hsum']
  exact Finset.sum_erase_add _ f (mem_univ _)

abbrev Box (N : ℕ) := Finset (Fin N) × Finset (Fin N)

def marks {N : ℕ} (marked : Fin N → Bool) (r : Finset (Fin N)) : ℕ := (r.filter (fun j => marked j = true)).card

def carryBox {N : ℕ} (j : Fin N) (x : Option (Box N)) : Box N := x.getD (∅,{j})

def mergeBox {N : ℕ} (j : Fin N) (x y : Box N) : Box N := (insert j (x.1 ∪ y.1),x.2 ∪ y.2)

noncomputable def piece {K : Type*} {N : ℕ} (op : Ops K N) (ht : Earlier op) (marked : Fin N → Bool) (b : ℕ)
    (j : Fin N) : Option (Box N) :=
  match hj : op j with
  | .inl _ => some ({j},∅)
  | .inr (a,c) =>
    let x := carryBox a (piece op ht marked b a)
    let y := carryBox c (piece op ht marked b c)
    let z := mergeBox j x y
    if b < marks marked z.1 ∨ 1 < z.2.card then none else some z
termination_by j.val
decreasing_by
  all_goals first | exact (ht _ _ _ hj).1 | exact (ht _ _ _ hj).2.1

noncomputable def candidate {K : Type*} {N : ℕ} (op : Ops K N) (ht : Earlier op) (marked : Fin N → Bool) (b : ℕ)
    (j : Fin N) : Box N :=
  (op j).elim (fun _ => ({j},∅)) (fun ac => mergeBox j
    (carryBox ac.1 (piece op ht marked b ac.1)) (carryBox ac.2 (piece op ht marked b ac.2)))

lemma piece_leaf {K : Type*} {N : ℕ} {op : Ops K N} {ht : Earlier op} {marked : Fin N → Bool}
    {b : ℕ} {j : Fin N} {lab : K} (h : op j = Sum.inl lab) :
    piece op ht marked b j = some ({j},∅) := by
  rw [piece]
  split
  · rfl
  · rename_i a c hab
    rw [h] at hab
    contradiction

lemma piece_node {K : Type*} {N : ℕ} {op : Ops K N} {ht : Earlier op} {marked : Fin N → Bool}
    {b : ℕ} {j a c : Fin N} (h : op j = Sum.inr (a,c)) :
    piece op ht marked b j = if b < marks marked (candidate op ht marked b j).1 ∨
      1 < (candidate op ht marked b j).2.card then none else some (candidate op ht marked b j) := by
  rw [piece]
  split
  · rename_i lab hl
    rw [h] at hl
    contradiction
  · rename_i a' c' hc
    have he := Prod.mk.inj (Sum.inr.inj (h.symm.trans hc))
    obtain ⟨rfl,rfl⟩ := he
    simp [candidate,h]

lemma piece_small {K : Type*} {N : ℕ} {op : Ops K N} {ht : Earlier op} {marked : Fin N → Bool}
    {b : ℕ} (hb : 1 ≤ b) {j : Fin N} {z : Box N} (h : piece op ht marked b j = some z) :
    marks marked z.1 ≤ b ∧ z.2.card ≤ 1 := by
  cases hop : op j with
  | inl lab =>
    rw [piece_leaf hop] at h
    have he := Option.some.inj h
    subst z
    exact ⟨(Finset.card_filter_le _ _).trans (by simpa using hb),by simp⟩
  | inr pair =>
    obtain ⟨a,c⟩ := pair
    rw [piece_node hop] at h
    split at h
    · contradiction
    · rename_i hbound
      have he := Option.some.inj h
      subst z
      omega

abbrev AreaGood {K : Type*} {N : ℕ} (op : Ops K N) (cut : Fin N → Prop) (j : Fin N) (z : Box N) : Prop :=
  (j ∈ z.1 ∨ j ∈ z.2) ∧ (∀ k ∈ z.1, ¬ cut k) ∧ (∀ k ∈ z.2, cut k) ∧
  (∀ a p, IsChild op a p → p ∈ z.1 → a ∈ z.1 ∨ a ∈ z.2) ∧
  (∀ a p, IsChild op a p → a ∈ z.1 → p ∈ z.1 ∨ a = j)

lemma good_empty {K : Type*} {N : ℕ} {op : Ops K N} {cut : Fin N → Prop} {j : Fin N} (h : cut j) :
    AreaGood op cut j (∅,{j}) := by simp [AreaGood,h]

lemma good_leaf {K : Type*} {N : ℕ} {op : Ops K N} {cut : Fin N → Prop} {j : Fin N} {lab : K}
    (hl : op j = Sum.inl lab) (h : ¬cut j) : AreaGood op cut j ({j},∅) := by
  refine ⟨Or.inl (by simp),?_,by simp,?_,?_⟩
  · simpa using h
  · intro a p hc hp
    have eq := mem_singleton.mp hp
    subst p
    obtain ⟨u,v,hv,_⟩ := hc
    rw [hl] at hv
    contradiction
  · intro a p _ ha
    exact Or.inr (mem_singleton.mp ha)

lemma good_merge {K : Type*} {N : ℕ} {op : Ops K N} {cut : Fin N → Prop} {j a c : Fin N} {root : Fin N}
    (parent : ParentLaw op root) {x y : Box N} (h₁ : AreaGood op cut a x) (h₂ : AreaGood op cut c y)
    (hn : ¬cut j) (hop : op j = Sum.inr (a,c)) : AreaGood op cut j (mergeBox j x y) := by
  refine ⟨Or.inl (by simp [mergeBox]),?_,?_,?_,?_⟩
  · intro k hk
    simp only [mergeBox,mem_insert,mem_union] at hk
    rcases hk with rfl|hk|hk
    · exact hn
    · exact h₁.2.1 _ hk
    · exact h₂.2.1 _ hk
  · intro k hk
    simp only [mergeBox,mem_union] at hk
    exact hk.elim (h₁.2.2.1 k) (h₂.2.2.1 k)
  · intro k p hl hp
    simp only [mergeBox,mem_insert,mem_union] at hp ⊢
    rcases hp with rfl|hx|hy
    · obtain ⟨u,v,hu,hk⟩ := hl
      rw [hop] at hu
      have he := Prod.mk.inj (Sum.inr.inj hu)
      rcases hk with eq|eq
      · have hk : k = a := eq.trans he.1.symm
        rw [hk]
        rcases h₁.1 with h|h
        · exact Or.inl (Or.inr (Or.inl h))
        · exact Or.inr (Or.inl h)
      · have hk : k = c := eq.trans he.2.symm
        rw [hk]
        rcases h₂.1 with h|h
        · exact Or.inl (Or.inr (Or.inr h))
        · exact Or.inr (Or.inr h)
    · rcases h₁.2.2.2.1 k p hl hx with h|h
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
    · rcases h₂.2.2.2.1 k p hl hy with h|h
      · exact Or.inl (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr h)
  · intro k p hl hk
    simp only [mergeBox,mem_insert,mem_union] at hk ⊢
    rcases hk with rfl|hx|hy
    · exact Or.inr rfl
    · rcases h₁.2.2.2.2 k p hl hx with h|he
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inl (Or.inl (parent_unique parent hl ⟨a,c,hop,Or.inl he⟩))
    · rcases h₂.2.2.2.2 k p hl hy with h|he
      · exact Or.inl (Or.inr (Or.inr h))
      · exact Or.inl (Or.inl (parent_unique parent hl ⟨a,c,hop,Or.inr he⟩))

lemma piece_good {K : Type*} {N : ℕ} {op : Ops K N} (ht : Earlier op) {root : Fin N}
    (hp : ParentLaw op root) (marked : Fin N → Bool) (b : ℕ) (j : Fin N) :
    let pc := piece op ht marked b
    AreaGood op (fun k => pc k = none) j (carryBox j (pc j)) := by
  dsimp only
  induction j using WellFounded.induction ((measure Fin.val).wf) with
  | h j ih =>
    cases hj : op j with
    | inl lab =>
      have hc := piece_leaf (ht:=ht) (marked:=marked) (b:=b) hj
      rw [hc]
      exact good_leaf hj (by simp [hc])
    | inr pair =>
      obtain ⟨a,c⟩ := pair
      cases hs : piece op ht marked b j with
      | none => exact good_empty hs
      | some z =>
        have e := hs
        rw [piece_node hj] at e
        split at e
        · contradiction
        · have he := Option.some.inj e
          subst z
          change AreaGood op _ j (candidate op ht marked b j)
          unfold candidate
          rw [hj]
          have hu := ht j a c hj
          exact good_merge hp (ih a hu.1) (ih c hu.2.1) (by simp [hs]) hj

noncomputable def cutSet {K : Type*} {N : ℕ} {op : Ops K N} (ht : Earlier op) (marked : Fin N → Bool) (b : ℕ) :
    Finset (Fin N) := by
  classical
  exact univ.filter (fun j => piece op ht marked b j = none)

lemma cut_mem {K : Type*} {N : ℕ} {op : Ops K N} {ht : Earlier op} {marked : Fin N → Bool} {b : ℕ} {j : Fin N} :
    j ∈ cutSet ht marked b ↔ piece op ht marked b j = none := by
  classical
  simp [cutSet]

noncomputable def massSet {K : Type*} {N : ℕ} {op : Ops K N} (ht : Earlier op) (marked : Fin N → Bool) (b : ℕ) :
    Finset (Fin N) := by
  classical
  exact univ.filter (fun j => b < marks marked (candidate op ht marked b j).1)

lemma mass_mem {K : Type*} {N : ℕ} {op : Ops K N} {ht : Earlier op} {marked : Fin N → Bool} {b : ℕ} {j : Fin N} :
    j ∈ massSet ht marked b ↔ b < marks marked (candidate op ht marked b j).1 := by
  classical
  simp [massSet]

lemma marks_le {N : ℕ} (marked : Fin N → Bool) (r : Finset (Fin N)) : marks marked r ≤ r.card :=
  Finset.card_filter_le _ _

lemma marks_insert_union {N : ℕ} (marked : Fin N → Bool) (j : Fin N) (x y : Finset (Fin N)) :
    marks marked (insert j (x ∪ y)) ≤ (if marked j then 1 else 0) + marks marked x + marks marked y := by
  unfold marks
  rw [Finset.filter_insert, Finset.filter_union]
  have h := Finset.card_union_le (x.filter (fun j => marked j = true)) (y.filter (fun j => marked j = true))
  split
  · have hi := Finset.card_insert_le j ((x.filter (fun j => marked j = true)) ∪ (y.filter (fun j => marked j = true)))
    omega
  · omega

lemma marks_singleton_formula {N : ℕ} (marked : Fin N → Bool) (j : Fin N) :
    marks marked {j} = if marked j then 1 else 0 := by
  cases h : marked j <;> simp [marks, Finset.filter_singleton, h]

lemma candidate_leaf {K : Type*} {N : ℕ} {op : Ops K N} {ht : Earlier op} {marked : Fin N → Bool}
    {b : ℕ} {j : Fin N} {lab : K} (h : op j = Sum.inl lab) :
    candidate op ht marked b j = ({j},∅) := by simp [candidate,h]

lemma candidate_node {K : Type*} {N : ℕ} {op : Ops K N} {ht : Earlier op} {marked : Fin N → Bool}
    {b : ℕ} {j a c : Fin N} (h : op j = Sum.inr (a,c)) :
    candidate op ht marked b j = mergeBox j (carryBox a (piece op ht marked b a)) (carryBox c (piece op ht marked b c)) := by
  simp [candidate,h]

lemma cutAccount {K : Type*} {N : ℕ} {op : Ops K N} (ht : Earlier op) {root : Fin N}
    (hp : ParentLaw op root) (marked : Fin N → Bool) (b : ℕ) (hb : 1 ≤ b) :
    (cutSet ht marked b).card * b ≤ 2 * marks marked univ := by
  classical
  let pc := piece op ht marked b
  let C := cutSet ht marked b
  let M := massSet ht marked b
  let w (j : Fin N) := marks marked (carryBox j (pc j)).1
  let h (j : Fin N) := (carryBox j (pc j)).2.card
  have leafNoMass {j : Fin N} {lab : K} (ho : op j = Sum.inl lab) : j ∉ M := by
    intro hj
    have hm := mass_mem.mp hj
    rw [candidate_leaf ho] at hm
    have hh := marks_le marked ({j} : Finset (Fin N))
    simp only [Finset.card_singleton] at hh
    exact not_lt_of_ge (hh.trans hb) hm
  have rs : M ⊆ C := by
    intro j hj
    have hm := mass_mem.mp hj
    cases ho : op j with
    | inl lab => exact (leafNoMass ho hj).elim
    | inr pp =>
      obtain ⟨a,c⟩ := pp
      apply cut_mem.mpr
      rw [piece_node ho, ite_eq_left (Or.inl hm)]
  have wit : ∀ j, w j + (if j ∈ M then b else 0) ≤
      (if marked j then 1 else 0) + ∑ i ∈ children op j, w i := by
    intro j
    cases ho : op j with
    | inl lab =>
      have he : pc j = some ({j},∅) := piece_leaf ho
      simp [w,he,carryBox,children,ho,leafNoMass ho,marks_singleton_formula]
    | inr pp =>
      obtain ⟨a,c⟩ := pp
      have ne := (ht j a c ho).2.2
      have raw : marks marked (candidate op ht marked b j).1 ≤
          (if marked j then 1 else 0) + w a + w c := by
        rw [candidate_node ho]
        exact marks_insert_union _ _ _ _
      have sum : (∑ i ∈ children op j, w i) = w a + w c := by
        rw [show children op j = {a,c} by simp [children,ho],Finset.sum_insert (by simpa using ne),Finset.sum_singleton]
      rw [sum]
      by_cases hm : j ∈ M
      · have hm' := mass_mem.mp hm
        have ht' : pc j = none := cut_mem.mp (rs hm)
        simp only [hm,ite_true,w,ht',carryBox,Option.getD_none,marks,Finset.filter_empty,Finset.card_empty,zero_add]
        change b ≤ (if marked j then 1 else 0) + (w a + w c)
        omega
      · cases hr : pc j with
        | none => simp [hm,w,hr,carryBox,marks]
        | some z =>
          have he : piece op ht marked b j = some z := hr
          rw [piece_node ho] at he
          split at he
          · contradiction
          · have hz := Option.some.inj he
            subst z
            simp only [hm,ite_false,w,hr,carryBox,Option.getD_some,add_zero]
            change marks marked (candidate op ht marked b j).1 ≤ (if marked j then 1 else 0) + (w a + w c)
            simpa only [Nat.add_assoc] using raw
  have hwt := Finset.sum_le_sum (s := (univ : Finset (Fin N))) (fun j _ => wit j)
  simp only [Finset.sum_add_distrib] at hwt
  have splitM : (∑ j : Fin N, if j ∈ M then b else 0) = M.card*b := by
    simp [← Finset.sum_filter]
  rw [splitM,← Finset.card_filter] at hwt
  change (∑ j, w j) + M.card*b ≤ marks marked univ + ∑ j, ∑ i ∈ children op j, w i at hwt
  have conserve := child_sum hp w
  have wM : M.card*b ≤ marks marked univ := by omega
  let D := C \ M
  have flow : ∀ j, h j + (if j ∈ D then 1 else 0) ≤
      (∑ i ∈ children op j, h i) + (if j ∈ M then 1 else 0) := by
    intro j
    cases ho : op j with
    | inl lab =>
      have he : pc j = some ({j},∅) := piece_leaf ho
      have hnc : j ∉ C := by
        intro hh
        have hc := cut_mem.mp hh
        change pc j = none at hc
        rw [he] at hc
        contradiction
      have hnD : j ∉ D := fun hD => hnc (Finset.mem_sdiff.mp hD).1
      simp [h,he,carryBox,children,ho,hnD]
    | inr pp =>
      obtain ⟨a,c⟩ := pp
      have ne := (ht j a c ho).2.2
      have raw : (candidate op ht marked b j).2.card ≤ h a + h c := by
        rw [candidate_node ho]
        exact Finset.card_union_le _ _
      have sum : (∑ i ∈ children op j, h i) = h a + h c := by
        rw [show children op j = {a,c} by simp [children,ho],Finset.sum_insert (by simpa using ne),Finset.sum_singleton]
      rw [sum]
      by_cases hm : j ∈ M
      · have he : pc j = none := cut_mem.mp (rs hm)
        have hnD : j ∉ D := fun hd => (Finset.mem_sdiff.mp hd).2 hm
        simp [h,he,carryBox,hm,hnD]
      · cases he : pc j with
        | none =>
          have hc : j ∈ C := cut_mem.mpr he
          have hd : j ∈ D := Finset.mem_sdiff.mpr ⟨hc,hm⟩
          have hbnd : 1 < (candidate op ht marked b j).2.card := by
            have eq : piece op ht marked b j = none := he
            have hnm := fun hbad => hm (mass_mem.mpr hbad)
            rw [piece_node ho] at eq
            split at eq
            · rename_i hh
              exact hh.resolve_left hnm
            · contradiction
          simp only [h,he,carryBox,Option.getD_none,Finset.card_singleton,hd,hm,ite_true,ite_false,add_zero]
          change 2 ≤ h a + h c
          omega
        | some z =>
          have hnc : j ∉ C := by
            intro hh
            have hc := cut_mem.mp hh
            change pc j = none at hc
            rw [he] at hc
            contradiction
          have hnD : j ∉ D := fun hh => hnc (Finset.mem_sdiff.mp hh).1
          have eq : piece op ht marked b j = some z := he
          rw [piece_node ho] at eq
          split at eq
          · contradiction
          · have hz := Option.some.inj eq
            subst z
            simp only [h,he,carryBox,Option.getD_some,hm,hnD,ite_false,add_zero]
            exact raw
  have hflow := Finset.sum_le_sum (s := (univ : Finset (Fin N))) (fun j _ => flow j)
  simp only [Finset.sum_add_distrib] at hflow
  have countD : (∑ j : Fin N, if j ∈ D then 1 else 0) = D.card := by simp [← Finset.sum_filter]
  have countM : (∑ j : Fin N, if j ∈ M then 1 else 0) = M.card := by simp [← Finset.sum_filter]
  rw [countD,countM] at hflow
  have hconserve := child_sum hp h
  have dBound : D.card ≤ M.card := by omega
  have eqC : D.card + M.card = C.card := Finset.card_sdiff_add_card_eq_card rs
  have hCM : C.card ≤ 2*M.card := by omega
  calc
    C.card*b ≤ (2*M.card)*b := Nat.mul_le_mul_right b hCM
    _ ≤ 2 * marks marked univ := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ wM

lemma regions {K : Type*} {N : ℕ} {op : Ops K N} (ht : Earlier op) {root : Fin N}
    (hp : ParentLaw op root) (marked : Fin N → Bool) (b : ℕ) (hb : 1 ≤ b) :
    ∃ (J : Finset (Fin N)) (R : Fin N → Finset (Fin N)),
      J.card*b ≤ 4*marks marked univ+b ∧
      (∀ j ∈ J, marks marked (R j) ≤ b ∧ (boundary op (R j)).card ≤ 2) ∧
      ∀ j z, op j = Sum.inl z → ∃ p ∈ J, j ∈ R p := by
  classical
  let pc := piece op ht marked b
  let C := cutSet ht marked b
  let J := insert root (C.biUnion (children op))
  let R (j : Fin N) := (carryBox j (pc j)).1
  let hole (j : Fin N) := (carryBox j (pc j)).2
  have track (j : Fin N) : AreaGood op (fun i => pc i = none) j (R j,hole j) :=
    piece_good ht hp marked b j
  have size : (C.biUnion (children op)).card ≤ 2*C.card := by
    calc
      _ ≤ ∑ j ∈ C, (children op j).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ C, (2 : ℕ) := Finset.sum_le_sum (fun j _ => children_size op j)
      _ = _ := by simp [Nat.mul_comm]
  have hJ : J.card ≤ 2*C.card+1 := (Finset.card_insert_le ..).trans (Nat.add_le_add_right size 1)
  refine ⟨J,R,?_,?_,?_⟩
  · have hC := cutAccount ht hp marked b hb
    change C.card*b ≤ 2*marks marked univ at hC
    calc
      J.card*b ≤ (2*C.card+1)*b := Nat.mul_le_mul_right _ hJ
      _ = 2*(C.card*b)+b := by ring
      _ ≤ 4*marks marked univ+b := by omega
  · intro j _
    cases he : pc j with
    | none =>
      have hR : R j = ∅ := by simp [R,he,carryBox]
      rw [hR]
      have hb0 : (boundary op (∅ : Finset (Fin N))) = ∅ := by
        ext y
        simp [boundary_mem]
      rw [hb0]
      simp [marks]
    | some p =>
      have hval := piece_small hb he
      have hR : R j = p.1 := by simp [R,he,carryBox]
      have hHole : hole j = p.2 := by simp [hole,he,carryBox]
      refine ⟨hR ▸ hval.1,?_⟩
      have included : boundary op (R j) ⊆ insert j (hole j) := by
        intro a ha
        obtain ⟨p,hchild,hbnd⟩ := boundary_mem.mp ha
        by_cases haR : a ∈ R j
        · have hpR : p ∉ R j := hbnd.mp haR
          have h₁ := (track j).2.2.2.2 a p hchild haR
          exact Finset.mem_insert.mpr (Or.inl (h₁.resolve_left hpR))
        · have hpR : p ∈ R j := by
            by_contra hn
            exact haR (hbnd.mpr hn)
          have h₁ := (track j).2.2.2.1 a p hchild hpR
          exact Finset.mem_insert.mpr (Or.inr (h₁.resolve_left haR))
      have hcount := (Finset.card_le_card included).trans (Finset.card_insert_le ..)
      rw [hHole] at hcount
      omega
  · have place : ∀ j, pc j ≠ none → ∃ p ∈ J, j ∈ R p := by
      intro j
      induction j using WellFounded.induction ((measure (fun j : Fin N => N - j.val)).wf) with
      | h j ih =>
        intro hpc
        have hjR : j ∈ R j := by
          have alt := (track j).1
          exact alt.resolve_right (fun hm => hpc ((track j).2.2.1 j hm))
        by_cases hr : j = root
        · subst j
          exact ⟨root,Finset.mem_insert_self _ _,hjR⟩
        · obtain ⟨p,hpar⟩ := parent_exists hp hr
          by_cases hc : pc p = none
          · have hjJ : j ∈ J := Finset.mem_insert.mpr (Or.inr
              (Finset.mem_biUnion.mpr ⟨p,cut_mem.mpr hc,child_mem.mpr hpar⟩))
            exact ⟨j,hjJ,hjR⟩
          · have hjp : j.val < p.val := child_lt ht hpar
            have hsub : N-p.val < N-j.val := by
              have hpN := p.isLt
              have hjN := j.isLt
              omega
            obtain ⟨a,ha,hpR⟩ := ih p hsub hc
            have alt := (track a).2.2.2.1 j p hpar hpR
            exact ⟨a,ha, alt.resolve_right (fun hm => hpc ((track a).2.2.1 j hm))⟩
    intro j z hz
    exact place j (by change piece op ht marked b j ≠ none; rw [piece_leaf hz]; simp)

noncomputable def positions {K : Type*} {N : ℕ} (op : Ops K N) (z : K) : Finset (Fin N) := by
  classical
  exact univ.filter (fun j => op j = .inl z)

lemma pos_mem {K : Type*} {N : ℕ} {op : Ops K N} {z : K} {j : Fin N} :
    j ∈ positions op z ↔ op j = .inl z := by
  classical
  simp [positions]

def vertexLabel {n N : ℕ} (op : Ops (Key n) N) (j : Fin N) : Option (Fin n) :=
  (op j).elim (Sum.elim some (fun _ => none)) (fun _ => none)

lemma label_iff {n N : ℕ} {op : Ops (Key n) N} {j : Fin N} {x : Fin n} :
    vertexLabel op j = some x ↔ op j = .inl (.inl x) := by
  unfold vertexLabel
  cases h : op j with
  | inl k => cases k <;> simp
  | inr ab => simp

lemma number_marks {n N : ℕ} (op : Ops (Key n) N) :
    marks (fun j => (vertexLabel op j).isSome) univ = ∑ x : Fin n, (positions op (Sum.inl x)).card := by
  classical
  let labels := (univ : Finset (Fin n)).image (Option.some : Fin n → Option (Fin n))
  have hlabels (o : Option (Fin n)) : o ∈ labels ↔ o.isSome = true := by
    cases o <;> simp [labels]
  have fromFiber := Finset.sum_card_fiberwise_eq_card_filter (univ : Finset (Fin N)) labels (vertexLabel op)
  simp only [labels, Finset.sum_image (fun x _ y _ h => Option.some.inj h)] at fromFiber
  have filterEq : ((univ : Finset (Fin N)).filter (fun j => vertexLabel op j ∈ labels)) =
      univ.filter (fun j => (vertexLabel op j).isSome = true) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,hlabels]
  rw [filterEq] at fromFiber
  rw [marks,← fromFiber]
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  ext j
  simp [pos_mem,label_iff]

lemma labels_bound {n N : ℕ} (hn : 0 < n) (op : Ops (Key n) N) (R : Finset (Fin N)) :
    ∃ L : Finset (Fin n), L.card ≤ marks (fun j => (vertexLabel op j).isSome) R ∧
      ∀ j ∈ R, ∀ x, op j = .inl (.inl x) → x ∈ L := by
  classical
  let J := R.filter (fun j => (vertexLabel op j).isSome = true)
  let L := J.image (fun j => (vertexLabel op j).getD ⟨0,hn⟩)
  refine ⟨L,Finset.card_image_le,?_⟩
  intro j hj x hx
  have he := label_iff.mpr hx
  exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨hj,by simp [he]⟩,by simp [he]⟩

lemma lowerMain {n N w T B : ℕ} {op : Ops (Key n) N} {rd : Fin N → Bool → Fin (2^w)}
    {mix : Fin N → Fin (2^w) → Fin (2^w) → Fin (2^w)} {out : Fin (2^w) → Bool}
    (hn : 0 < n) (hT : n ≤ T) (root : Fin N) (ht : Earlier op) (hp : ParentLaw op root)
    (haveval : ∀ b : Key n → Bool, ∃ val, Law op rd mix b val ∧ (out (val root) = true ↔ Good b))
    (had : ∀ e : Edge n, 1 ≤ (positions op (Sum.inr e)).card)
    (hTally : (∑ x : Fin n, (positions op (Sum.inl x)).card) ≤ T)
    (hRepeat : ((univ : Finset (Edge n)).filter (fun e => 1 < (positions op (Sum.inr e)).card)).card ≤ B) :
    Fintype.card (Edge n) ≤ B+512*(w+1)*T := by
  classical
  let b := w+1
  have lb : 1 ≤ b := by simp [b]
  by_cases small : T < b
  · have hc : Fintype.card (Edge n) ≤ n*n := by
      have h := Fintype.card_le_of_injective (Subtype.val : Edge n → Fin n × Fin n) Subtype.val_injective
      simpa using h
    have hbound : n*n ≤ b*T := Nat.mul_le_mul (hT.trans small.le) hT
    have hp' : b*T ≤ 512 * (b*T) := by omega
    have he : 512 * (b*T) = 512*(w+1)*T := by dsimp [b]; ring
    omega
  let marked (j : Fin N) := (vertexLabel op j).isSome
  have hmark : marks marked univ ≤ T := (number_marks op).trans_le hTally
  obtain ⟨J,R,hCount,hBounds,hCover⟩ := regions ht hp marked b lb
  have hJ : J.card*b ≤ 5*T := by omega
  let Once := (univ : Finset (Edge n)).filter (fun e => (positions op (Sum.inr e)).card = 1)
  let Rept := (univ : Finset (Edge n)).filter (fun e => 1 < (positions op (Sum.inr e)).card)
  have total : Fintype.card (Edge n) ≤ Once.card+Rept.card := by
    have e : Once ∪ Rept = Finset.univ := by
      ext x
      simp only [Once,Rept,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
      have := had x
      omega
    rw [← Finset.card_univ,← e]
    exact Finset.card_union_le Once Rept
  let parts (j : Fin N) := Once.filter (fun e => ∀ i, op i = .inl (.inr e) → i ∈ R j)
  have cover : Once ⊆ J.biUnion parts := by
    intro e he
    have hu := (Finset.mem_filter.mp he).2
    obtain ⟨i,his⟩ := Finset.card_eq_one.mp hu
    have hi : op i = .inl (.inr e) := pos_mem.mp (show i ∈ positions op (.inr e) by rw [his]; simp)
    obtain ⟨j,hj,hij⟩ := hCover i _ hi
    refine Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_filter.mpr ⟨he,?_⟩⟩
    intro k hk
    have hmem := pos_mem.mpr hk
    rw [his,Finset.mem_singleton] at hmem
    exact hmem ▸ hij
  have smallPart (j : Fin N) (hj : j ∈ J) : (parts j).card ≤ 25*b^2 := by
    obtain ⟨L,hLc,hL⟩ := labels_bound hn op (R j)
    exact region_bound root (R j) (parts j) L ht haveval
      (fun e he => (Finset.mem_filter.mp he).2) hL (hLc.trans (hBounds j hj).1) (hBounds j hj).2
  have hOnce : Once.card ≤ 125*(b*T) := by
    calc
      _ ≤ (J.biUnion parts).card := Finset.card_le_card cover
      _ ≤ ∑ j ∈ J, (parts j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ J, (25*b^2) := Finset.sum_le_sum smallPart
      _ = 25*b*(J.card*b) := by simp; ring
      _ ≤ 25*b*(5*T) := Nat.mul_le_mul_left _ hJ
      _ = _ := by ring
  change Rept.card ≤ B at hRepeat
  have he : 512*(w+1)*T = 512*(b*T) := by dsimp [b]; ring
  omega

lemma edgeCard {n : ℕ} (hn : 2 ≤ n) : n*n ≤ 4*Fintype.card (Edge n) := by
  classical
  let f : Edge n × Bool → Fin n × Fin n := fun (e,b) => if b then (first e, second e) else (second e, first e)
  have himage : ∀ x y : Fin n, x ≠ y → ∃ a, f a = (x,y) := by
    intro x y h
    rcases lt_or_gt_of_ne h with hx | hy
    · exact ⟨(⟨(x,y),hx⟩,true),rfl⟩
    · exact ⟨(⟨(y,x),hy⟩,false),rfl⟩
  let F : (Edge n × Bool) ⊕ Fin n → Fin n × Fin n := Sum.elim f (fun i => (i,i))
  have surj : Function.Surjective F := by
    rintro ⟨x,y⟩
    by_cases h : x=y
    · subst y
      exact ⟨.inr x,rfl⟩
    · obtain ⟨a,ha⟩ := himage x y h
      exact ⟨.inl a,ha⟩
  have hc := Fintype.card_le_of_surjective _ surj
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hc
  have hnn : 2*n ≤ n*n := Nat.mul_le_mul_right n hn
  omega

lemma chooseLargest {R : Type*} [Fintype R] [DecidableEq R] (a : R → ℕ) (p : ℕ) :
    ∃ S : Finset R, S.card = min p (Fintype.card R) ∧
      (∑ r, a r) * S.card ≤ (∑ r ∈ S, a r) * Fintype.card R := by
  classical
  let q := min p (Fintype.card R)
  let candidates : Finset (Finset R) := univ.filter (fun s => s.card = q)
  have hne : candidates.Nonempty := by
    obtain ⟨S,_,hS⟩ := Finset.exists_subset_card_eq (n := q) (s := (univ : Finset R)) (by simp [q])
    exact ⟨S,by simpa [candidates] using hS⟩
  obtain ⟨S,hS,hMax⟩ := candidates.exists_max_image (fun s => s.sum a) hne
  have hcard : S.card = q := by simpa [candidates] using hS
  refine ⟨S,hcard,?_⟩
  have hpoint (i : R) (hi : i ∈ S) (j : R) (hj : j ∈ Sᶜ) : a j ≤ a i := by
    have jnot : j ∉ S := Finset.mem_compl.mp hj
    let U := insert j (S.erase i)
    have hU : U ∈ candidates := by
      refine Finset.mem_filter.mpr ⟨mem_univ _,?_⟩
      have enj : j ∉ S.erase i := fun hm => jnot (Finset.mem_of_mem_erase hm)
      rw [Finset.card_insert_of_notMem enj, Finset.card_erase_add_one hi, hcard]
    have h := hMax U hU
    have hs' : (S.erase i).sum a + a i = S.sum a := Finset.sum_erase_add _ a hi
    have hj' : j ∉ S.erase i := fun hm => jnot (Finset.mem_of_mem_erase hm)
    rw [show U = insert j (S.erase i) from rfl, Finset.sum_insert hj'] at h
    rw [Nat.add_comm (a j)] at h
    change (S.erase i).sum a + a j ≤ S.sum a at h
    omega
  have hcross : (∑ r ∈ Sᶜ, a r) * S.card ≤ (∑ r ∈ S, a r) * Sᶜ.card := by
    calc
      _ = ∑ i ∈ S, ∑ j ∈ Sᶜ, a j := by simp [Nat.mul_comm]
      _ ≤ ∑ i ∈ S, ∑ _j ∈ Sᶜ, a i := by
        exact Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun j hj => hpoint i hi j hj))
      _ = _ := by simp [Finset.sum_mul, Nat.mul_comm]
  have huniv := Finset.sum_add_sum_compl S a
  have hsize := Finset.card_add_card_compl S
  rw [← huniv, ← hsize, Nat.add_mul, Nat.mul_add]
  omega

lemma blockBudget (n a M : ℕ) (hn : 2 ≤ n) (hM : M ≤ Fintype.card (Edge n)) :
    let T := n+a
    let p := 1+a/n
    let s := min n (16*(1+M/T))
    let r := (n-1)/s+1
    0 < s ∧ 0 < r ∧ n ≤ r*s ∧ r*s ≤ 2*n ∧
      2*s+2 ≤ 64*(1+M/T) ∧ M*r ≤ Fintype.card (Edge n) * min p r := by
  dsimp only
  let T := n+a
  let p := 1+a/n
  let s := min n (16*(1+M/T))
  let r := (n-1)/s+1
  change 0 < s ∧ 0 < r ∧ n ≤ r*s ∧ r*s ≤ 2*n ∧
      2*s+2 ≤ 64*(1+M/T) ∧ M*r ≤ Fintype.card (Edge n) * min p r
  have npos : 0 < n := by omega
  have Tpos : 0 < T := by dsimp [T]; omega
  have ppos : 0 < p := by simp [p]
  have spos : 0 < s := lt_min npos (Nat.mul_pos (by decide) (by simp))
  have rpos : 0 < r := Nat.zero_lt_succ _
  have sn : s ≤ n := min_le_left _ _
  have sb : s ≤ 16*(1+M/T) := min_le_right _ _
  have hdiv := Nat.div_add_mod (n-1) s
  have hmod := Nat.mod_lt (n-1) spos
  have crs : r*s = s*((n-1)/s)+s := by rw [show r = (n-1)/s+1 from rfl]; ring
  have nrs : n ≤ r*s := by omega
  have rsl : r*s ≤ 2*n := by omega
  refine ⟨spos,rpos,nrs,rsl,by omega,?_⟩
  by_cases hrp : r ≤ p
  · rw [min_eq_right hrp]
    exact Nat.mul_le_mul_right _ hM
  have hl : p < r := by omega
  rw [min_eq_left hl.le]
  have hsn : s < n := by
    refine lt_of_le_of_ne sn ?_
    intro h
    have : (n-1)/s = 0 := Nat.div_eq_of_lt (by omega)
    dsimp [r] at hl
    omega
  have seq : s = 16*(1+M/T) := by
    by_cases ho : n ≤ 16 * (1 + M / T)
    · have : s = n := min_eq_left ho
      omega
    · exact min_eq_right (by omega)
  have posdiv := Nat.mod_lt a npos
  have moddiv := Nat.div_add_mod a n
  have maxT : T ≤ 2*n*p := by
    dsimp [T,p]
    rw [Nat.mul_add, Nat.mul_one]
    nlinarith [Nat.zero_le (n*(a/n))]
  have ltM : M < T*(1+M/T) := by
    have hm := Nat.mod_lt M Tpos
    have hd := Nat.div_add_mod M T
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have mult : 8*M ≤ n*p*s := by
    have h := Nat.mul_le_mul_right (8*(1 + M/T)) maxT
    rw [seq]
    calc
      8*M ≤ 8*(T*(1+M/T)) := Nat.mul_le_mul_left _ ltM.le
      _ = T*(8*(1+M/T)) := by ring
      _ ≤ (2*n*p)*(8*(1+M/T)) := h
      _ = n*p*(16*(1+M/T)) := by ring
  let Q := Fintype.card (Edge n)
  have hnQ : n*n ≤ 4*Q := edgeCard hn
  have hlarge := Nat.mul_le_mul_right r mult
  have hsmall := Nat.mul_le_mul_left (n*p) rsl
  have hQ := Nat.mul_le_mul_right (2*p) hnQ
  have heq : n*p*s*r = (n*p)*(r*s) := by ring
  have heq' : n*p*(2*n) = (n*n)*(2*p) := by ring
  rw [heq] at hlarge
  rw [heq'] at hsmall
  have : 8*M*r ≤ 8*(Q*p) := by
    calc
      8*M*r ≤ (n*p)*(r*s) := hlarge
      _ ≤ (n*n)*(2*p) := hsmall
      _ ≤ 4*Q*(2*p) := hQ
      _ = 8*(Q*p) := by ring
  rw [Nat.mul_assoc] at this
  exact Nat.le_of_mul_le_mul_left this (by decide)

def block {n r s : ℕ} (hs : 0 < s) (hns : n ≤ r*s) (v : Fin n) : Fin r :=
  ⟨v.val/s,(Nat.div_lt_iff_lt_mul hs).mpr (v.isLt.trans_le hns)⟩

lemma blockFiber {n r s : ℕ} (hs : 0 < s) (hns : n ≤ r*s) (i : Fin r) :
    ((univ : Finset (Fin n)).filter (fun v => block hs hns v = i)).card ≤ s := by
  classical
  let old := (univ : Finset (Fin n)).filter (fun v => block hs hns v = i)
  refine (Finset.card_le_card_of_injOn (fun v : Fin n => v.val % s)
    (t := Finset.range s) ?_ ?_).trans_eq (Finset.card_range _)
  · intro v _
    exact Finset.mem_range.mpr (Nat.mod_lt _ hs)
  · intro a ha b hb h
    have ha' : a.val / s = i.val := congrArg Fin.val (Finset.mem_filter.mp ha).2
    have hb' : b.val / s = i.val := congrArg Fin.val (Finset.mem_filter.mp hb).2
    have ea := Nat.div_add_mod a.val s
    have eb := Nat.div_add_mod b.val s
    change a.val % s = b.val % s at h
    rw [ha', h] at ea
    rw [hb'] at eb
    exact Fin.ext (ea.symm.trans eb)

lemma group_label_eq {r : ℕ} [NeZero r] (i j : Fin r) :
    min i (i+j-i) = min j (i+j-j) := by
  rw [add_sub_cancel_left, add_sub_cancel_right, min_comm]

lemma groupFiber {n r s : ℕ} [NeZero r] (hs : 0 < s) (hns : n ≤ r*s) (c i : Fin r) :
    ((univ : Finset (Fin n)).filter (fun v => min (block hs hns v) (c-block hs hns v) = i)).card ≤ 2*s := by
  classical
  let G (j : Fin r) := (univ : Finset (Fin n)).filter (fun v => block hs hns v = j)
  have sub : ((univ : Finset (Fin n)).filter (fun v => min (block hs hns v) (c-block hs hns v) = i)) ⊆ G i ∪ G (c-i) := by
    intro v hv
    have eq := (Finset.mem_filter.mp hv).2
    by_cases h : block hs hns v ≤ c-block hs hns v
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, (min_eq_left h).symm.trans eq⟩)
    · have h' : c - block hs hns v = i := (min_eq_right (le_of_not_ge h)).symm.trans eq
      have hv' : block hs hns v = c-i := by rw [← h', sub_sub_cancel]
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hv'⟩)
  have h1 := blockFiber hs hns i
  have h2 := blockFiber hs hns (c-i)
  change (G i).card ≤ s at h1
  change (G (c-i)).card ≤ s at h2
  have hc := (card_le_card sub).trans (card_union_le (G i) (G (c-i)))
  exact hc.trans (by change (G i).card + (G (c-i)).card ≤ _; omega)

lemma coverRounds (n a M : ℕ) (hn : 2 ≤ n) (hM : M ≤ Fintype.card (Edge n)) :
    let T := n+a
    let w := 64*(1+M/T)
    ∃ (r : ℕ) (S : Finset (Fin r)) (g : Fin r → Fin n → Fin r)
      (er : Edge n → Fin r) (A : Finset (Edge n)) (sel : Fin r),
      sel ∈ S ∧ S.card ≤ 1+a/n ∧ A.card = M ∧
      (∀ e ∈ A, er e ∈ S ∧ g (er e) (first e) = g (er e) (second e)) ∧
      (∀ c i, 2 + ((univ : Finset (Fin n)).filter (fun v => g c v = i)).card ≤ w) := by
  classical
  dsimp only
  let s := min n (16*(1+M/(n+a)))
  let r := (n-1)/s+1
  obtain ⟨hs,hr,hnrs,_,hwidth,hcapacity⟩ := blockBudget n a M hn hM
  change 0 < r at hr
  letI : NeZero r := ⟨Nat.ne_of_gt hr⟩
  let b : Fin n → Fin r := block hs hnrs
  let g (c : Fin r) (v : Fin n) := min (b v) (c-b v)
  let er (e : Edge n) := b (first e)+b (second e)
  let parts (c : Fin r) := ((univ : Finset (Edge n)).filter (fun e => er e = c)).card
  obtain ⟨S,hS,hlarge⟩ := chooseLargest parts (1+a/n)
  rw [Fintype.card_fin] at hS hlarge
  have hsum : (∑ c : Fin r, parts c) = Fintype.card (Edge n) := by
    have t := Finset.sum_card_fiberwise_eq_card_filter (univ : Finset (Edge n)) (univ : Finset (Fin r)) er
    simpa using t
  let covered := (univ : Finset (Edge n)).filter (fun e => er e ∈ S)
  have hc : covered.card = ∑ c ∈ S, parts c :=
    (Finset.sum_card_fiberwise_eq_card_filter (univ : Finset (Edge n)) S er).symm
  have enough : M ≤ covered.card := by
    rw [← hS] at hcapacity
    rw [hsum, ← hc] at hlarge
    exact Nat.le_of_mul_le_mul_right (hcapacity.trans hlarge) hr
  obtain ⟨A,hAs,hAc⟩ := Finset.exists_subset_card_eq enough
  have hpos : 0 < S.card := by rw [hS]; exact lt_min (by simp) hr
  obtain ⟨sel,hsel⟩ := Finset.card_pos.mp hpos
  refine ⟨r,S,g,er,A,sel,hsel,by rw [hS]; exact min_le_left _ _,hAc,?_,?_⟩
  · intro e he
    exact ⟨(Finset.mem_filter.mp (hAs he)).2,group_label_eq _ _⟩
  · intro c i
    have h := groupFiber hs hnrs c i
    change ((univ : Finset (Fin n)).filter (fun v => g c v = i)).card ≤ 2*s at h
    omega

abbrev nodes (l : ℕ) := 2*l-1

def index {l : ℕ} (j : Fin (nodes l)) : Fin l := ⟨(j.val+1)/2,by
  have h := j.isLt
  dsimp [nodes] at h
  omega⟩

def leafIndex {l : ℕ} (j : Fin l) : Fin (nodes l) :=
  ⟨if j.val = 0 then 0 else 2*j.val-1,by
    have h := j.isLt
    dsimp [nodes]
    split <;> omega⟩

abbrev isLeaf {l : ℕ} (j : Fin (nodes l)) : Prop := j.val=0 ∨ j.val % 2=1

lemma leafIndex_isLeaf {l : ℕ} (j : Fin l) : isLeaf (leafIndex j) := by
  unfold isLeaf leafIndex
  dsimp
  split <;> omega

lemma leafIndex_index {l : ℕ} (j : Fin (nodes l)) (h : isLeaf j) : leafIndex (index j) = j := by
  apply Fin.ext
  change (if (j.val+1)/2 = 0 then 0 else 2*((j.val+1)/2)-1) = j.val
  dsimp [isLeaf] at h
  split <;> omega

lemma index_leafIndex {l : ℕ} (j : Fin l) : index (leafIndex j) = j := by
  apply Fin.ext
  change ((if j.val=0 then 0 else 2*j.val-1)+1)/2 = j.val
  split <;> omega

noncomputable def spine {K : Type*} {l : ℕ} (item : Fin l → K) : Ops K (nodes l) := fun j =>
  if h : isLeaf j then .inl (item (index j)) else
    .inr (⟨j.val-2,j.isLt.trans_le' (Nat.sub_le _ _)⟩,
      ⟨j.val-1,j.isLt.trans_le' (Nat.sub_le _ _)⟩)

lemma spine_left {K : Type*} {l : ℕ} (item : Fin l → K) (j : Fin (nodes l)) (h : isLeaf j) :
    spine item j = Sum.inl (item (index j)) := by simp [spine,h]

lemma spine_right {K : Type*} {l : ℕ} (item : Fin l → K) (j : Fin (nodes l)) (h : ¬ isLeaf j) :
    spine item j = Sum.inr (⟨j.val-2,j.isLt.trans_le' (Nat.sub_le _ _)⟩,
      ⟨j.val-1,j.isLt.trans_le' (Nat.sub_le _ _)⟩) := by simp [spine,h]

lemma spine_earlier {K : Type*} {l : ℕ} (item : Fin l → K) :
    ∀ j a b, spine item j = Sum.inr (a,b) → a.val < j.val ∧ b.val < j.val ∧ a ≠ b := by
  intro j a b h
  by_cases hj : isLeaf j
  · rw [spine_left item j hj] at h
    contradiction
  · rw [spine_right item j hj] at h
    injection h with h
    obtain ⟨ea,eb⟩ := Prod.mk.inj h
    rw [← ea,← eb]
    dsimp [isLeaf] at hj
    refine ⟨by dsimp; omega,by dsimp; omega,?_⟩
    intro he
    have he := congrArg Fin.val he
    dsimp at he
    omega

lemma spine_isChild {K : Type*} {l : ℕ} (item : Fin l → K) {i j : Fin (nodes l)} :
    IsChild (spine item) i j ↔ ¬isLeaf j ∧ (i.val = j.val-2 ∨ i.val = j.val-1) := by
  by_cases hj : isLeaf j
  · simp only [hj, not_true_eq_false, false_and, iff_false]
    rintro ⟨a,b,h,_⟩
    rw [spine_left item j hj] at h
    contradiction
  · have hj' : ¬ isLeaf j := hj
    constructor
    · rintro ⟨a,b,h,hi⟩
      rw [spine_right item j hj'] at h
      injection h with h
      obtain ⟨ea,eb⟩ := Prod.mk.inj h
      subst a; subst b
      exact ⟨hj',hi.imp (congrArg Fin.val) (congrArg Fin.val)⟩
    · rintro ⟨_,h⟩
      refine ⟨_,_,spine_right item j hj',h.imp Fin.ext Fin.ext⟩

lemma spine_parent_index {K : Type*} {l : ℕ} (item : Fin l → K) {i j : Fin (nodes l)}
    (h : IsChild (spine item) i j) : j.val=if i.val % 2=0 then i.val+2 else i.val+1 := by
  obtain ⟨hj,hi⟩ := (spine_isChild item).mp h
  dsimp [isLeaf] at hj
  split <;> omega

lemma spine_parent_count {K : Type*} {l : ℕ} (item : Fin l → K) (i : Fin (nodes l)) :
    letI : ∀ q : Prop, Decidable q := Classical.propDecidable
    ((univ : Finset (Fin (nodes l))).filter (fun p => IsChild (spine item) i p)).card =
      if i.val+1 = nodes l then 0 else 1 := by
  classical
  let P := (univ : Finset (Fin (nodes l))).filter (fun p => IsChild (spine item) i p)
  change P.card = _
  have hi := i.isLt
  by_cases hlast : i.val+1=nodes l
  · rw [if_pos hlast, Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    have hp := spine_parent_index item ((Finset.mem_filter.mp hj).2)
    have hbound := j.isLt
    split at hp <;> omega
  · have hj : (if i.val % 2=0 then i.val+2 else i.val+1) < nodes l := by
      dsimp [nodes] at hi hlast ⊢
      split <;> omega
    let j : Fin (nodes l) := ⟨_,hj⟩
    have hs : j ∈ P := by
      apply Finset.mem_filter.mpr
      refine ⟨mem_univ _,(spine_isChild item).mpr ?_⟩
      unfold isLeaf
      dsimp [j]
      split <;> omega
    rw [if_neg hlast, Finset.card_eq_one]
    refine ⟨j,?_⟩
    ext p
    simp only [Finset.mem_singleton]
    constructor
    · intro hp
      exact Fin.ext (spine_parent_index item ((Finset.mem_filter.mp hp).2))
    · rintro rfl
      exact hs

lemma spine_freq {K : Type*} [DecidableEq K] {l : ℕ} (item : Fin l → K) (z : K) :
    ((univ : Finset (Fin (nodes l))).filter (fun p => spine item p = Sum.inl z)).card =
      ((univ : Finset (Fin l)).filter (fun j => item j = z)).card := by
  classical
  let f : Fin l ↪ Fin (nodes l) := ⟨leafIndex,fun i j h => by
    have e := congrArg index h
    simpa only [index_leafIndex] using e⟩
  let s := (univ : Finset (Fin l)).filter (fun j => item j = z)
  have eq : ((univ : Finset (Fin (nodes l))).filter (fun p => spine item p = Sum.inl z)) = s.map f := by
    ext j
    constructor
    · intro hj
      have heq := (Finset.mem_filter.mp hj).2
      by_cases h : isLeaf j
      · rw [spine_left item j h] at heq
        exact Finset.mem_map.mpr ⟨index j,Finset.mem_filter.mpr ⟨mem_univ _,Sum.inl.inj heq⟩,leafIndex_index j h⟩
      · rw [spine_right item j h] at heq
        contradiction
    · intro hj
      obtain ⟨k,hk,hkj⟩ := Finset.mem_map.mp hj
      have hk' := (Finset.mem_filter.mp hk).2
      have heq : leafIndex k = j := hkj
      subst j
      apply Finset.mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      change spine item (leafIndex k) = Sum.inl z
      rw [spine_left item _ (leafIndex_isLeaf k), index_leafIndex,hk']
  rw [eq,Finset.card_map]

def prefixRun {S : Type*} {l : ℕ} (step : Fin l → S → S) (init : S) (k : ℕ) : S :=
  ((List.ofFn step).take k).foldl (fun s f => f s) init

lemma prefix_succ {S : Type*} {l : ℕ} (step : Fin l → S → S) (init : S) (k : Fin l) :
    prefixRun step init (k.val+1) = step k (prefixRun step init k.val) := by
  have h : k.val < (List.ofFn step).length := by simpa using k.isLt
  rw [prefixRun, List.take_succ_eq_append_getElem h, List.foldl_append, List.getElem_ofFn]
  rfl

lemma spineScan {K S : Type*} {l : ℕ} (hl : 0 < l) (item : Fin l → K) (init : S)
    (act : Fin l → S → Bool → S) (send : Bool → S) (recv : S → Bool)
    (decode : ∀ b, recv (send b) = b) :
    ∃ (rd : Fin (nodes l) → Bool → S) (mix : Fin (nodes l) → S → S → S),
      ∀ bits : K → Bool, ∃ val, Law (spine item) rd mix bits val ∧
        ∀ j, j.val+1=nodes l →
          val j = (List.ofFn (fun i => fun s => act i s (bits (item i)))).foldl (fun s f => f s) init := by
  classical
  let rd (j : Fin (nodes l)) (b : Bool) := if j.val=0 then act (index j) init b else send b
  let mix (j : Fin (nodes l)) (s t : S) := act (index j) s (recv t)
  refine ⟨rd,mix,?_⟩
  intro bits
  let step (i : Fin l) (s : S) := act i s (bits (item i))
  let val (j : Fin (nodes l)) : S :=
    if j.val % 2=1 then send (bits (item (index j))) else prefixRun step init ((index j).val+1)
  refine ⟨val, ?_, ?_⟩
  · intro j
    by_cases hj : isLeaf j
    · rw [spine_left item j hj]
      change val j = rd j (bits (item (index j)))
      rcases hj with h0|h1
      · have hh : j.val % 2 ≠ 1 := by omega
        have k0 : (index j).val = 0 := by change (j.val+1)/2 = 0; omega
        unfold val rd
        rw [ite_eq_right hh,ite_eq_left h0,prefix_succ]
        rw [k0]
        rfl
      · have hh : j.val ≠ 0 := by omega
        simp [val,rd,h1,hh]
    · rw [spine_right item j hj]
      let a : Fin (nodes l) := ⟨j.val-2,j.isLt.trans_le' (Nat.sub_le _ _)⟩
      let b : Fin (nodes l) := ⟨j.val-1,j.isLt.trans_le' (Nat.sub_le _ _)⟩
      change val j = mix j (val a) (val b)
      have jeven : j.val % 2 ≠ 1 := fun h => hj (Or.inr h)
      have aeven : a.val % 2 ≠ 1 := by dsimp [a]; dsimp [isLeaf] at hj; omega
      have bodd : b.val % 2 = 1 := by dsimp [b]; dsimp [isLeaf] at hj; omega
      have idxb : index b = index j := by
        apply Fin.ext
        change (j.val-1+1)/2 = (j.val+1)/2
        dsimp [isLeaf] at hj
        omega
      have idxa : (index a).val+1 = (index j).val := by
        change (j.val-2+1)/2+1 = (j.val+1)/2
        dsimp [isLeaf] at hj
        omega
      unfold val mix
      rw [ite_eq_right jeven,ite_eq_right aeven,ite_eq_left bodd,idxa,idxb,decode,prefix_succ]
  · intro j hj
    have heven : j.val % 2 ≠ 1 := by dsimp [nodes] at hj; omega
    have hlast : (index j).val+1 = l := by
      change (j.val+1)/2+1 = l
      dsimp [nodes] at hj
      omega
    unfold val
    rw [ite_eq_right heven,hlast,prefixRun]
    have ht : (List.ofFn step).take l = List.ofFn step := List.take_of_length_le (by simp)
    rw [ht]

lemma fold_ofFn_get {α S : Type*} (L : List α) (f : S → α → S) (init : S) :
    (List.ofFn (fun i : Fin L.length => L[i.val])).foldl f init = L.foldl f init := by
  rw [List.ofFn_getElem]

abbrev Slots (m : ℕ) := Fin m → Bool

abbrev RunState (m : ℕ) := Bool × Slots m

abbrev ReadCmd (n m : ℕ) := (Fin n × Fin m) ⊕ (Edge n × Option (Fin m) × Option (Fin m))

def cmdKey {n m : ℕ} (c : ReadCmd n m) : Key n :=
  c.elim (fun p => .inl p.1) (fun p => .inr p.1)

def cmdAct {n m : ℕ} (c : ReadCmd n m) (s : RunState m) (b : Bool) : RunState m :=
  c.elim (fun p => (s.1,Function.update s.2 p.2 b))
    (fun p => (s.1 || (b && ((p.2.1.map s.2).getD false || (p.2.2.map s.2).getD false)),s.2))

def runCmd {n m : ℕ} (bits : Key n → Bool) (s : RunState m) (c : ReadCmd n m) : RunState m :=
  cmdAct c s (bits (cmdKey c))

noncomputable def slot {n m : ℕ} (V : Finset (Fin n)) (hb : V.card ≤ m) (hm : 0 < m) (x : Fin n) : Fin m :=
  if h : x ∈ V then Fin.castLEEmb hb (V.equivFin ⟨x,h⟩) else ⟨0,hm⟩

lemma slot_inj {n m : ℕ} (V : Finset (Fin n)) (hb : V.card ≤ m) (hm : 0 < m) :
    Set.InjOn (slot V hb hm) ↑V := by
  intro a ha b hbb he
  change a ∈ V at ha
  change b ∈ V at hbb
  unfold slot at he
  rw [dite_eq_left ha,dite_eq_left hbb] at he
  exact congrArg Subtype.val (V.equivFin.injective ((Fin.castLEEmb hb).injective he))

def loadCmds {n m : ℕ} (place : Fin n → Fin m) (vs : List (Fin n)) : List (ReadCmd n m) :=
  vs.map (fun v => .inl (v,place v))

abbrev EdgeTest (n : ℕ) := Edge n × Bool × Bool

def testCmds {n m : ℕ} (place : Fin n → Fin m) (ts : List (EdgeTest n)) : List (ReadCmd n m) :=
  ts.map fun t => .inr (t.1,
    (if t.2.1 then some (place (first t.1)) else none),
    (if t.2.2 then some (place (second t.1)) else none))

def testGood {n : ℕ} (bits : Key n → Bool) (t : EdgeTest n) : Prop :=
  bits (.inr t.1) = true →
    (t.2.1 = true → bits (.inl (first t.1)) = false) ∧
    (t.2.2 = true → bits (.inl (second t.1)) = false)

lemma load_bad {n m : ℕ} (place : Fin n → Fin m) (vs : List (Fin n)) (bits : Key n → Bool)
    (s : RunState m) : ((loadCmds place vs).foldl (runCmd bits) s).1 = s.1 := by
  induction vs generalizing s with
  | nil => rfl
  | cons x xs ih => simpa [loadCmds,runCmd,cmdAct,cmdKey] using ih (runCmd bits s (Sum.inl (x,place x)))

lemma load_value {n m : ℕ} (V : Finset (Fin n)) (place : Fin n → Fin m)
    (hi : Set.InjOn place ↑V) (vs : List (Fin n)) (bits : Key n → Bool)
    (sub : ∀ v ∈ vs, v ∈ V) (s : RunState m) (x : Fin n) (hx : x ∈ V) :
    ((loadCmds place vs).foldl (runCmd bits) s).2 (place x) =
      if x ∈ vs then bits (.inl x) else s.2 (place x) := by
  induction vs generalizing s with
  | nil => simp [loadCmds]
  | cons y ys ih =>
    have hsub : ∀ v ∈ ys, v ∈ V := fun v hv => sub v (List.mem_cons_of_mem _ hv)
    have hy : y ∈ V := sub _ (List.mem_cons_self ..)
    change ((loadCmds place ys).foldl (runCmd bits) (runCmd bits s (Sum.inl (y,place y)))).2 (place x) = _
    rw [ih hsub]
    by_cases ht : x ∈ ys
    · simp [ht]
    · simp only [ht,ite_false,List.mem_cons,or_false]
      by_cases he : x = y
      · subst y
        simp [runCmd,cmdKey,cmdAct]
      · have hne : place x ≠ place y := fun h => he (hi hx hy h)
        simp [he,runCmd,cmdKey,cmdAct,Function.update_of_ne hne]

lemma test_mem_preserved {n m : ℕ} (place : Fin n → Fin m) (ts : List (EdgeTest n))
    (bits : Key n → Bool) (s : RunState m) :
    ((testCmds place ts).foldl (runCmd bits) s).2 = s.2 := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
    simp only [testCmds,List.map_cons,List.foldl_cons]
    rw [← testCmds, ih]
    rfl

lemma test_check {n m : ℕ} (place : Fin n → Fin m) (ts : List (EdgeTest n))
    (bits : Key n → Bool) (s : RunState m)
    (hmem : ∀ t ∈ ts,
      (t.2.1 = true → s.2 (place (first t.1)) = bits (.inl (first t.1))) ∧
      (t.2.2 = true → s.2 (place (second t.1)) = bits (.inl (second t.1)))) :
    ((testCmds place ts).foldl (runCmd bits) s).1 = false ↔ s.1 = false ∧ ∀ t ∈ ts, testGood bits t := by
  induction ts generalizing s with
  | nil => simp [testCmds]
  | cons t ts ih =>
    let cmd : ReadCmd n m := .inr (t.1,
      if t.2.1 then some (place (first t.1)) else none,
      if t.2.2 then some (place (second t.1)) else none)
    let next := runCmd bits s cmd
    have eq₂ : next.2 = s.2 := rfl
    have hrest : ∀ a ∈ ts,
        (a.2.1 = true → next.2 (place (first a.1)) = bits (.inl (first a.1))) ∧
        (a.2.2 = true → next.2 (place (second a.1)) = bits (.inl (second a.1))) := by
      intro a ha
      rw [eq₂]
      exact hmem a (List.mem_cons_of_mem _ ha)
    change ((testCmds place ts).foldl (runCmd bits) next).1 = false ↔ _
    rw [ih _ hrest]
    have hhead : next.1 = false ↔ s.1 = false ∧ testGood bits t := by
      have h := hmem t (List.mem_cons_self ..)
      change (s.1 || (bits (.inr t.1) && (((if t.2.1 then some (place (first t.1)) else none).map s.2).getD false ||
        ((if t.2.2 then some (place (second t.1)) else none).map s.2).getD false))) = false ↔ _
      cases hA : t.2.1 <;> cases hB : t.2.2 <;> cases hE : bits (.inr t.1) <;>
        simp [hA,hB,hE,testGood,h.1,h.2]
    rw [hhead]
    simp only [List.forall_mem_cons]
    tauto

lemma group_check {n m : ℕ} (V : Finset (Fin n)) (hb : V.card ≤ m) (hm : 0 < m)
    (ts : List (EdgeTest n)) (bits : Key n → Bool) (s : RunState m)
    (hV : ∀ t ∈ ts, (t.2.1 = true → first t.1 ∈ V) ∧ (t.2.2 = true → second t.1 ∈ V)) :
    ((loadCmds (slot V hb hm) V.toList ++ testCmds (slot V hb hm) ts).foldl (runCmd bits) s).1 = false ↔
      s.1 = false ∧ ∀ t ∈ ts, testGood bits t := by
  let p := slot V hb hm
  let s' := (loadCmds p V.toList).foldl (runCmd bits) s
  have hmem : ∀ t ∈ ts,
      (t.2.1 = true → s'.2 (p (first t.1)) = bits (.inl (first t.1))) ∧
      (t.2.2 = true → s'.2 (p (second t.1)) = bits (.inl (second t.1))) := by
    intro t ht
    have lookup (v : Fin n) (hv : v ∈ V) : s'.2 (p v) = bits (.inl v) := by
      have he := load_value V p (slot_inj ..) V.toList bits
        (fun x hj => Finset.mem_toList.mp hj) s v hv
      simpa only [Finset.mem_toList.mpr hv,ite_true] using he
    exact ⟨fun hx => lookup _ ((hV t ht).1 hx),fun hx => lookup _ ((hV t ht).2 hx)⟩
  rw [List.foldl_append]
  change ((testCmds p ts).foldl (runCmd bits) s').1 = false ↔ _
  rw [test_check p ts bits s' hmem]
  rw [show s'.1 = s.1 from load_bad ..]

lemma flat_group_check {G : Type*} {n m : ℕ} (pg : G → List (ReadCmd n m))
    (ok : G → Prop) (gs : List G) (bits : Key n → Bool) (s : RunState m)
    (each : ∀ g s, ((pg g).foldl (runCmd bits) s).1 = false ↔ s.1 = false ∧ ok g) :
    ((gs.flatMap pg).foldl (runCmd bits) s).1 = false ↔ s.1 = false ∧ ∀ g ∈ gs, ok g := by
  induction gs generalizing s with
  | nil => simp
  | cons g gs ih =>
    rw [List.flatMap_cons,List.foldl_append,ih,each]
    simp only [List.forall_mem_cons]
    tauto

lemma count_toList {A : Type*} (s : Finset A) (p : A → Prop) [DecidablePred p] :
    s.toList.countP (fun a => decide (p a)) = (s.filter p).card := by
  classical
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (s.nodup_toList.filter _)]
  congr 1
  ext a
  simp [List.mem_filter]

lemma sum_indicator {A : Type*} [DecidableEq A] (s : Finset A) (a : A) :
    (∑ z ∈ s, if z = a then (1 : ℕ) else 0) = if a ∈ s then 1 else 0 := by
  rw [Finset.sum_boole,Finset.filter_eq']
  split <;> simp

lemma count_fin_occurrences {A B : Type*} [DecidableEq B] (prg : List A) (key : A → B) (z : B) :
    ((univ : Finset (Fin prg.length)).filter (fun i => key prg[i.val] = z)).card =
      prg.countP (fun cmd => decide (key cmd = z)) := by
  classical
  let q (i : Fin prg.length) := key prg[i.val] = z
  have hperm : ((univ : Finset (Fin prg.length)).toList).Perm (List.finRange prg.length) :=
    (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange _)).mpr
      (by intro i; simp [List.mem_finRange])
  rw [← count_toList _ q, hperm.countP_eq]
  have eq : (List.finRange prg.length).map (fun i : Fin prg.length => prg[i.val]) = prg := by
    rw [← List.ofFn_eq_map, List.ofFn_getElem]
  calc
    _ = ((List.finRange prg.length).map (fun i : Fin prg.length => prg[i.val])).countP
          (fun cmd => decide (key cmd = z)) := by rw [List.countP_map]; rfl
    _ = _ := congrArg (List.countP (fun cmd => decide (key cmd = z))) eq

noncomputable def edgeTests {n r : ℕ} (S : Finset (Fin r)) (sel : Fin r) (A : Finset (Edge n))
    (g : Fin r → Fin n → Fin r) (er : Edge n → Fin r) (c : Fin r × Fin r) : List (EdgeTest n) :=
    ((A.filter (fun e => er e = c.1 ∧ g c.1 (first e) = c.2)).toList.map (fun e => (e,true,true))) ++
    (((univ \ A).filter (fun e => c.1 = sel ∧ g c.1 (first e) = c.2)).toList.map (fun e => (e,true,false))) ++
    (((univ \ A).filter (fun e => c.1 = sel ∧ g c.1 (second e) = c.2)).toList.map (fun e => (e,false,true)))

lemma tests_mem {n r : ℕ} {S : Finset (Fin r)} {sel : Fin r} {A : Finset (Edge n)}
    {g : Fin r → Fin n → Fin r} {er : Edge n → Fin r} {c : Fin r × Fin r} {e : Edge n} {a b : Bool} :
    (e,a,b) ∈ edgeTests S sel A g er c ↔
      (e ∈ A ∧ er e = c.1 ∧ g c.1 (first e) = c.2 ∧ a = true ∧ b = true) ∨
      (e ∉ A ∧ c.1 = sel ∧ g c.1 (first e) = c.2 ∧ a = true ∧ b = false) ∨
      (e ∉ A ∧ c.1 = sel ∧ g c.1 (second e) = c.2 ∧ a = false ∧ b = true) := by
  simp [edgeTests,Finset.mem_sdiff,and_comm,and_left_comm,and_assoc,or_comm,or_left_comm,or_assoc]

lemma makesSchedule (n a B : ℕ) (hn : 2 ≤ n) :
    let q := Fintype.card (Edge n)
    let w := 64 * (1 + (q-B)/(n+a))
    ∃ pg : List (ReadCmd n (w-1)),
      (∀ v : Fin n, 1 ≤ pg.countP (fun c => decide (cmdKey c = .inl v))) ∧
      (∑ v : Fin n, pg.countP (fun c => decide (cmdKey c = .inl v))) ≤ n+a ∧
      (∀ v : Fin n, pg.countP (fun c => decide (cmdKey c = .inl v)) ≤ 1+a/n) ∧
      (∀ e : Edge n, 1 ≤ pg.countP (fun c => decide (cmdKey c = .inr e)) ∧
        pg.countP (fun c => decide (cmdKey c = .inr e)) ≤ 2) ∧
      ((univ : Finset (Edge n)).filter (fun e => 1 < pg.countP (fun c => decide (cmdKey c = .inr e)))).card ≤ B ∧
      ∀ bits : Key n → Bool,
        ((pg.foldl (runCmd bits) (false,fun _ => false)).1 = false ↔ Good bits) := by
  classical
  dsimp only
  let q := Fintype.card (Edge n)
  let M := q-B
  let w := 64 * (1 + M/(n+a))
  have w2 : 2 ≤ w := by have hl : 0 ≤ M/(n+a) := Nat.zero_le _; dsimp [w]; omega
  have hm : 0 < w-1 := by omega
  obtain ⟨r,S,g,er,A,sel,hs,hS,hA,hgrp,hwidth⟩ := coverRounds n a M hn (Nat.sub_le _ _)
  let grp := S ×ˢ (univ : Finset (Fin r))
  let V (c : Fin r × Fin r) := (univ : Finset (Fin n)).filter (fun v => g c.1 v = c.2)
  let W (c : Fin r × Fin r) : (V c).card ≤ w-1 := by
    have h := hwidth c.1 c.2
    change 2 + (V c).card ≤ w at h
    omega
  let ts := edgeTests S sel A g er
  let PG (c : Fin r × Fin r) := loadCmds (slot (V c) (W c) hm) (V c).toList ++
    testCmds (slot (V c) (W c) hm) (ts c)
  let pg := grp.toList.flatMap PG
  have correctSlot (c : Fin r × Fin r) :
      ∀ t ∈ ts c, (t.2.1 = true → first t.1 ∈ V c) ∧ (t.2.2 = true → second t.1 ∈ V c) := by
    rintro ⟨e,a,b⟩ ht
    rcases tests_mem.mp ht with h | h | h
    · have hc := hgrp e h.1
      have he : g c.1 (second e) = c.2 := by
        rw [← h.2.1,← hc.2,h.2.1,h.2.2.1]
      exact ⟨fun _ => Finset.mem_filter.mpr ⟨mem_univ _,h.2.2.1⟩,
        fun _ => Finset.mem_filter.mpr ⟨mem_univ _,he⟩⟩
    · exact ⟨fun _ => Finset.mem_filter.mpr ⟨mem_univ _,h.2.2.1⟩,fun hb => by simp [h.2.2.2.2] at hb⟩
    · exact ⟨fun ha => by simp [h.2.2.2.1] at ha,fun _ => Finset.mem_filter.mpr ⟨mem_univ _,h.2.2.1⟩⟩
  have stateCorrect (bits : Key n → Bool) :
      ((pg.foldl (runCmd bits) (false,fun _ => false)).1 = false ↔ Good bits) := by
    unfold pg
    rw [flat_group_check PG (fun c => ∀ t ∈ ts c, testGood bits t) grp.toList bits _
      (fun c state => group_check (V c) (W c) hm (ts c) bits state (correctSlot c))]
    simp only [true_and]
    constructor
    · intro h e he
      by_cases ha : e ∈ A
      · let c := (er e,g (er e) (first e))
        have hc : c ∈ grp.toList := Finset.mem_toList.mpr (Finset.mem_product.mpr ⟨(hgrp e ha).1,mem_univ _⟩)
        have ht : (e,true,true) ∈ ts c := tests_mem.mpr (Or.inl ⟨ha,rfl,rfl,rfl,rfl⟩)
        exact ⟨(h c hc _ ht he).1 rfl,(h c hc _ ht he).2 rfl⟩
      · let c₁ := (sel,g sel (first e))
        let c₂ := (sel,g sel (second e))
        have hc₁ : c₁ ∈ grp.toList := Finset.mem_toList.mpr (Finset.mem_product.mpr ⟨hs,mem_univ _⟩)
        have hc₂ : c₂ ∈ grp.toList := Finset.mem_toList.mpr (Finset.mem_product.mpr ⟨hs,mem_univ _⟩)
        have ht₁ : (e,true,false) ∈ ts c₁ := tests_mem.mpr (Or.inr (Or.inl ⟨ha,rfl,rfl,rfl,rfl⟩))
        have ht₂ : (e,false,true) ∈ ts c₂ := tests_mem.mpr (Or.inr (Or.inr ⟨ha,rfl,rfl,rfl,rfl⟩))
        exact ⟨(h c₁ hc₁ _ ht₁ he).1 rfl,(h c₂ hc₂ _ ht₂ he).2 rfl⟩
    · intro h _ _ t _ he
      exact ⟨fun _ => (h t.1 he).1,fun _ => (h t.1 he).2⟩
  have vertexCount (x : Fin n) : pg.countP (fun c => decide (cmdKey c = .inl x)) = S.card := by
    have hlocal (c : Fin r × Fin r) :
        (PG c).countP (fun cmd => decide (cmdKey cmd = .inl x)) =
          if g c.1 x = c.2 then 1 else 0 := by
      simp only [PG,loadCmds,testCmds,List.countP_append,List.countP_map,Function.comp_def,cmdKey,
        Sum.elim_inl,Sum.elim_inr,Sum.inl.injEq,reduceCtorEq,decide_false,List.countP_false,add_zero]
      rw [count_toList]
      rw [Finset.filter_eq']
      split <;> simp_all [V]
    rw [List.countP_flatMap]
    change ((grp.toList).map (fun z => (PG z).countP _)).sum = _
    rw [Finset.sum_map_toList]
    simp only [hlocal]
    rw [Finset.sum_product]
    simp [sum_indicator]
  have edgeCount (e : Edge n) : pg.countP (fun c => decide (cmdKey c = .inr e)) = if e ∈ A then 1 else 2 := by
    have hlocal (c : Fin r × Fin r) :
        (PG c).countP (fun cmd => decide (cmdKey cmd = .inr e)) =
          (if e ∈ A ∧ er e = c.1 ∧ g c.1 (first e) = c.2 then 1 else 0) +
          (if e ∉ A ∧ c.1 = sel ∧ g c.1 (first e) = c.2 then 1 else 0) +
          (if e ∉ A ∧ c.1 = sel ∧ g c.1 (second e) = c.2 then 1 else 0) := by
      simp only [PG,loadCmds,testCmds,List.countP_append,List.countP_map,Function.comp_def,cmdKey,
        Sum.elim_inl,Sum.elim_inr,Sum.inr.injEq,reduceCtorEq,decide_false,List.countP_false,zero_add,ts,edgeTests]
      simp only [Function.const_apply,zero_add]
      rw [count_toList,count_toList,count_toList,Finset.filter_eq',Finset.filter_eq',Finset.filter_eq']
      simp only [Finset.mem_filter,Finset.mem_sdiff,Finset.mem_univ,true_and]
      split <;> split <;> split <;> simp
    rw [List.countP_flatMap]
    change ((grp.toList).map (fun z => (PG z).countP _)).sum = _
    rw [Finset.sum_map_toList]
    simp only [hlocal,Finset.sum_add_distrib]
    by_cases ha : e ∈ A
    · have hsEr : er e ∈ S := (hgrp e ha).1
      simp only [ha,true_and,not_true_eq_false,false_and,ite_false,Finset.sum_const_zero,add_zero]
      rw [Finset.sum_product]
      have hsum (c : Fin r) : (∑ i : Fin r, if er e = c ∧ g c (first e) = i then (1 : ℕ) else 0) =
          if c = er e then 1 else 0 := by
        by_cases he : c = er e
        · subst c
          simp only [true_and,ite_true]
          simpa only [eq_comm,Finset.mem_univ,ite_true] using sum_indicator (univ : Finset (Fin r)) (g (er e) (first e))
        · have hne : er e ≠ c := Ne.symm he
          simp [he,hne]
      simp only [hsum]
      rw [sum_indicator,ite_eq_left hsEr]
      rfl
    · simp only [ha,false_and,ite_false,Finset.sum_const_zero,zero_add,not_false_eq_true,true_and]
      rw [Finset.sum_product,Finset.sum_product]
      have hsum (c : Fin r) (x : Fin n) : (∑ i : Fin r, if c = sel ∧ g c x = i then (1 : ℕ) else 0) =
          if c = sel then 1 else 0 := by
        by_cases he : c = sel
        · subst c
          simp only [true_and,ite_true]
          simpa only [eq_comm,Finset.mem_univ,ite_true] using sum_indicator (univ : Finset (Fin r)) (g sel x)
        · simp [he]
      simp only [hsum]
      simp [sum_indicator,hs]
  refine ⟨pg,?_,?_,?_,?_,?_,stateCorrect⟩
  · intro x
    rw [vertexCount]
    exact Finset.card_pos.mpr ⟨sel,hs⟩
  · have he : (∑ v : Fin n, pg.countP (fun c => decide (cmdKey c = .inl v))) = n*S.card := by
      simp [vertexCount,Nat.mul_comm]
    rw [he]
    have h₁ := Nat.mul_le_mul_left n hS
    have h₂ := Nat.mul_div_le a n
    rw [Nat.mul_add,Nat.mul_one] at h₁
    omega
  · intro x
    rw [vertexCount]
    exact hS
  · intro e
    rw [edgeCount]
    split <;> decide
  · have e : ((univ : Finset (Edge n)).filter (fun e => 1 < pg.countP (fun c => decide (cmdKey c = .inr e)))) = Aᶜ := by
      ext i
      by_cases h : i ∈ A <;> simp [h,edgeCount]
    rw [e,Finset.card_compl,hA]
    dsimp [M,q]
    omega

set_option maxHeartbeats 1000000 in
lemma upperMain (n a B : ℕ) (hn : 2 ≤ n) :
(by
  classical
  exact
      let V := Fin n
      let E := {ij : V × V // ij.1 < ij.2}
      let K := V ⊕ E
      let u := fun e : E => e.val.1
      let v := fun e : E => e.val.2
      let q := Fintype.card E
      let works := fun (w T B vcap ecap : ℕ) =>
        let Z := Fin (2^w)
        ∃ N : ℕ, 0 < N ∧ ∃ op : Fin N → K ⊕ (Fin N × Fin N),
          (∀ j a b, op j = Sum.inr (a,b) → a.val < j.val ∧ b.val < j.val ∧ a ≠ b) ∧
          (∀ i : Fin N, (Finset.univ.filter (fun j => ∃ a b, op j = Sum.inr (a,b) ∧ (i=a ∨ i=b))).card =
            (if i.val+1=N then 0 else 1)) ∧
          let freq := fun z : K => (Finset.univ.filter (fun j => op j = Sum.inl z)).card
          (∀ z, 1 ≤ freq z) ∧ (∑ x : V, freq (Sum.inl x)) ≤ T ∧
          (∀ x : V, freq (Sum.inl x) ≤ vcap) ∧ (∀ e : E, freq (Sum.inr e) ≤ ecap) ∧
          (Finset.univ.filter (fun e : E => 1 < freq (Sum.inr e))).card ≤ B ∧
          ∃ (readBit : Fin N → Bool → Z) (merge : Fin N → Z → Z → Z) (out : Z → Bool),
            ∀ bits : K → Bool, ∃ val : Fin N → Z,
              (∀ j, val j = (op j).elim (fun z => readBit j (bits z))
                (fun p => merge j (val p.1) (val p.2))) ∧
              ∀ j, j.val+1=N → (out (val j) = true ↔ ∀ e : E, bits (Sum.inr e) = true →
                bits (Sum.inl (u e)) = false ∧ bits (Sum.inl (v e)) = false)
      works (64*(1+(q-B)/(n+a))) (n+a) B (1+a/n) 2
) := by
  classical
  dsimp only
  let w := 64*(1+(Fintype.card (Edge n)-B)/(n+a))
  have hw : 2 ≤ w := by
    have h := Nat.zero_le ((Fintype.card (Edge n)-B)/(n+a))
    dsimp [w]
    omega
  let m := w-1
  obtain ⟨pg,hvp,hvs,hvc,hep,hrp,ok⟩ := makesSchedule n a B hn
  let l := pg.length
  have hl : 0 < l := by
    have h := hvp ⟨0,by omega⟩
    exact (show 0 < _ from h).trans_le List.countP_le_length
  let item (i : Fin l) := cmdKey pg[i.val]
  let op := spine item
  have parent (j : Fin (nodes l)) := spine_parent_count item j
  have early := spine_earlier item
  have occurrence (z : Key n) :
      ((univ : Finset (Fin (nodes l))).filter (fun i => op i = Sum.inl z)).card =
        pg.countP (fun c => decide (cmdKey c = z)) :=
    (spine_freq item z).trans (count_fin_occurrences pg cmdKey z)
  have allPositive (z : Key n) : 1 ≤
      ((univ : Finset (Fin (nodes l))).filter fun j => op j = Sum.inl z).card := by
    rw [occurrence]
    cases z with
    | inl v => exact hvp v
    | inr e => exact (hep e).1
  have cardEq : Fintype.card (RunState m) = Fintype.card (Fin (2^w)) := by
    simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fun,Fintype.card_fin]
    have he : m+1=w := by dsimp [m]; omega
    rw [← he,pow_succ, Nat.mul_comm]
  let enc : RunState m ≃ Fin (2^w) := Fintype.equivOfCardEq cardEq
  let init : RunState m := (false,fun _ => false)
  let act (i : Fin l) := cmdAct pg[i.val]
  let wire (b : Bool) : RunState m := (b,fun _ => false)
  obtain ⟨rd,mix,hvals⟩ := spineScan hl item init act wire Prod.fst (fun _ => rfl)
  let rdb (j : Fin (nodes l)) (b : Bool) := enc (rd j b)
  let mixb (j : Fin (nodes l)) (u v : Fin (2^w)) := enc (mix j (enc.symm u) (enc.symm v))
  let accept (v : Fin (2^w)) := !(enc.symm v).1
  refine ⟨nodes l,?_,op,early,?_,allPositive,?_,?_,?_,?_,rdb,mixb,accept,?_⟩
  · dsimp [nodes]
    omega
  · intro j
    have h := parent j
    unfold IsChild at h
    convert h using 1 <;> congr! <;> apply Subsingleton.elim
  · simp only [occurrence]
    exact hvs
  · intro x
    rw [occurrence]
    exact hvc x
  · intro e
    rw [occurrence]
    exact (hep e).2
  · simpa only [occurrence] using hrp
  · intro bits
    obtain ⟨val,hv,hout⟩ := hvals bits
    refine ⟨fun j => enc (val j),?_,?_⟩
    · intro j
      have he := congrArg enc (hv j)
      cases hh : op j with
      | inl z =>
        change spine item j = Sum.inl z at hh
        simpa only [op,hh,Sum.elim_inl,rdb] using he
      | inr p =>
        change spine item j = Sum.inr p at hh
        simpa only [op,hh,Sum.elim_inr,mixb,Equiv.symm_apply_apply] using he
    · intro j hj
      have valLast := hout j hj
      have folded : (List.ofFn (fun i : Fin l => fun s => act i s (bits (item i)))).foldl
            (fun s f => f s) init = pg.foldl (runCmd bits) init := by
        let f (c : ReadCmd n m) (s : RunState m) := runCmd bits s c
        change (List.ofFn (fun i : Fin l => f pg[i.val])).foldl (fun s b => b s) init = _
        have ofMap : (List.ofFn (fun i : Fin l => f pg[i.val])) = pg.map f := by
          calc
            _ = (List.ofFn (fun i : Fin l => pg[i.val])).map f := (List.map_ofFn (f := fun i : Fin l => pg[i.val]) (g := f)).symm
            _ = _ := by rw [List.ofFn_getElem]
        rw [ofMap,List.foldl_map]
      rw [folded] at valLast
      change (!(enc.symm (enc (val j))).1) = true ↔ Good bits
      rw [Equiv.symm_apply_apply, valLast]
      have hok := ok bits
      change (pg.foldl (runCmd bits) init).1 = false ↔ Good bits at hok
      cases hg : (pg.foldl (runCmd bits) init).1 <;> simpa [hg] using hok

set_option maxHeartbeats 1000000 in
lemma exactAux :
(by
  classical
  exact
    ∀ n : ℕ, 2 ≤ n →
      let V := Fin n
      let E := {ij : V × V // ij.1 < ij.2}
      let K := V ⊕ E
      let u := fun e : E => e.val.1
      let v := fun e : E => e.val.2
      let q := Fintype.card E
      let works := fun (w T B vcap ecap : ℕ) =>
        let Z := Fin (2^w)
        ∃ N : ℕ, 0 < N ∧ ∃ op : Fin N → K ⊕ (Fin N × Fin N),
          (∀ j a b, op j = Sum.inr (a,b) → a.val < j.val ∧ b.val < j.val ∧ a ≠ b) ∧
          (∀ i : Fin N, (Finset.univ.filter (fun j => ∃ a b, op j = Sum.inr (a,b) ∧ (i=a ∨ i=b))).card =
            (if i.val+1=N then 0 else 1)) ∧
          let freq := fun z : K => (Finset.univ.filter (fun j => op j = Sum.inl z)).card
          (∀ z, 1 ≤ freq z) ∧ (∑ x : V, freq (Sum.inl x)) ≤ T ∧
          (∀ x : V, freq (Sum.inl x) ≤ vcap) ∧ (∀ e : E, freq (Sum.inr e) ≤ ecap) ∧
          (Finset.univ.filter (fun e : E => 1 < freq (Sum.inr e))).card ≤ B ∧
          ∃ (readBit : Fin N → Bool → Z) (merge : Fin N → Z → Z → Z) (out : Z → Bool),
            ∀ bits : K → Bool, ∃ val : Fin N → Z,
              (∀ j, val j = (op j).elim (fun z => readBit j (bits z))
                (fun p => merge j (val p.1) (val p.2))) ∧
              ∀ j, j.val+1=N → (out (val j) = true ↔ ∀ e : E, bits (Sum.inr e) = true →
                bits (Sum.inl (u e)) = false ∧ bits (Sum.inl (v e)) = false)
      (∀ w a B vcap ecap, works w (n+a) B vcap ecap → q ≤ B+512*(w+1)*(n+a)) ∧
        ∀ a B : ℕ, works (64*(1+(q-B)/(n+a))) (n+a) B (1+a/n) 2
) := by
  classical
  dsimp only
  intro n hn
  constructor
  · intro w a B vcap ecap h
    obtain ⟨N,hN,op,lt,hparents,hpositive,hT,_,_,hB,rd,mix,out,statement⟩ := h
    let root : Fin N := ⟨N-1,by omega⟩
    have last : root.val+1=N := by dsimp [root]; omega
    have rootTest (j : Fin N) : j.val+1=N ↔ j=root := by
      constructor
      · intro he
        apply Fin.ext
        dsimp [root]
        omega
      · rintro rfl
        exact last
    have hp : PEqualNP.Outside.L_lib_2891.ParentLaw op root := by
      intro j
      have h := hparents j
      have eqite : (if j.val+1=N then (0 : ℕ) else 1) = (if j=root then 0 else 1) := by
        by_cases hJ : j=root
        · rw [ite_eq_left ((rootTest j).mpr hJ),ite_eq_left hJ]
        · have hNo : ¬j.val+1=N := fun h => hJ ((rootTest j).mp h)
          rw [ite_eq_right hNo,ite_eq_right hJ]
      rw [eqite] at h
      unfold parentSet IsChild
      convert h using 1 <;> congr! <;> apply Subsingleton.elim
    have vv (bits : PEqualNP.Outside.L_lib_2891.Key n → Bool) :
        ∃ val, PEqualNP.Outside.L_lib_2891.Law op rd mix bits val ∧
          (out (val root) = true ↔ PEqualNP.Outside.L_lib_2891.Good bits) := by
      obtain ⟨val,hv,ho⟩ := statement bits
      exact ⟨val,hv,ho root last⟩
    have eqPositions (z : Key n) : positions op z = (univ : Finset (Fin N)).filter (fun j => op j = .inl z) := by
      ext j
      simp [pos_mem]
    have eh (z : Key n) : (positions op z).card = _ := congrArg Finset.card (eqPositions z)
    have hpos (e : Edge n) : 1 ≤ (positions op (.inr e)).card := by
      rw [eh]
      exact hpositive (.inr e)
    have hsum : (∑ x : Fin n, (positions op (.inl x)).card) ≤ n+a := by
      simp only [eh]
      exact hT
    have hrep : ((univ : Finset (Edge n)).filter (fun e => 1 < (positions op (.inr e)).card)).card ≤ B := by
      simp only [eh]
      exact hB
    exact lowerMain (T:=n+a) (B:=B) (w:=w) (by omega) (by omega) root lt hp vv hpos hsum hrep
  · intro a B
    exact PEqualNP.Outside.L_lib_2891.upperMain n a B hn


lemma edgeCardClassical (n : ℕ) :
    @Fintype.card (Edge n)
        (@Subtype.fintype (Fin n × Fin n) (fun ij => ij.1 < ij.2)
          (fun ij => Classical.propDecidable (ij.1 < ij.2)) inferInstance) =
      Fintype.card (Edge n) := by
  congr 1
  apply Subsingleton.elim

end PEqualNP.Outside.L_lib_2891

theorem PEqualNP.Outside.L_lib_2891 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : ℕ, 2 ≤ n →
  let V := Fin n
  let E := {ij : V × V // ij.1 < ij.2}
  let K := V ⊕ E
  let u := fun e : E => e.val.1
  let v := fun e : E => e.val.2
  let q := Fintype.card E
  let works := fun (w T B vcap ecap : ℕ) =>
    let Z := Fin (2^w)
    ∃ N : ℕ, 0 < N ∧ ∃ op : Fin N → K ⊕ (Fin N × Fin N),
      (∀ j a b, op j = Sum.inr (a,b) → a.val < j.val ∧ b.val < j.val ∧ a ≠ b) ∧
      (∀ i : Fin N, (Finset.univ.filter (fun j => ∃ a b, op j = Sum.inr (a,b) ∧ (i=a ∨ i=b))).card =
        (if i.val+1=N then 0 else 1)) ∧
      let freq := fun z : K => (Finset.univ.filter (fun j => op j = Sum.inl z)).card
      (∀ z, 1 ≤ freq z) ∧ (∑ x : V, freq (Sum.inl x)) ≤ T ∧
      (∀ x : V, freq (Sum.inl x) ≤ vcap) ∧ (∀ e : E, freq (Sum.inr e) ≤ ecap) ∧
      (Finset.univ.filter (fun e : E => 1 < freq (Sum.inr e))).card ≤ B ∧
      ∃ (readBit : Fin N → Bool → Z) (merge : Fin N → Z → Z → Z) (out : Z → Bool),
        ∀ bits : K → Bool, ∃ val : Fin N → Z,
          (∀ j, val j = (op j).elim (fun z => readBit j (bits z))
            (fun p => merge j (val p.1) (val p.2))) ∧
          ∀ j, j.val+1=N → (out (val j) = true ↔ ∀ e : E, bits (Sum.inr e) = true →
            bits (Sum.inl (u e)) = false ∧ bits (Sum.inl (v e)) = false)
  (∀ w a B vcap ecap, works w (n+a) B vcap ecap → q ≤ B+512*(w+1)*(n+a)) ∧
    ∀ a B : ℕ, works (64*(1+(q-B)/(n+a))) (n+a) B (1+a/n) 2) := by
  intro n hn
  dsimp only
  have h := PEqualNP.Outside.L_lib_2891.exactAux n hn
  dsimp only at h
  rw [PEqualNP.Outside.L_lib_2891.edgeCardClassical n]
  convert h using 1 <;> congr! <;> first | rfl | apply Subsingleton.elim
