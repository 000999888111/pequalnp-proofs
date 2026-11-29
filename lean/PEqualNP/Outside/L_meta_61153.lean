import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61153

abbrev Cell (l : ℕ) := Fin (l+2)
abbrev Path (l : ℕ) := Bool × Cell l
abbrev Site (l : ℕ) := Fin l × Fin 3
abbrev Clause (l : ℕ) := Path l × Fin l
abbrev Occ (l : ℕ) := Path l × Site l
abbrev Link (l : ℕ) := Path l × Fin (l-1)
abbrev Wire (l : ℕ) := (Cell l × Cell l) ⊕ Link l

def cellSite {l : ℕ} (hl : 0 < l) (x : Cell l) : Site l :=
  if h₀ : x.val = 0 then (⟨0,hl⟩,0)
  else if h₁ : x.val = l+1 then (⟨l-1,by omega⟩,2)
  else (⟨x.val-1,by have := x.isLt; omega⟩,1)

def internalSite {l : ℕ} (x : Fin (l-1) × Bool) : Site l :=
  if x.2 then (⟨x.1.val+1,by have := x.1.isLt; omega⟩,0)
  else (⟨x.1.val,by have := x.1.isLt; omega⟩,2)

def decodeSite {l : ℕ} (hl : 0 < l) (s : Site l) : Cell l ⊕ (Fin (l-1) × Bool) :=
  if s.2 = 0 then
    if h : s.1.val = 0 then .inl 0
    else .inr (⟨s.1.val-1,by have := s.1.isLt; omega⟩,true)
  else if s.2 = 1 then .inl ⟨s.1.val+1,by have := s.1.isLt; omega⟩
  else if h : s.1.val+1 = l then .inl ⟨l+1,by omega⟩
  else .inr (⟨s.1.val,by have := s.1.isLt; omega⟩,false)

theorem decode_cell {l : ℕ} (hl : 0 < l) (x : Cell l) :
    decodeSite hl (cellSite hl x) = .inl x := by
  have hx := x.isLt
  by_cases h0 : x.val = 0
  · have e : x = 0 := Fin.ext h0
    subst x
    simp [decodeSite,cellSite]
  · by_cases h1 : x.val = l+1
    · have eq : (l-1)+1 = l := by omega
      simp only [cellSite,h1,dite_eq_left,decodeSite]
      have e : (⟨l+1,by omega⟩ : Cell l) = x := Fin.ext h1.symm
      simpa [eq] using e
    · have e : (⟨x.val-1+1,by omega⟩ : Cell l) = x := Fin.ext (by change x.val-1+1 = x.val; omega)
      simpa [decodeSite,cellSite,h0,h1] using e

theorem decode_internal {l : ℕ} (hl : 0 < l) (c : Fin (l-1)) (b : Bool) :
    decodeSite hl (internalSite (c,b)) = .inr (c,b) := by
  have hc := c.isLt
  cases b
  · have ne : c.val+1 ≠ l := by omega
    simp [decodeSite,internalSite,ne]
  · simp [decodeSite,internalSite]

theorem encode_decode_site {l : ℕ} (hl : 0 < l) (s : Site l) :
    Sum.elim (cellSite hl) internalSite (decodeSite hl s) = s := by
  obtain ⟨c,a⟩ := s
  have hc := c.isLt
  fin_cases a
  · by_cases h : c.val = 0
    · simp [decodeSite,cellSite,h,Fin.ext_iff]
    · simp [decodeSite,internalSite,h,Fin.ext_iff]
      omega
  · have h : c.val ≠ l := ne_of_lt hc
    simp [decodeSite,cellSite,h,Fin.ext_iff]
  · by_cases h : c.val+1 = l
    · simp [decodeSite,cellSite,h,Fin.ext_iff]
      omega
    · simp [decodeSite,internalSite,h]

def siteEquiv {l : ℕ} (hl : 0 < l) : (Cell l ⊕ (Fin (l-1) × Bool)) ≃ Site l where
  toFun := Sum.elim (cellSite hl) internalSite
  invFun := decodeSite hl
  left_inv := by
    intro a
    rcases a with x|⟨c,b⟩
    · exact decode_cell hl x
    · exact decode_internal hl c b
  right_inv := encode_decode_site hl

noncomputable def twist {l : ℕ} (p : Cell l) : Equiv.Perm (Cell l) :=
  Equiv.swap p (Fin.last (l+1))

noncomputable def extOcc {l : ℕ} (hl : 0 < l) (z : Cell l × Cell l) (b : Bool) : Occ l :=
  if b then ((true,z.2),cellSite hl (twist z.2 z.1))
  else ((false,z.1),cellSite hl (twist z.1 z.2))

def intOcc {l : ℕ} (z : Link l) (b : Bool) : Occ l :=
  (z.1,internalSite (z.2,b))

noncomputable def occurrence {l : ℕ} (hl : 0 < l) : Wire l × Bool → Occ l
  | (.inl z,b) => extOcc hl z b
  | (.inr z,b) => intOcc z b

noncomputable def wireOf {l : ℕ} (hl : 0 < l) : Occ l → Wire l × Bool
  | ((side,p),s) =>
    match decodeSite hl s with
    | .inl i =>
      if side then (.inl (twist p i,p),true) else (.inl (p,twist p i),false)
    | .inr (c,b) => (.inr ((side,p),c),b)

theorem occurrence_left {l : ℕ} (hl : 0 < l) (w : Wire l × Bool) :
    wireOf hl (occurrence hl w) = w := by
  rcases w with ⟨a,b⟩
  rcases a with ⟨x,y⟩|⟨p,c⟩
  · cases b <;> simp [wireOf,occurrence,extOcc,decode_cell,twist,Equiv.swap_apply_self]
  · rcases p with ⟨a,p⟩
    simp [wireOf,occurrence,intOcc,decode_internal]

theorem occurrence_right {l : ℕ} (hl : 0 < l) (o : Occ l) :
    occurrence hl (wireOf hl o) = o := by
  rcases o with ⟨⟨b,p⟩,s⟩
  have hs := encode_decode_site hl s
  cases e : decodeSite hl s with
  | inl i =>
    rw [e] at hs
    change cellSite hl i = s at hs
    cases b <;> simp [wireOf,e,occurrence,extOcc,twist,hs]
  | inr z =>
    rcases z with ⟨c,d⟩
    rw [e] at hs
    change internalSite (c,d) = s at hs
    simp [wireOf,e,occurrence,intOcc,hs]

noncomputable def occurrenceEquiv {l : ℕ} (hl : 0 < l) : (Wire l × Bool) ≃ Occ l where
  toFun := occurrence hl
  invFun := wireOf hl
  left_inv := occurrence_left hl
  right_inv := occurrence_right hl

noncomputable def partner {l : ℕ} (hl : 0 < l) : Equiv.Perm (Occ l) :=
  (occurrenceEquiv hl).symm.trans ((Equiv.prodCongr (Equiv.refl (Wire l)) (Equiv.swap false true)).trans (occurrenceEquiv hl))

theorem partner_occurrence {l : ℕ} (hl : 0 < l) (z : Wire l) (b : Bool) :
    partner hl (occurrence hl (z,b)) = occurrence hl (z,!b) := by
  change occurrenceEquiv hl (Equiv.prodCongr (Equiv.refl (Wire l)) (Equiv.swap false true)
    ((occurrenceEquiv hl).symm (occurrenceEquiv hl (z,b)))) = _
  rw [Equiv.symm_apply_apply]
  cases b <;> simp [occurrenceEquiv]

theorem partner_twice {l : ℕ} (hl : 0 < l) (a : Occ l) :
    partner hl (partner hl a) = a := by
  obtain ⟨⟨z,b⟩,rfl⟩ := (occurrenceEquiv hl).surjective a
  change partner hl (partner hl (occurrence hl (z,b))) = occurrence hl (z,b)
  rw [partner_occurrence,partner_occurrence]
  cases b <;> rfl

theorem partner_ne {l : ℕ} (hl : 0 < l) (a : Occ l) : partner hl a ≠ a := by
  obtain ⟨⟨z,b⟩,rfl⟩ := (occurrenceEquiv hl).surjective a
  change partner hl (occurrence hl (z,b)) ≠ occurrence hl (z,b)
  rw [partner_occurrence]
  intro h
  have e : (z,!b) = (z,b) := (occurrenceEquiv hl).injective h
  cases b <;> simp at e

def clauseOf {l : ℕ} (a : Occ l) : Clause l := (a.1,a.2.1)

def litSign {l : ℕ} (hl : 0 < l) (o : Occ l) : Bool :=
  match decodeSite hl o.2 with
  | .inl _ => true
  | .inr (_,b) => !b

theorem cell_sign {l : ℕ} (hl : 0 < l) (p : Path l) (x : Cell l) :
    litSign hl (p,cellSite hl x) = true := by
  simp [litSign,decode_cell]

theorem internal_sign {l : ℕ} (hl : 0 < l) (p : Path l) (c : Fin (l-1)) (b : Bool) :
    litSign hl (p,internalSite (c,b)) = !b := by
  simp [litSign,decode_internal]

abbrev T (l : ℕ) : ℕ := 2*(l+2)*l
abbrev N (l : ℕ) : ℕ := 3*T l
abbrev Row (l : ℕ) := (Occ l × Bool) ⊕ Fin (2*T l)

def on {l : ℕ} (a : Occ l) (b : Bool) : Row l := .inl (a,b)
def pad {l : ℕ} (d : Fin (2*T l)) : Row l := .inr d

noncomputable def clauseKey (l : ℕ) : Clause l ≃ Fin (T l) :=
  (Fintype.equivFin _).trans (finCongr (by simp [Clause,Path,Cell,T]))

noncomputable def occKey (l : ℕ) : Occ l ≃ Fin (N l) :=
  (Fintype.equivFin _).trans (finCongr (by simp [Occ,Path,Cell,Site,N,T]; ring))

noncomputable def rowKey (l : ℕ) : Row l ≃ Fin (8*T l) :=
  (Fintype.equivFin _).trans (finCongr (by simp [Row,Occ,Path,Site,Cell,T]; ring))

noncomputable def labelZero {l : ℕ} (hl : 0 < l) (a : Occ l) (b : Bool) : ℕ :=
  if b = litSign hl a then N l+(clauseKey l (clauseOf a)).val else (occKey l a).val

noncomputable def equip {l : ℕ} (hl : 0 < l) : Row l → Fin 3 → ℕ
  | .inl (a,b) => ![labelZero hl a b, N l+(occKey l a).val,
      N l+(occKey l (if b then partner hl a else a)).val]
  | .inr d => ![N l+T l+d.val,d.val,d.val]

theorem equip_injective {l : ℕ} (hl : 0 < l) : Function.Injective (equip hl) := by
  intro r s eq
  have h1 := congrFun eq (1 : Fin 3)
  have h0 := congrFun eq (0 : Fin 3)
  rcases r with ⟨a,b⟩|d <;> rcases s with ⟨c,e⟩|j
  · change N l+(occKey l a).val = N l+(occKey l c).val at h1
    have ac : a = c := (occKey l).injective (Fin.ext (by omega))
    subst c
    change labelZero hl a b = labelZero hl a e at h0
    have aLt := (occKey l a).isLt
    have be : b = e := by
      cases hs : litSign hl a <;> cases b <;> cases e <;>
        simp [labelZero,hs] at h0 ⊢ <;> omega
    rw [be]
  · change N l+(occKey l a).val = j.val at h1
    have hj : j.val < 2*T l := j.isLt
    change 3*T l+(occKey l a).val = j.val at h1
    omega
  · change d.val = N l+(occKey l c).val at h1
    have hd : d.val < 2*T l := d.isLt
    change d.val = 3*T l+(occKey l c).val at h1
    omega
  · change d.val = j.val at h1
    rw [Fin.ext h1]

theorem equip_range {l : ℕ} (hl : 0 < l) (r : Row l) (i : Fin 3) :
    equip hl r i < N l+N l := by
  rcases r with ⟨a,b⟩|d
  · fin_cases i
    · change labelZero hl a b < _
      unfold labelZero
      have hO := (occKey l a).isLt
      have hC := (clauseKey l (clauseOf a)).isLt
      change _ < T l at hC
      split <;> simp only [N] at * <;> omega
    · change N l+(occKey l a).val < _
      have := (occKey l a).isLt
      omega
    · change N l+(occKey l (if b then partner hl a else a)).val < _
      have := (occKey l (if b then partner hl a else a)).isLt
      omega
  · have hd : d.val < 2*T l := d.isLt
    fin_cases i <;> simp [equip,N] <;> omega

noncomputable def fiber {l : ℕ} (hl : 0 < l) (i : Fin 3) (j : ℕ) : Finset (Row l) :=
  Finset.univ.filter (fun r => equip hl r i = j)

theorem mem_fiber {l : ℕ} (hl : 0 < l) (i : Fin 3) (j : ℕ) (r : Row l) :
    r ∈ fiber hl i j ↔ equip hl r i = j := by
  simp [fiber]

theorem finite_side {i : Fin 3} (hi : i ≠ 0) : i = 1 ∨ i = 2 := by
  fin_cases i <;> simp_all

theorem aux_labels {l j : ℕ} (lo : N l ≤ j) (hi : j < N l+N l) :
    ∃ a : Occ l, j = N l + (occKey l a).val := by
  let r : Fin (N l) := ⟨j-N l,by omega⟩
  refine ⟨(occKey l).symm r,?_⟩
  rw [Equiv.apply_symm_apply]
  change j = N l+(j-N l)
  omega

theorem zero_labels {l j : ℕ} (lo : N l ≤ j) (hi : j < N l+N l) :
    (∃ c : Clause l, j = N l+(clauseKey l c).val) ∨
      (∃ d : Fin (2*T l), j = N l+T l+d.val) := by
  by_cases h : j < N l+T l
  · let r : Fin (T l) := ⟨j-N l,by omega⟩
    refine Or.inl ⟨(clauseKey l).symm r,?_⟩
    rw [Equiv.apply_symm_apply]
    change j = N l+(j-N l)
    omega
  · let d : Fin (2*T l) := ⟨j-(N l+T l),by simp only [N] at *; omega⟩
    exact Or.inr ⟨d,by dsimp [d]; omega⟩

theorem fiber_one {l : ℕ} (hl : 0 < l) (a : Occ l) :
    fiber hl 1 (N l+(occKey l a).val) = {on a false,on a true} := by
  ext r
  simp only [mem_fiber,Finset.mem_insert,Finset.mem_singleton]
  rcases r with ⟨b,d⟩|p
  · change N l+(occKey l b).val = _ ↔ _
    constructor
    · intro h
      have e : b = a := (occKey l).injective (Fin.ext (by omega))
      subst b
      cases d <;> simp [on]
    · intro h
      rcases (by simpa [on] using h : (b=a ∧ d=false) ∨ (b=a ∧ d=true)) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
  · change p.val = _ ↔ _
    have hp : p.val < 2*T l := p.isLt
    simp [on,N]
    omega

theorem fiber_two {l : ℕ} (hl : 0 < l) (a : Occ l) :
    fiber hl 2 (N l+(occKey l a).val) = {on a false,on (partner hl a) true} := by
  ext r
  simp only [mem_fiber,Finset.mem_insert,Finset.mem_singleton]
  rcases r with ⟨b,d⟩|p
  · change N l+(occKey l (if d then partner hl b else b)).val = _ ↔ _
    constructor
    · intro h
      have e : (if d then partner hl b else b) = a := (occKey l).injective (Fin.ext (by omega))
      cases d
      · simp only [Bool.false_eq_true,ite_false] at e
        simp [on,e]
      · have be : b = partner hl a := by
          change partner hl b = a at e
          rw [← e,partner_twice]
        simp [on,be]
    · intro h
      rcases (by simpa [on] using h : (b=a ∧ d=false) ∨ (b=partner hl a ∧ d=true)) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rfl
      · simp [partner_twice]
  · change p.val = _ ↔ _
    have hp : p.val < 2*T l := p.isLt
    simp [on,N]
    omega

def atClause {l : ℕ} (c : Clause l) (i : Fin 3) : Occ l := (c.1,c.2,i)

def hitRow {l : ℕ} (hl : 0 < l) (c : Clause l) (i : Fin 3) : Row l :=
  on (atClause c i) (litSign hl (atClause c i))

theorem hitRow_inj {l : ℕ} (hl : 0 < l) (c : Clause l) : Function.Injective (hitRow hl c) := by
  intro i j h
  exact (by simpa [hitRow,on,atClause] using h : i = j ∧ _).1

theorem fiber_clause {l : ℕ} (hl : 0 < l) (c : Clause l) :
    fiber hl 0 (N l+(clauseKey l c).val) = Finset.univ.image (hitRow hl c) := by
  ext r
  simp only [mem_fiber,Finset.mem_image,Finset.mem_univ,true_and]
  rcases r with ⟨a,b⟩|d
  · change labelZero hl a b = _ ↔ _
    constructor
    · intro h
      unfold labelZero at h
      split at h
      · rename_i hb
        have ec : clauseOf a = c := (clauseKey l).injective (Fin.ext (by omega))
        obtain ⟨p,j,i⟩ := a
        have e : (p,j) = c := ec
        subst c
        exact ⟨i,by simp [hitRow,atClause,on,hb,clauseOf]⟩
      · have := (occKey l a).isLt
        omega
    · rintro ⟨i,hi⟩
      have e : atClause c i = a ∧ litSign hl (atClause c i) = b := by
        simpa [hitRow,on] using hi
      rw [←e.1,←e.2]
      simp [labelZero,atClause,clauseOf]
  · change N l+T l+d.val = _ ↔ _
    have hc : (clauseKey l c).val < T l := (clauseKey l c).isLt
    simp [hitRow,on]
    omega

theorem fiber_pad {l : ℕ} (hl : 0 < l) (d : Fin (2*T l)) :
    fiber hl 0 (N l+T l+d.val) = {pad d} := by
  ext r
  simp only [mem_fiber,Finset.mem_singleton]
  rcases r with ⟨a,b⟩|e
  · change labelZero hl a b = _ ↔ _
    have hO := (occKey l a).isLt
    have hC := (clauseKey l (clauseOf a)).isLt
    simp only [pad,Sum.inl_ne_inr,iff_false,labelZero]
    split <;> omega
  · change N l+T l+e.val = _ ↔ _
    simp only [pad,Sum.inr.injEq]
    exact ⟨fun h => Fin.ext (by omega),fun h => by rw [h]⟩

theorem fiber_port {l : ℕ} (hl : 0 < l) (a : Occ l) :
    fiber hl 0 (occKey l a).val = {on a (!(litSign hl a))} := by
  ext r
  simp only [mem_fiber,Finset.mem_singleton]
  have ha := (occKey l a).isLt
  rcases r with ⟨c,b⟩|d
  · change labelZero hl c b = _ ↔ _
    constructor
    · intro h
      unfold labelZero at h
      split at h
      · omega
      · rename_i hb
        have e : c = a := (occKey l).injective (Fin.ext h)
        subst c
        have be : b = !(litSign hl a) := by cases b <;> cases hs : litSign hl a <;> simp_all
        simp [on,be]
    · intro h
      have e : c = a ∧ b = !(litSign hl a) := by simpa [on] using h
      rw [e.1,e.2]
      cases hs : litSign hl a <;> simp [labelZero,hs]
  · change N l+T l+d.val = _ ↔ _
    simp [on]
    omega

theorem fiber_side_pad {l : ℕ} (hl : 0 < l) (i : Fin 3) (hi : i ≠ 0) (d : Fin (2*T l)) :
    fiber hl i d.val = {pad d} := by
  ext r
  simp only [mem_fiber,Finset.mem_singleton]
  rcases r with ⟨a,b⟩|e
  · have hd : d.val < 2*T l := d.isLt
    rcases finite_side hi with rfl|rfl <;> simp [equip,pad,N] <;> omega
  · rcases finite_side hi with rfl|rfl <;> simp [equip,pad,Fin.ext_iff]

theorem fiber_side_empty {l j : ℕ} (hl : 0 < l) (i : Fin 3) (hi : i ≠ 0)
    (lo : 2*T l ≤ j) (up : j < N l) : fiber hl i j = ∅ := by
  ext r
  simp only [mem_fiber,Finset.notMem_empty,iff_false]
  rcases r with ⟨a,b⟩|d
  · rcases finite_side hi with rfl|rfl <;> simp [equip] <;> omega
  · have hd : d.val < 2*T l := d.isLt
    rcases finite_side hi with rfl|rfl <;> simp [equip] <;> omega

theorem visible_card {l : ℕ} (hl : 0 < l) (i : Fin 3) (j : ℕ) (h : j < N l) :
    (fiber hl i j).card ≤ 1 := by
  by_cases hi : i = 0
  · subst i
    let a := (occKey l).symm ⟨j,h⟩
    have e : (occKey l a).val = j := by simp [a]
    rw [← e,fiber_port]
    simp
  · by_cases hj : j < 2*T l
    · have e := fiber_side_pad hl i hi ⟨j,hj⟩
      change fiber hl i j = _ at e
      simp [e]
    · simp [fiber_side_empty hl i hi (Nat.le_of_not_gt hj) h]

theorem aux_card {l : ℕ} (hl : 0 < l) (i : Fin 3) (j : ℕ) (lo : N l ≤ j) (hi : j < N l+N l) :
    (fiber hl i j).card = if i = 0 then (if j < N l+T l then 3 else 1) else 2 := by
  by_cases h0 : i = 0
  · subst i
    rcases zero_labels lo hi with ⟨c,rfl⟩|⟨d,rfl⟩
    · have h := Nat.add_lt_add_left (clauseKey l c).isLt (N l)
      simp [fiber_clause,Finset.card_image_of_injective _ (hitRow_inj hl c),h]
    · have h : ¬N l+T l+d.val < N l+T l := by omega
      simp [fiber_pad,h]
  · obtain ⟨a,rfl⟩ := aux_labels lo hi
    rcases finite_side h0 with rfl|rfl
    · simp [fiber_one,on]
    · simp [fiber_two,on]

noncomputable def Adj {l : ℕ} (hl : 0 < l) (r s : Row l) : Prop :=
  r ≠ s ∧ ∃ (i : Fin 3) (j : Fin (N l)), (fiber hl i (N l+j.val)).card = 2 ∧
    r ∈ fiber hl i (N l+j.val) ∧ s ∈ fiber hl i (N l+j.val)

def Hits {l : ℕ} (hl : 0 < l) (D : Finset (Row l)) : Prop :=
  ∀ c : Clause l, ∃ r ∈ D, ∃ u ∈ fiber hl 0 (N l+(clauseKey l c).val),
    Relation.ReflTransGen (Adj hl) r u

noncomputable def support {l : ℕ} (hl : 0 < l) : Row l → Finset (Clause l)
  | .inl (a,_) => {clauseOf a,clauseOf (partner hl a)}
  | .inr _ => ∅

theorem support_card {l : ℕ} (hl : 0 < l) (r : Row l) : (support hl r).card ≤ 2 := by
  rcases r with ⟨a,b⟩|d
  · simp only [support]
    exact (Finset.card_insert_le _ _).trans (by simp)
  · simp [support]

theorem adj_support {l : ℕ} {hl : 0 < l} {r s : Row l} (e : Adj hl r s) :
    support hl r = support hl s := by
  obtain ⟨_,i,j,h,hr,hs⟩ := e
  have lo : N l ≤ N l+j.val := by omega
  have up : N l+j.val < N l+N l := Nat.add_lt_add_left j.isLt _
  have hi : i ≠ 0 := by
    intro hz
    subst i
    rw [aux_card hl 0 _ lo up] at h
    split at h
    · split at h <;> omega
    · contradiction
  obtain ⟨a,e⟩ := aux_labels lo up
  rw [e] at hr hs
  rcases finite_side hi with hz|hz
  · rw [hz,fiber_one] at hr hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr hs
    rcases hr with rfl|rfl <;> rcases hs with rfl|rfl <;> rfl
  · rw [hz,fiber_two] at hr hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr hs
    rcases hr with rfl|rfl <;> rcases hs with rfl|rfl <;>
      simp [support,on,partner_twice,Finset.pair_comm]

theorem reach_support {l : ℕ} {hl : 0 < l} {r u : Row l} (h : Relation.ReflTransGen (Adj hl) r u) :
    support hl r = support hl u := by
  induction h with
  | refl => rfl
  | tail _ step ih => exact ih.trans (adj_support step)

theorem hitting_lower {l : ℕ} (hl : 0 < l) (D : Finset (Row l)) (h : Hits hl D) : T l ≤ 2*D.card := by
  classical
  have all : (D.biUnion (support hl)) = Finset.univ := by
    ext c
    simp only [Finset.mem_biUnion,Finset.mem_univ,iff_true]
    obtain ⟨r,hr,u,hu,reach⟩ := h c
    rw [fiber_clause] at hu
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    refine ⟨r,hr,?_⟩
    rw [reach_support reach]
    simp [hitRow,on,support,atClause,clauseOf]
  have hc := Finset.card_biUnion_le (s:=D) (t:=support hl)
  rw [all,Finset.card_univ,← Fintype.card_congr (clauseKey l).symm,Fintype.card_fin] at hc
  calc
    T l ≤ ∑ r ∈ D, (support hl r).card := hc
    _ ≤ ∑ _r ∈ D, 2 := Finset.sum_le_sum (fun r _ => support_card hl r)
    _ = 2*D.card := by simp [Nat.mul_comm]

theorem adj_on_one {l : ℕ} (hl : 0 < l) (a : Occ l) (b : Bool) :
    Adj hl (on a b) (on a (!b)) := by
  refine ⟨by cases b <;> simp [on],1,occKey l a,?_⟩
  rw [fiber_one]
  cases b <;> simp [on]

theorem adj_on_two {l : ℕ} (hl : 0 < l) (a : Occ l) :
    Adj hl (on a false) (on (partner hl a) true) := by
  refine ⟨by simp [on],2,occKey l a,?_⟩
  rw [fiber_two]
  simp [on]

theorem reach_from_false {l : ℕ} (hl : 0 < l) (a : Occ l) (b : Bool) :
    Relation.ReflTransGen (Adj hl) (on a false) (on a b) := by
  cases b
  · exact .refl
  · exact .single (adj_on_one hl a false)

theorem reach_partner_from_false {l : ℕ} (hl : 0 < l) (a : Occ l) (b : Bool) :
    Relation.ReflTransGen (Adj hl) (on a false) (on (partner hl a) b) := by
  have h := Relation.ReflTransGen.single (adj_on_two hl a)
  cases b
  · exact h.tail (adj_on_one hl (partner hl a) true)
  · exact h

theorem reach_touched {l : ℕ} (hl : 0 < l) (a : Occ l) (c : Clause l)
    (h : c = clauseOf a ∨ c = clauseOf (partner hl a)) :
    ∃ u ∈ fiber hl 0 (N l+(clauseKey l c).val),
      Relation.ReflTransGen (Adj hl) (on a false) u := by
  rcases h with rfl|rfl
  · obtain ⟨p,j,i⟩ := a
    refine ⟨on (p,j,i) (litSign hl (p,j,i)),?_,reach_from_false hl _ _⟩
    rw [fiber_clause]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  · refine ⟨on (partner hl a) (litSign hl (partner hl a)),?_,reach_partner_from_false hl _ _⟩
    rcases hpa : partner hl a with ⟨p,j,i⟩
    rw [fiber_clause]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

def pairedLink {l : ℕ} (x : Path l × Fin (l/2)) : Link l :=
  (x.1,⟨2*x.2.val,by have := x.2.isLt; omega⟩)

noncomputable def internalRep {l : ℕ} (x : Path l × Fin (l/2)) : Row l :=
  on (intOcc (pairedLink x) false) false

noncomputable def diagonalRep {l : ℕ} (hl : 0 < l) (x : Cell l) : Row l :=
  on (extOcc hl (x,x) false) false

noncomputable def hitsSet {l : ℕ} (hl : 0 < l) : Finset (Row l) :=
  (Finset.univ.image (internalRep (l:=l))) ∪
    (if l % 2 = 1 then Finset.univ.image (diagonalRep hl) else ∅)

theorem internal_membership {l : ℕ} (hl : 0 < l) (x : Path l × Fin (l/2)) :
    internalRep x ∈ hitsSet hl := by
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)

theorem diagonal_membership {l : ℕ} (hl : 0 < l) (x : Cell l) (h : l % 2 = 1) :
    diagonalRep hl x ∈ hitsSet hl := by
  apply Finset.mem_union_right
  rw [ite_eq_left h]
  exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩

theorem last_cell {l : ℕ} (hl : 0 < l) :
    cellSite hl (Fin.last (l+1)) = (⟨l-1,by omega⟩,2) := by
  have e : l+1 ≠ 0 := by omega
  simp [cellSite,e]

theorem hitsSet_hits {l : ℕ} (hl : 0 < l) : Hits hl (hitsSet hl) := by
  rintro ⟨p,j⟩
  have hj := j.isLt
  by_cases h : j.val < 2*(l/2)
  · let x : Path l × Fin (l/2) := (p,⟨j.val/2,by omega⟩)
    refine ⟨internalRep x,internal_membership hl x,?_⟩
    apply reach_touched
    have e : partner hl (intOcc (pairedLink x) false) = intOcc (pairedLink x) true :=
      partner_occurrence hl (.inr (pairedLink x)) false
    rw [e]
    by_cases hj2 : j.val % 2 = 0
    · left
      simp [clauseOf,intOcc,internalSite,pairedLink,x,Fin.ext_iff]
      omega
    · right
      simp [clauseOf,intOcc,internalSite,pairedLink,x,Fin.ext_iff]
      omega
  · have par : l % 2 = 1 := by omega
    have last : j.val = l-1 := by omega
    obtain ⟨b,p⟩ := p
    refine ⟨diagonalRep hl p,diagonal_membership hl p par,?_⟩
    apply reach_touched
    have e : partner hl (extOcc hl (p,p) false) = extOcc hl (p,p) true :=
      partner_occurrence hl (.inl (p,p)) false
    rw [e]
    cases b
    · left
      simp [clauseOf,extOcc,twist,last_cell,last,Fin.ext_iff]
    · right
      simp [clauseOf,extOcc,twist,last_cell,last,Fin.ext_iff]

theorem hitsSet_upper {l : ℕ} (hl : 0 < l) : 2*(hitsSet hl).card ≤ T l := by
  classical
  unfold hitsSet
  set X := Finset.univ.image (internalRep (l:=l)) with hX
  set Z := Finset.univ.image (diagonalRep hl) with hZ
  have boundX : X.card ≤ 2*(l+2)*(l/2) := by
    have h := Finset.card_image_le (f:=internalRep (l:=l)) (s:=Finset.univ)
    simpa [hX,Path,Cell] using h
  have boundZ : Z.card ≤ l+2 := by
    have h := Finset.card_image_le (f:=diagonalRep hl) (s:=Finset.univ)
    simpa [hZ,Cell] using h
  have hpart : 2*(l/2)+(l % 2) = l := by omega
  by_cases e : l % 2 = 1
  · rw [ite_eq_left e]
    have card := (Finset.card_union_le X Z).trans (Nat.add_le_add boundX boundZ)
    have bound := Nat.mul_le_mul_left 2 card
    rw [e] at hpart
    calc
      _ ≤ _ := bound
      _ = 2*(l+2)*(2*(l/2)+1) := by ring
      _ = T l := by rw [hpart]
  · rw [ite_eq_right e,Finset.union_empty]
    have bound := Nat.mul_le_mul_left 2 boundX
    have hzero : l % 2 = 0 := by omega
    rw [hzero, Nat.add_zero] at hpart
    calc
      _ ≤ _ := bound
      _ = 2*(l+2)*(2*(l/2)) := by ring
      _ = T l := by rw [hpart]

noncomputable def mark (P : Prop) : ℕ := @ite ℕ P (Classical.propDecidable P) 1 0

theorem card_filter_mark {U : Type} (A : Finset U) (P : U → Prop) :
    (@Finset.filter _ P (fun i => Classical.propDecidable _) A).card = ∑ i ∈ A, mark (P i) := by
  letI : DecidablePred P := fun i => Classical.propDecidable (P i)
  exact Finset.natCast_card_filter (R:=ℕ) P A

theorem single_inter_card {U : Type} [DecidableEq U] (A : Finset U) (x : U) :
    (A ∩ {x}).card = mark (x ∈ A) := by
  by_cases h : x ∈ A
  · have e : A ∩ {x} = {x} := by
      ext a
      simp only [Finset.mem_inter,Finset.mem_singleton]
      exact ⟨And.right,fun ha => ⟨ha ▸ h,ha⟩⟩
    simp [e,mark,h]
  · have e : A ∩ {x} = ∅ := by
      ext a
      simp only [Finset.mem_inter,Finset.mem_singleton,Finset.notMem_empty,iff_false]
      rintro ⟨ha,rfl⟩
      exact h ha
    simp [e,mark,h]

theorem pair_inter_card {U : Type} [DecidableEq U] (A : Finset U) {x y : U} (ne : x ≠ y) :
    (A ∩ {x,y}).card = mark (x ∈ A) + mark (y ∈ A) := by
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
  · have e : A ∩ {x,y} = {x,y} := by
      ext a
      simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
      exact ⟨And.right,fun h => ⟨h.elim (fun h => h ▸ hx) (fun h => h ▸ hy),h⟩⟩
    simp [e,mark,hx,hy,ne]
  · have e : A ∩ {x,y} = {x} := by
      ext a
      simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
      aesop
    simp [e,mark,hx,hy]
  · have e : A ∩ {x,y} = {y} := by
      ext a
      simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
      aesop
    simp [e,mark,hx,hy]
  · have e : A ∩ {x,y} = ∅ := by
      ext a
      simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty,iff_false]
      rintro ⟨_,h|h⟩ <;> subst a <;> contradiction
    simp [e,mark,hx,hy]

noncomputable def selectedLits {l : ℕ} (hl : 0 < l) (A : Finset (Row l)) (c : Clause l) : Finset (Fin 3) :=
  @Finset.filter _ (fun i => hitRow hl c i ∈ A) (fun i => Classical.propDecidable _) .univ

theorem clause_card {l : ℕ} (hl : 0 < l) (A : Finset (Row l)) (c : Clause l) :
    (A ∩ fiber hl 0 (N l+(clauseKey l c).val)).card = (selectedLits hl A c).card := by
  rw [fiber_clause]
  have eq : A ∩ Finset.univ.image (hitRow hl c) =
      (selectedLits hl A c).image (hitRow hl c) := by
    ext r
    simp only [selectedLits,Finset.mem_inter,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨hr,i,hi⟩
      exact ⟨i,hi ▸ hr,hi⟩
    · rintro ⟨i,hi,e⟩
      exact ⟨e ▸ hi,i,e⟩
  rw [eq,Finset.card_image_of_injective _ (hitRow_inj hl c)]

def Valid {l : ℕ} (hl : 0 < l) (A : Finset (Row l)) : Prop :=
  ∀ (i : Fin 3) (j : Fin (N l)), (A ∩ fiber hl i (N l+j.val)).card = 1

theorem valid_at {l j : ℕ} {hl : 0 < l} {A : Finset (Row l)} (h : Valid hl A)
    (i : Fin 3) (lo : N l ≤ j) (up : j < N l+N l) : (A ∩ fiber hl i j).card = 1 := by
  let id : Fin (N l) := ⟨j-N l,by omega⟩
  have e : N l+id.val = j := by change N l + (j-N l) = j; omega
  simpa only [e] using h i id

noncomputable def chosen {l : ℕ} (y : Occ l → Bool) : Finset (Row l) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (fun r => match r with
    | .inl (a,b) => b = y a
    | .inr _ => True)

@[simp] theorem chosen_on {l : ℕ} (y : Occ l → Bool) (a : Occ l) (b : Bool) :
    on a b ∈ chosen y ↔ b = y a := by simp [chosen,on]

@[simp] theorem chosen_pad {l : ℕ} (y : Occ l → Bool) (d : Fin (2*T l)) :
    pad d ∈ chosen y := by simp [chosen,pad]

def LitTrue {l : ℕ} (hl : 0 < l) (y : Occ l → Bool) (c : Clause l) (i : Fin 3) : Prop :=
  y (atClause c i) = litSign hl (atClause c i)

noncomputable def exactChoices {l : ℕ} (hl : 0 < l) (y : Occ l → Bool) (c : Clause l) : Finset (Fin 3) :=
  @Finset.filter _ (LitTrue hl y c) (fun i => Classical.propDecidable _) .univ

def Exact {l : ℕ} (hl : 0 < l) (y : Occ l → Bool) : Prop :=
  ∀ c, (exactChoices hl y c).card = 1

def Paired {l : ℕ} (hl : 0 < l) (y : Occ l → Bool) : Prop :=
  ∀ a, y (partner hl a) = y a

theorem chosen_clause_card {l : ℕ} (hl : 0 < l) (y : Occ l → Bool) (c : Clause l) :
    (chosen y ∩ fiber hl 0 (N l+(clauseKey l c).val)).card =
        (exactChoices hl y c).card := by
  rw [clause_card]
  apply congrArg Finset.card
  ext a
  simp only [selectedLits,exactChoices,Finset.mem_filter,Finset.mem_univ,true_and,hitRow,chosen_on,LitTrue]
  exact eq_comm

theorem chosen_valid {l : ℕ} (hl : 0 < l) (y : Occ l → Bool)
    (hy : Paired hl y) (he : Exact hl y) : Valid hl (chosen y) := by
  intro i j
  have lo : N l ≤ N l+j.val := by omega
  have hi : N l+j.val < N l+N l := Nat.add_lt_add_left j.isLt _
  by_cases h0 : i = 0
  · subst i
    rcases zero_labels lo hi with ⟨c,e⟩|⟨d,e⟩
    · rw [e,chosen_clause_card]
      exact he c
    · rw [e,fiber_pad,single_inter_card]
      simp [mark]
  · obtain ⟨a,e⟩ := aux_labels lo hi
    rw [e]
    rcases finite_side h0 with rfl|rfl
    · rw [fiber_one,pair_inter_card _ (by simp [on])]
      cases ey : y a <;> simp [mark,ey]
    · rw [fiber_two,pair_inter_card _ (by simp [on])]
      cases ey : y a <;> simp [mark,hy a,ey]

theorem recover_valid {l : ℕ} (hl : 0 < l) (A : Finset (Row l)) (h : Valid hl A) :
    ∃ y : Occ l → Bool, A = chosen y ∧ Paired hl y ∧ Exact hl y := by
  let y : Occ l → Bool := fun a => decide (on a true ∈ A)
  have one (a : Occ l) : mark (on a false ∈ A) + mark (on a true ∈ A) = 1 := by
    have e := h 1 (occKey l a)
    rwa [fiber_one,pair_inter_card _ (by simp [on])] at e
  have two (a : Occ l) : mark (on a false ∈ A) + mark (on (partner hl a) true ∈ A) = 1 := by
    have e := h 2 (occKey l a)
    rwa [fiber_two,pair_inter_card _ (by simp [on])] at e
  have pair : Paired hl y := by
    intro a
    have u := one a
    have v := two a
    by_cases ha : on a true ∈ A <;> by_cases hb : on (partner hl a) true ∈ A <;>
      simp_all [y,mark] <;> omega
  have eq : A = chosen y := by
    ext r
    rcases r with ⟨a,b⟩|d
    · change on a b ∈ A ↔ on a b ∈ chosen y
      rw [chosen_on]
      have e := one a
      cases b <;> by_cases hf : on a false ∈ A <;> by_cases ht : on a true ∈ A <;>
        simp_all [mark,y]
    · change pad d ∈ A ↔ pad d ∈ chosen y
      have lo : N l ≤ N l + T l + d.val := by omega
      have hd : d.val < 2*T l := d.isLt
      have hi : N l+T l+d.val < N l+N l := by simp only [N]; omega
      have e := valid_at h 0 lo hi
      rw [fiber_pad,single_inter_card] at e
      by_cases hp : pad d ∈ A <;> simp_all [mark]
  refine ⟨y,eq,pair,?_⟩
  intro c
  have e := valid_at h 0 (j:=N l+(clauseKey l c).val) (by omega)
    (by have hc : (clauseKey l c).val < T l := (clauseKey l c).isLt; simp only [N]; omega)
  rwa [eq,chosen_clause_card] at e

theorem middle_site {l : ℕ} (hl : 0 < l) (c : Fin l) :
    cellSite hl ⟨c.val+1,by have := c.isLt; omega⟩ = (c,1) := by
  have ne : c.val ≠ l := ne_of_lt c.isLt
  simp [cellSite,ne]

theorem first_site {l : ℕ} (hl : 0 < l) :
    cellSite hl 0 = (⟨0,hl⟩,0) := by simp [cellSite]

theorem input_site {l : ℕ} (c : Fin (l-1)) :
    internalSite (c,true) = (⟨c.val+1,by have := c.isLt; omega⟩,0) := by
  rfl

theorem output_site {l : ℕ} (c : Fin (l-1)) :
    internalSite (c,false) = (⟨c.val,by have := c.isLt; omega⟩,2) := by
  rfl

noncomputable def extFlags {l : ℕ} (hl : 0 < l) (y : Occ l → Bool) (p : Path l) (u : ℕ) : ℕ :=
  if h : u < l+2 then mark (y (p,cellSite hl ⟨u,h⟩) = true) else 0

theorem at_cell {l : ℕ} (hl : 0 < l) (y : Occ l → Bool) (p : Path l)
    (c : Fin l) (i : Fin 3) (u : Cell l) (h : cellSite hl u = (c,i)) :
    extFlags hl y p u.val = mark (LitTrue hl y (p,c) i) := by
  have e := cell_sign hl p u
  rw [h] at e
  simpa [extFlags,u.isLt,LitTrue,atClause,h,e]

theorem exact_sum {l : ℕ} (hl : 0 < l) (y : Occ l → Bool) (hex : Exact hl y)
    (c : Clause l) :
    mark (LitTrue hl y c 0) + mark (LitTrue hl y c 1) + mark (LitTrue hl y c 2) = 1 := by
  have h := hex c
  rw [exactChoices,card_filter_mark] at h
  simpa only [Fin.sum_univ_three] using h

theorem internal_bridge {l : ℕ} (hl : 0 < l) (y : Occ l → Bool) (hp : Paired hl y)
    (p : Path l) (e : Fin (l-1)) :
    mark (LitTrue hl y (p,⟨e.val+1,by have := e.isLt; omega⟩) 0) +
      mark (LitTrue hl y (p,⟨e.val,by have := e.isLt; omega⟩) 2) = 1 := by
  have hpair := hp (intOcc (p,e) false)
  have eq : partner hl (intOcc (p,e) false) = intOcc (p,e) true :=
    partner_occurrence hl (.inr (p,e)) false
  rw [eq] at hpair
  have h0 := internal_sign hl p e true
  have h2 := internal_sign hl p e false
  change litSign hl (intOcc (p,e) true) = _ at h0
  change litSign hl (intOcc (p,e) false) = _ at h2
  change mark (y (intOcc (p,e) true) = litSign hl (intOcc (p,e) true)) +
    mark (y (intOcc (p,e) false) = litSign hl (intOcc (p,e) false)) = 1
  rw [hpair,h0,h2]
  cases y (intOcc (p,e) false) <;> simp [mark]

theorem inbound_prefix {l : ℕ} (hl : 0 < l) (y : Occ l → Bool) (hp : Paired hl y)
    (he : Exact hl y) (p : Path l) (c : Nat) (hc : c < l) :
    (∑ i ∈ Finset.range (c+1), extFlags hl y p i) =
      mark (LitTrue hl y (p,⟨c,hc⟩) 0) := by
  induction c with
  | zero =>
    have eq := at_cell hl y p ⟨0,hl⟩ 0 0 (first_site hl)
    simpa using eq
  | succ c ih =>
    have hprev : c < l := by omega
    rw [Finset.sum_range_succ,ih hprev]
    have prev := exact_sum hl y he (p,⟨c,hprev⟩)
    have bridge := internal_bridge hl y hp p ⟨c,by omega⟩
    have middle := at_cell hl y p ⟨c,hprev⟩ 1 ⟨c+1,by omega⟩ (middle_site hl ⟨c,hprev⟩)
    change extFlags hl y p (c+1) = _ at middle
    rw [middle]
    change mark (LitTrue hl y (p,⟨c+1,hc⟩) 0) +
      mark (LitTrue hl y (p,⟨c,hprev⟩) 2) = 1 at bridge
    omega

theorem cell_sum {l : ℕ} (hl : 0 < l) (y : Occ l → Bool) (hp : Paired hl y)
    (he : Exact hl y) (p : Path l) :
    (∑ i ∈ Finset.range (l+2), extFlags hl y p i) = 1 := by
  let c : Fin l := ⟨l-1,by omega⟩
  have h0 := inbound_prefix hl y hp he p c.val c.isLt
  have h1 := at_cell hl y p c 1 ⟨c.val+1,by have := c.isLt; omega⟩ (middle_site hl c)
  have h2 := at_cell hl y p c 2 (Fin.last (l+1)) (last_cell hl)
  have ec : c.val + 1 = l := by change l-1+1=l; omega
  have h1' : extFlags hl y p l = mark (LitTrue hl y (p,c) 1) := by
    change extFlags hl y p (c.val+1) = _ at h1
    simpa only [ec] using h1
  have h2' : extFlags hl y p (l+1) = mark (LitTrue hl y (p,c) 2) := h2
  rw [Finset.sum_range_succ,Finset.sum_range_succ,h1',h2']
  rw [ec] at h0
  rw [h0]
  exact exact_sum hl y he (p,c)

theorem cell_unique {l : ℕ} (hl : 0 < l) (y : Occ l → Bool) (hp : Paired hl y)
    (he : Exact hl y) (p : Path l) :
    ∃! i : Cell l, y (p,cellSite hl i) = true := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  have h := cell_sum hl y hp he p
  have eq : (Finset.univ.filter (fun i : Cell l => y (p,cellSite hl i) = true)).card = 1 := by
    rw [card_filter_mark]
    have hfin : ∑ i : Cell l, extFlags hl y p i.val = 1 := by
      rw [Fin.sum_univ_eq_sum_range]
      exact h
    simpa [extFlags,Fin.isLt] using hfin
  simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using
    Finset.card_eq_one_iff_existsUnique.mp eq

noncomputable def permPos {l : ℕ} (π : Equiv.Perm (Cell l)) (p : Path l) : Cell l :=
  twist p.2 (if p.1 then π.symm p.2 else π p.2)

noncomputable def wireValue {l : ℕ} (π : Equiv.Perm (Cell l)) : Wire l → Bool
  | .inl (x,y) => decide (π x = y)
  | .inr (p,e) => decide (e.val+1 < (permPos π p).val)

noncomputable def permBits {l : ℕ} (hl : 0 < l) (π : Equiv.Perm (Cell l)) (a : Occ l) : Bool :=
  wireValue π (wireOf hl a).1

theorem bits_occurrence {l : ℕ} (hl : 0 < l) (π : Equiv.Perm (Cell l)) (w : Wire l) (b : Bool) :
    permBits hl π (occurrence hl (w,b)) = wireValue π w := by
  simp [permBits,occurrence_left]

theorem bits_paired {l : ℕ} (hl : 0 < l) (π : Equiv.Perm (Cell l)) : Paired hl (permBits hl π) := by
  intro a
  obtain ⟨⟨w,b⟩,rfl⟩ := (occurrenceEquiv hl).surjective a
  change permBits hl π (partner hl (occurrence hl (w,b))) = permBits hl π (occurrence hl (w,b))
  rw [partner_occurrence,bits_occurrence,bits_occurrence]

theorem twist_iff {l : ℕ} (x a b : Cell l) : twist x a = b ↔ a = twist x b := by
  simpa [twist] using ((twist x).eq_symm_apply (x:=b) (y:=a)).symm

theorem bits_ext_pos {l : ℕ} (hl : 0 < l) (π : Equiv.Perm (Cell l)) (p : Path l) (i : Cell l) :
    permBits hl π (p,cellSite hl i) = true ↔ i = permPos π p := by
  rcases p with ⟨b,x⟩
  cases b
  · simp only [permBits,wireOf,decode_cell,Bool.false_eq_true,ite_false,wireValue,decide_eq_true_eq,permPos]
    exact eq_comm.trans (twist_iff x i (π x))
  · simp only [permBits,wireOf,decode_cell,Bool.true_eq,ite_true,wireValue,decide_eq_true_eq,permPos]
    rw [← π.eq_symm_apply,twist_iff]

theorem bits_int {l : ℕ} (hl : 0 < l) (π : Equiv.Perm (Cell l)) (p : Path l) (e : Fin (l-1)) (b : Bool) :
    permBits hl π (p,internalSite (e,b)) = decide (e.val+1 < (permPos π p).val) :=
  bits_occurrence hl π (.inr (p,e)) b

theorem perm_lit_middle {l : ℕ} (hl : 0 < l) (π : Equiv.Perm (Cell l)) (p : Path l) (c : Fin l) :
    LitTrue hl (permBits hl π) (p,c) 1 ↔ (permPos π p).val = c.val+1 := by
  let i : Cell l := ⟨c.val+1,by have := c.isLt; omega⟩
  have h := bits_ext_pos hl π p i
  have s := cell_sign hl p i
  have e : cellSite hl i = (c,1) := middle_site hl c
  rw [e] at h s
  change permBits hl π (p,c,1) = litSign hl (p,c,1) ↔ _
  rw [s,h]
  exact ⟨fun e => (congrArg Fin.val e).symm,fun e => Fin.ext e.symm⟩

theorem perm_lit_input {l : ℕ} (hl : 0 < l) (π : Equiv.Perm (Cell l)) (p : Path l) (c : Fin l) :
    LitTrue hl (permBits hl π) (p,c) 0 ↔ (permPos π p).val ≤ c.val := by
  by_cases hc : c.val = 0
  · have ec : c = ⟨0,hl⟩ := Fin.ext hc
    subst c
    have h := bits_ext_pos hl π p 0
    have s := cell_sign hl p 0
    rw [first_site hl] at h s
    change permBits hl π (p,⟨0,hl⟩,0) = litSign hl (p,⟨0,hl⟩,0) ↔ _
    rw [s,h]
    simp [Fin.ext_iff,eq_comm]
  · let e : Fin (l-1) := ⟨c.val-1,by have := c.isLt; omega⟩
    have es : internalSite (e,true) = (c,0) := by
      rw [input_site]
      apply Prod.ext
      · apply Fin.ext
        change c.val-1+1 = c.val
        omega
      · rfl
    have h := bits_int hl π p e true
    have s := internal_sign hl p e true
    rw [es] at h s
    change litSign hl (p,c,0) = false at s
    have ec : e.val+1 = c.val := by change c.val-1+1 = c.val; omega
    simp [LitTrue,atClause,h,s,ec]

theorem perm_lit_output {l : ℕ} (hl : 0 < l) (π : Equiv.Perm (Cell l)) (p : Path l) (c : Fin l) :
    LitTrue hl (permBits hl π) (p,c) 2 ↔ c.val+1 < (permPos π p).val := by
  have hc := c.isLt
  by_cases he : c.val+1 = l
  · have ec : c = ⟨l-1,by omega⟩ := Fin.ext (by change c.val=l-1; omega)
    have e : cellSite hl (Fin.last (l+1)) = (c,2) := by rw [last_cell hl,ec]
    have h := bits_ext_pos hl π p (Fin.last (l+1))
    have s := cell_sign hl p (Fin.last (l+1))
    rw [e] at h s
    have inside := (permPos π p).isLt
    simp only [LitTrue,atClause,s,h,Fin.ext_iff,Fin.val_last,he]
    omega
  · let e : Fin (l-1) := ⟨c.val,by omega⟩
    have es : internalSite (e,false) = (c,2) := rfl
    have h := bits_int hl π p e false
    have s := internal_sign hl p e false
    rw [es] at h s
    change litSign hl (p,c,2) = true at s
    simp [LitTrue,atClause,h,s,e]

theorem bits_exact {l : ℕ} (hl : 0 < l) (π : Equiv.Perm (Cell l)) : Exact hl (permBits hl π) := by
  intro ⟨p,c⟩
  change (exactChoices hl (permBits hl π) (p,c)).card = 1
  rw [exactChoices,card_filter_mark,Fin.sum_univ_three]
  let z := (permPos π p).val
  have h0 := perm_lit_input hl π p c
  have h1 := perm_lit_middle hl π p c
  have h2 := perm_lit_output hl π p c
  rcases lt_trichotomy z (c.val+1) with h|h|h
  · have e0 := h0.mpr (by omega)
    have e1 : ¬LitTrue hl (permBits hl π) (p,c) 1 := fun e => by have := h1.mp e; omega
    have e2 : ¬LitTrue hl (permBits hl π) (p,c) 2 := fun e => by have := h2.mp e; omega
    simp [mark,e0,e1,e2]
  · have e0 : ¬LitTrue hl (permBits hl π) (p,c) 0 := fun e => by have := h0.mp e; omega
    have e1 := h1.mpr h
    have e2 : ¬LitTrue hl (permBits hl π) (p,c) 2 := fun e => by have := h2.mp e; omega
    simp [mark,e0,e1,e2]
  · have e0 : ¬LitTrue hl (permBits hl π) (p,c) 0 := fun e => by have := h0.mp e; omega
    have e1 : ¬LitTrue hl (permBits hl π) (p,c) 1 := fun e => by have := h1.mp e; omega
    have e2 := h2.mpr h
    simp [mark,e0,e1,e2]

theorem extOcc_row {l : ℕ} (hl : 0 < l) (x i : Cell l) :
    extOcc hl (x,twist x i) false = ((false,x),cellSite hl i) := by
  simp [extOcc,twist]

theorem extOcc_col {l : ℕ} (hl : 0 < l) (x i : Cell l) :
    extOcc hl (twist x i,x) true = ((true,x),cellSite hl i) := by
  simp [extOcc,twist]

theorem paired_ext {l : ℕ} (hl : 0 < l) {y : Occ l → Bool} (hp : Paired hl y) (x z : Cell l) :
    y (extOcc hl (x,z) true) = y (extOcc hl (x,z) false) := by
  have e : partner hl (extOcc hl (x,z) false) = extOcc hl (x,z) true :=
    partner_occurrence hl (.inl (x,z)) false
  rw [← e]
  exact hp _

theorem exterior_eq_of_perm {l : ℕ} (hl : 0 < l) (y : Occ l → Bool) (hp : Paired hl y)
    (π : Equiv.Perm (Cell l)) (hm : ∀ x z, y (extOcc hl (x,z) false) = true ↔ π x = z) :
    ∀ p i, y (p,cellSite hl i) = permBits hl π (p,cellSite hl i) := by
  rintro ⟨b,x⟩ i
  cases b
  · rw [← extOcc_row hl x i]
    have h := hm x (twist x i)
    have e : permBits hl π (extOcc hl (x,twist x i) false) = decide (π x = twist x i) :=
      bits_occurrence hl π (.inl (x,twist x i)) false
    rw [e]
    cases hy : y (extOcc hl (x,twist x i) false) <;> simp_all
  · rw [← extOcc_col hl x i,paired_ext hl hp]
    have h := hm (twist x i) x
    have e : permBits hl π (extOcc hl (twist x i,x) true) = decide (π (twist x i) = x) :=
      bits_occurrence hl π (.inl (twist x i,x)) true
    rw [e]
    cases hy : y (extOcc hl (twist x i,x) false) <;> simp_all

theorem bits_determined {l : ℕ} (hl : 0 < l) {y z : Occ l → Bool}
    (py : Paired hl y) (pz : Paired hl z) (ey : Exact hl y) (ez : Exact hl z)
    (ext : ∀ p i, y (p,cellSite hl i) = z (p,cellSite hl i)) : y = z := by
  have he : extFlags hl y = extFlags hl z := by
    funext p i
    by_cases h : i < l+2 <;> simp [extFlags,h,ext]
  have past (p : Path l) (b : Fin (l-1)) :
      y (intOcc (p,b) true) = z (intOcc (p,b) true) := by
    have hy := inbound_prefix hl y py ey p (b.val+1) (by have := b.isLt; omega)
    have hz := inbound_prefix hl z pz ez p (b.val+1) (by have := b.isLt; omega)
    rw [he] at hy
    have h := hy.symm.trans hz
    have s : litSign hl (intOcc (p,b) true) = false := internal_sign hl p b true
    change mark (y (intOcc (p,b) true) = litSign hl (intOcc (p,b) true)) =
      mark (z (intOcc (p,b) true) = litSign hl (intOcc (p,b) true)) at h
    rw [s] at h
    cases h₁ : y (intOcc (p,b) true) <;> cases h₂ : z (intOcc (p,b) true) <;> simp_all [mark]
  funext a
  obtain ⟨p,s⟩ := a
  have hs := encode_decode_site hl s
  cases e : decodeSite hl s with
  | inl i =>
    rw [e] at hs
    change cellSite hl i = s at hs
    rw [← hs]
    exact ext p i
  | inr w =>
    obtain ⟨d,b⟩ := w
    rw [e] at hs
    change internalSite (d,b) = s at hs
    rw [← hs]
    cases b
    · change y (intOcc (p,d) false) = z (intOcc (p,d) false)
      have e : partner hl (intOcc (p,d) false) = intOcc (p,d) true :=
        partner_occurrence hl (.inr (p,d)) false
      have hY := py (intOcc (p,d) false)
      have hZ := pz (intOcc (p,d) false)
      rw [e] at hY hZ
      exact hY.symm.trans ((past p d).trans hZ)
    · exact past p d

theorem matrix_row {l : ℕ} (hl : 0 < l) (y : Occ l → Bool)
    (hp : Paired hl y) (he : Exact hl y) (x : Cell l) :
    ∃! z, y (extOcc hl (x,z) false) = true := by
  obtain ⟨i,hi,uniq⟩ := cell_unique hl y hp he (false,x)
  refine ⟨twist x i,by simpa [extOcc_row] using hi,?_⟩
  intro z hz
  have e : twist x z = i := uniq (twist x z) hz
  exact (twist_iff x z i).mp e

theorem matrix_col {l : ℕ} (hl : 0 < l) (y : Occ l → Bool)
    (hp : Paired hl y) (he : Exact hl y) (x : Cell l) :
    ∃! z, y (extOcc hl (z,x) false) = true := by
  obtain ⟨i,hi,uniq⟩ := cell_unique hl y hp he (true,x)
  refine ⟨twist x i,?_ ,?_⟩
  · change y (extOcc hl (twist x i,x) false) = true
    rw [← paired_ext hl hp,extOcc_col]
    exact hi
  · intro z hz
    change y (extOcc hl (z,x) false) = true at hz
    rw [← paired_ext hl hp] at hz
    have e : twist x z = i := uniq (twist x z) hz
    exact (twist_iff x z i).mp e

theorem matrix_perm {U : Type} (M : U → U → Prop) (u : ∀ x, ∃! z, M x z)
    (v : ∀ z, ∃! x, M x z) : ∃ π : Equiv.Perm U, ∀ x z, M x z ↔ π x = z := by
  classical
  have wit (x : U) : ∃ z, M x z := (u x).exists
  let f : U → U := fun x => (wit x).choose
  have hf (x : U) : M x (f x) := (wit x).choose_spec
  have bh : Function.Bijective f := by
    constructor
    · intro a b e
      have ha := hf a
      have hb := hf b
      rw [e] at ha
      exact (v (f b)).unique ha hb
    · intro z
      obtain ⟨a,ha,_⟩ := v z
      exact ⟨a,(u a).unique (hf a) ha⟩
  refine ⟨Equiv.ofBijective f bh,?_⟩
  intro x z
  change M x z ↔ f x = z
  exact ⟨fun hz => (u x).unique (hf x) hz,fun e => e ▸ hf x⟩

theorem all_valid {l : ℕ} (hl : 0 < l) (A : Finset (Row l)) :
    Valid hl A ↔ ∃ π : Equiv.Perm (Cell l), chosen (permBits hl π) = A := by
  constructor
  · intro h
    obtain ⟨y,eq,hp,he⟩ := recover_valid hl A h
    obtain ⟨π,hm⟩ := matrix_perm (fun x z => y (extOcc hl (x,z) false) = true)
      (matrix_row hl y hp he) (matrix_col hl y hp he)
    have eb := bits_determined hl hp (bits_paired hl π) he (bits_exact hl π)
      (exterior_eq_of_perm hl y hp π hm)
    exact ⟨π,(eq.trans (congrArg chosen eb)).symm⟩
  · rintro ⟨π,rfl⟩
    exact chosen_valid hl _ (bits_paired hl π) (bits_exact hl π)

noncomputable def liftRows {l : ℕ} (hl : 0 < l) : Equiv.Perm (Cell l) ↪ Finset (Row l) where
  toFun := fun π => chosen (permBits hl π)
  inj' := by
    intro π σ e
    change chosen (permBits hl π) = chosen (permBits hl σ) at e
    apply Equiv.ext
    intro x
    have h : on (extOcc hl (x,π x) false) true ∈ chosen (permBits hl π) := by
      rw [chosen_on]
      symm
      exact (bits_occurrence hl π (.inl (x,π x)) false).trans (by simp [wireValue])
    rw [e,chosen_on] at h
    have hσ := bits_occurrence hl σ (.inl (x,π x)) false
    change permBits hl σ (extOcc hl (x,π x) false) = _ at hσ
    rw [hσ] at h
    simpa [wireValue,eq_comm] using h

noncomputable def portOcc {l : ℕ} (hl : 0 < l) : (Cell l × Cell l) ↪ Occ l where
  toFun := fun z => extOcc hl z false
  inj' := by
    intro a b h
    have e : (Sum.inl a,false) = (Sum.inl b,false) := (occurrenceEquiv hl).injective h
    simpa using e

theorem port_read {l : ℕ} (hl : 0 < l) (π : Equiv.Perm (Cell l)) (x y : Cell l) :
    liftRows hl π ∩ fiber hl 0 (occKey l (portOcc hl (x,y))).val = ∅ ↔ π x = y := by
  let o := extOcc hl (x,y) false
  have hsig : litSign hl o = true := cell_sign hl (false,x) (twist x y)
  have hbit : permBits hl π o = decide (π x = y) := bits_occurrence hl π (.inl (x,y)) false
  change chosen (permBits hl π) ∩ fiber hl 0 (occKey l o).val = ∅ ↔ _
  rw [fiber_port,hsig,Finset.eq_empty_iff_forall_notMem]
  by_cases e : π x = y <;> simp [chosen_on,hbit,e,Finset.mem_singleton]

noncomputable def numbered {l : ℕ} (hl : 0 < l) (r : Fin (8*T l)) (i : Fin 3) : Fin (N l+N l) :=
  ⟨equip hl ((rowKey l).symm r) i,equip_range hl _ _⟩

theorem numbered_inj {l : ℕ} (hl : 0 < l) : Function.Injective (numbered hl) := by
  intro r s h
  apply (rowKey l).symm.injective
  apply equip_injective hl
  funext i
  exact congrArg Fin.val (congrFun h i)

noncomputable def encodeRows {l : ℕ} (A : Finset (Row l)) : Finset (Fin (8*T l)) :=
  A.map (rowKey l).toEmbedding

theorem encode_surjective {l : ℕ} : Function.Surjective (encodeRows (l:=l)) := by
  intro A
  refine ⟨A.map (rowKey l).symm.toEmbedding,?_⟩
  ext x
  simp [encodeRows,Finset.mem_map]

theorem encode_injective {l : ℕ} : Function.Injective (encodeRows (l:=l)) :=
  Finset.map_injective (rowKey l).toEmbedding

theorem encode_card {l : ℕ} (A : Finset (Row l)) : (encodeRows A).card = A.card :=
  Finset.card_map _

@[simp] theorem mem_encode {l : ℕ} (r : Row l) (A : Finset (Row l)) :
    rowKey l r ∈ encodeRows A ↔ r ∈ A := by
  simp [encodeRows,Finset.mem_map]

noncomputable def numFiber {l : ℕ} (hl : 0 < l) (i : Fin 3) (j : ℕ) : Finset (Fin (8*T l)) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (fun r => (numbered hl r i).val = j)

theorem numFiber_eq {l : ℕ} (hl : 0 < l) (i : Fin 3) (j : ℕ) :
    numFiber hl i j = encodeRows (fiber hl i j) := by
  ext r
  obtain ⟨r,rfl⟩ := (rowKey l).surjective r
  rw [mem_encode,mem_fiber]
  have eq := @Finset.mem_filter (Fin (8*T l)) (fun v => (numbered hl v i).val = j)
    (fun v => Classical.propDecidable _) Finset.univ (rowKey l r)
  exact eq.trans (by simp [numbered])

theorem encode_inter {l : ℕ} (A B : Finset (Row l)) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable;
      encodeRows A ∩ encodeRows B) = encodeRows (A ∩ B) := by
  ext r
  obtain ⟨r,rfl⟩ := (rowKey l).surjective r
  simp only [Finset.mem_inter,mem_encode]

theorem encode_inter_card {l : ℕ} (A B : Finset (Row l)) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable;
      (encodeRows A ∩ encodeRows B).card) = (A ∩ B).card := by
  have h := congrArg Finset.card (encode_inter A B)
  exact h.trans (encode_card _)

def NumValid {l : ℕ} (hl : 0 < l) (A : Finset (Fin (8*T l))) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ (i : Fin 3) (j : Fin (N l)), (A ∩ numFiber hl i (N l+j.val)).card = 1

def NumAdj {l : ℕ} (hl : 0 < l) (r s : Fin (8*T l)) : Prop :=
  r ≠ s ∧ ∃ (i : Fin 3) (j : Fin (N l)), (numFiber hl i (N l+j.val)).card = 2 ∧
    r ∈ numFiber hl i (N l+j.val) ∧ s ∈ numFiber hl i (N l+j.val)

def NumHits {l : ℕ} (hl : 0 < l) (D : Finset (Fin (8*T l))) : Prop :=
  ∀ j : Fin (T l), ∃ r ∈ D, ∃ u ∈ numFiber hl 0 (N l+j.val),
    Relation.ReflTransGen (NumAdj hl) r u

theorem numValid_iff {l : ℕ} (hl : 0 < l) (A : Finset (Row l)) :
    NumValid hl (encodeRows A) ↔ Valid hl A := by
  unfold NumValid Valid
  simp only [numFiber_eq,encode_inter_card]

theorem numAdj_iff {l : ℕ} (hl : 0 < l) (r s : Row l) :
    NumAdj hl (rowKey l r) (rowKey l s) ↔ Adj hl r s := by
  simp [NumAdj,Adj,numFiber_eq,encode_card,mem_encode]

theorem numReach_iff {l : ℕ} (hl : 0 < l) (r s : Row l) :
    Relation.ReflTransGen (NumAdj hl) (rowKey l r) (rowKey l s) ↔
    Relation.ReflTransGen (Adj hl) r s := by
  constructor
  · intro h
    have drive {x y : Fin (8*T l)} (step : NumAdj hl x y) :
        Adj hl ((rowKey l).symm x) ((rowKey l).symm y) := by
      apply (numAdj_iff hl _ _).1
      simpa using step
    have hr := Relation.ReflTransGen.lift (rowKey l).symm (fun _ _ => drive) _ _ h
    simpa only [Function.onFun,Equiv.symm_apply_apply] using hr
  · intro h
    exact Relation.ReflTransGen.lift (rowKey l)
      (fun a b => (numAdj_iff hl a b).2) r s h

theorem numHits_iff {l : ℕ} (hl : 0 < l) (D : Finset (Row l)) :
    NumHits hl (encodeRows D) ↔ Hits hl D := by
  constructor
  · intro h c
    obtain ⟨r,hr,u,hu,hh⟩ := h (clauseKey l c)
    obtain ⟨r,rfl⟩ := (rowKey l).surjective r
    obtain ⟨u,rfl⟩ := (rowKey l).surjective u
    rw [mem_encode] at hr
    rw [numFiber_eq,mem_encode] at hu
    exact ⟨r,hr,u,hu,(numReach_iff hl _ _).1 hh⟩
  · intro h j
    obtain ⟨c,rfl⟩ := (clauseKey l).surjective j
    obtain ⟨r,hr,u,hu,hh⟩ := h c
    refine ⟨rowKey l r,(mem_encode r D).2 hr,rowKey l u,?_,(numReach_iff hl _ _).2 hh⟩
    rwa [numFiber_eq,mem_encode]

noncomputable def numberedLift {l : ℕ} (hl : 0 < l) : Equiv.Perm (Cell l) ↪ Finset (Fin (8*T l)) :=
  (liftRows hl).trans ⟨encodeRows,encode_injective⟩

theorem numbered_valid {l : ℕ} (hl : 0 < l) (A : Finset (Fin (8*T l))) :
    NumValid hl A ↔ ∃ π, numberedLift hl π = A := by
  obtain ⟨A,rfl⟩ := encode_surjective A
  rw [numValid_iff,all_valid]
  constructor
  · rintro ⟨π,h⟩
    exact ⟨π,congrArg encodeRows h⟩
  · rintro ⟨π,h⟩
    exact ⟨π,encode_injective h⟩

theorem numbered_port {l : ℕ} (hl : 0 < l) (π : Equiv.Perm (Cell l)) (x y : Cell l) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable;
      numberedLift hl π ∩ numFiber hl 0 (occKey l (portOcc hl (x,y))).val = ∅ ↔ π x = y) := by
  have e : numberedLift hl π = encodeRows (liftRows hl π) := rfl
  rw [numFiber_eq,e,encode_inter]
  exact Finset.map_eq_empty.trans (port_read hl π x y)

end PEqualNP.Outside.L_meta_61153
open PEqualNP.Outside.L_meta_61153 in
theorem PEqualNP.Outside.L_meta_61153 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k : Nat, 3 ≤ k →
  let t := 2*k*(k-2)
  let n := 3*t
  let m := 8*t
  let I := Fin k
  ∃ (E : Fin m → Fin 3 → Fin (n+n)) (port : (I × I) ↪ Fin n),
    Function.Injective E ∧
    let fiber := fun (i : Fin 3) (j : Nat) => Finset.univ.filter (fun r : Fin m => (E r i).val = j)
    let valid := fun (S : Finset (Fin m)) => ∀ (i : Fin 3) (j : Fin n),
      (S ∩ fiber i (n+j.val)).card = 1
    let adj := fun (u w : Fin m) => u ≠ w ∧ ∃ (i : Fin 3) (j : Fin n),
      (fiber i (n+j.val)).card = 2 ∧ u ∈ fiber i (n+j.val) ∧ w ∈ fiber i (n+j.val)
    let hits := fun (D : Finset (Fin m)) => ∀ j : Fin t, ∃ r ∈ D,
      ∃ u ∈ fiber 0 (n+j.val), Relation.ReflTransGen adj r u
    (∀ i j, j < n → (fiber i j).card ≤ 1) ∧
    (∀ (i : Fin 3) (j : Fin n), (fiber i (n+j.val)).card =
      if i = 0 then (if j.val < t then 3 else 1) else 2) ∧
    (∀ D, hits D → t ≤ 2*D.card) ∧
    (∃ D, hits D ∧ 2*D.card = t) ∧
    ∃ lift : Equiv.Perm I ↪ Finset (Fin m),
      (∀ S, valid S ↔ ∃ π, lift π = S) ∧
      ∀ (π : Equiv.Perm I) (x y : I),
        ((lift π ∩ fiber 0 (port (x,y)).val) = ∅ ↔ π x = y)) := by
  intro k hk
  obtain ⟨l,rfl⟩ : ∃ l, k = l+2 := ⟨k-2,by omega⟩
  have hl : 0 < l := by omega
  let port : (Cell l × Cell l) ↪ Fin (N l) := (portOcc hl).trans (occKey l).toEmbedding
  refine ⟨numbered hl,port,numbered_inj hl,?_,?_,?_,?_,?_⟩
  · intro i j hj
    change (numFiber hl i j).card ≤ 1
    rw [numFiber_eq,encode_card]
    exact visible_card hl i j hj
  · intro i j
    change (numFiber hl i (N l+j.val)).card = _
    rw [numFiber_eq,encode_card]
    have h := aux_card hl i (N l+j.val) (by omega) (Nat.add_lt_add_left j.isLt _)
    have cut : N l+j.val < N l+T l ↔ j.val < T l := by omega
    by_cases hi : i = 0 <;> by_cases hj : j.val < T l <;> simp_all
  · intro D h
    change NumHits hl D at h
    obtain ⟨A,rfl⟩ := encode_surjective D
    rw [encode_card]
    exact hitting_lower hl A ((numHits_iff hl A).1 h)
  · refine ⟨encodeRows (hitsSet hl),?_,?_⟩
    · exact (numHits_iff hl _).2 (hitsSet_hits hl)
    · rw [encode_card]
      exact (hitsSet_upper hl).antisymm (hitting_lower hl _ (hitsSet_hits hl))
  · refine ⟨numberedLift hl,numbered_valid hl,?_⟩
    exact numbered_port hl
