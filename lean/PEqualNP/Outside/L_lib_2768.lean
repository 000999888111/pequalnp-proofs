import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2768_aux

-- Each word has one chain of even-height nodes. A mismatch permits a unit-height
-- intermediate node, so this chain can change from height zero to two or back.
namespace K2768
abbrev Word (r : ℕ) := Fin r → Bool
abbrev Terminal (r : ℕ) := Word r × Bool
inductive Node (r : ℕ)
  | s | one
  | hub (j : Fin r) (flip : Bool)
  | line (w : Word r) (i : Fin (r+1))
  | mid (w : Word r) (j : Fin r)
  | last (w : Word r)
  deriving DecidableEq, Fintype
inductive Edge (r : ℕ)
  | anchor
  | axes (j : Fin r)
  | lineWire (w : Word r) (i : Fin (r+1))
  | midWire (w : Word r) (j : Fin r)
  | left (w : Word r) (j : Fin r)
  | right (w : Word r) (j : Fin r)
  | lastWire (w : Word r)
  deriving DecidableEq, Fintype
variable {r : ℕ}
def ends : Edge r → Node r × Node r
  | .anchor => (.s,.one)
  | .axes j => (.hub j false,.hub j true)
  | .lineWire w i => (.one,.line w i)
  | .midWire w j => (.hub j (!(w j)),.mid w j)
  | .left w j => (.line w j.castSucc,.mid w j)
  | .right w j => (.mid w j,.line w j.succ)
  | .lastWire w => (.line w (Fin.last r),.last w)
def code : Edge r → Fin 4
  | .anchor => 2
  | .axes _ | .lineWire _ _ | .midWire _ _ => 1
  | .left _ _ | .right _ _ => 0
  | .lastWire _ => 3
def group : Node r → Fin (r+1)
  | .hub j _ | .mid _ j => j.succ
  | _ => 0
def port (i : Terminal r) : Node r :=
  if i.2 then .last i.1 else .line i.1 0
def seed (j : Fin r) : Node r := .hub j false
def Bit (b : Bool) : ℤ := if b then 1 else 0
def VBit (b : Bool) : ℤ := if b then 2 else 0
def EdgeOK (h : Node r → ℤ) (e : Edge r) : Prop :=
  let d := h (ends e).2 - h (ends e).1
  if code e = 0 then d.natAbs ≤ 1 else if code e = 1 then d.natAbs = 1
  else if code e = 2 then d = 1 else d = 0
def Core (g : Word r) (x : Terminal r → Bool) : Prop :=
  ∃ h : Node r → ℤ, h .s = 0 ∧ (∀ a, h a = 0 ∨ h a = 1 ∨ h a = 2) ∧
    (∀ i, h (port i) = VBit (x i)) ∧
    (∀ j, h (seed j) % 2 = Bit (g j)) ∧ ∀ e, EdgeOK h e
end K2768

namespace K2768
variable {r : ℕ}
def Link (a b : Node r) : Prop :=
  ∃ e : Edge r, code e ≠ 0 ∧
    ((ends e).1=a ∧ (ends e).2=b ∨ (ends e).1=b ∧ (ends e).2=a)
abbrev Reach (a b : Node r) := Relation.ReflTransGen Link a b
theorem link_symm {a b : Node r} (h : Link a b) : Link b a := by
  obtain ⟨e,hc,h⟩ := h
  exact ⟨e,hc,h.symm⟩
theorem reach_symm {a b : Node r} (h : Reach a b) : Reach b a := by
  induction h with
  | refl => exact .refl
  | tail _ ht ih => exact .head (link_symm ht) ih
theorem hardBack (e : Edge r) (hc : code e ≠ 0) : Reach (ends e).2 (ends e).1 :=
  .single ⟨e,hc,Or.inr ⟨rfl,rfl⟩⟩
def root (i : Fin (r+1)) : Node r := Fin.cases .s (fun j => .hub j false) i
theorem hubReach (j : Fin r) (p : Bool) : Reach (.hub j p) (.hub j false) := by
  cases p
  · exact .refl
  · exact hardBack (.axes j) (by norm_num [code])
theorem lineReach (w : Word r) (i : Fin (r+1)) : Reach (.line w i) .s :=
  (hardBack (.lineWire w i) (by norm_num [code])).trans (hardBack .anchor (by norm_num [code]))
theorem toRoot (a : Node r) : Reach a (root (group a)) := by
  cases a with
  | s => exact .refl
  | one => exact hardBack .anchor (by norm_num [code])
  | hub j p => simpa only [ends,group,root,Fin.cases_succ] using hubReach j p
  | line w i => exact lineReach w i
  | mid w j =>
    simpa only [ends,group,root,Fin.cases_succ] using
      (hardBack (.midWire w j) (by norm_num [code])).trans (hubReach j (!(w j)))
  | last w => exact (hardBack (.lastWire w) (by norm_num [code])).trans (lineReach w _)

theorem reach_iff_group (a b : Node r) : Reach a b ↔ group a = group b := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ he ih =>
      apply ih.trans
      obtain ⟨e,hc,hf|hb⟩ := he
      · obtain ⟨rfl,rfl⟩ := hf
        cases e <;> simp [code,ends,group] at *
      · obtain ⟨rfl,rfl⟩ := hb
        cases e <;> simp [code,ends,group] at *
  · intro h
    have ha := toRoot a
    rw [h] at ha
    exact ha.trans (reach_symm (toRoot b))

theorem ports_inj : Function.Injective (@port r) := by
  rintro ⟨w,f⟩ ⟨z,g⟩ he
  cases f <;> cases g <;> simp_all [port]
theorem port_ne (i : Terminal r) : port i ≠ .s := by
  rcases i with ⟨w,b⟩; cases b <;> simp [port]
theorem port_group (i : Terminal r) : group (port i) = 0 := by
  rcases i with ⟨w,b⟩; cases b <;> rfl

theorem sizes (r : ℕ) :
    Fintype.card (Node r) ≤ 16*(r+1)*(2^r+1) ∧
      Fintype.card (Edge r) ≤ 16*(r+1)*(2^r+1) := by
  rw [←Fintype.card_congr (Node.proxyTypeEquiv r),←Fintype.card_congr (Edge.proxyTypeEquiv r)]
  simp [Word]
  constructor <;> nlinarith only [Nat.zero_le (2^r),Nat.zero_le (r*2^r),Nat.zero_le r]

end K2768

namespace K2768
variable {r : ℕ}
noncomputable def lev (g w : Word r) (x : Terminal r → Bool) (i : Fin (r+1)) : ℤ := by
  classical
  exact if ∃ j : Fin r, j.val < i.val ∧ g j ≠ w j then VBit (x (w,true)) else VBit (x (w,false))
noncomputable def heights (g : Word r) (x : Terminal r → Bool) : Node r → ℤ
  | .s => 0
  | .one => 1
  | .hub j flip => Bit (if flip then !(g j) else g j)
  | .line w i => lev g w x i
  | .mid w j => if g j = w j then lev g w x j.castSucc else 1
  | .last w => VBit (x (w,true))

theorem lev_values (g w : Word r) (x : Terminal r → Bool) (i : Fin (r+1)) :
    lev g w x i = 0 ∨ lev g w x i = 2 := by
  unfold lev VBit
  split <;> split <;> simp
theorem lev_unchanged {g w : Word r} (x : Terminal r → Bool) (j : Fin r)
    (h : g j = w j) : lev g w x j.succ = lev g w x j.castSucc := by
  classical
  unfold lev
  have hiff : (∃ k : Fin r, k.val < j.succ.val ∧ g k ≠ w k) ↔
      ∃ k : Fin r, k.val < j.castSucc.val ∧ g k ≠ w k := by
    constructor
    · rintro ⟨k,hk,hd⟩
      refine ⟨k,?_,hd⟩
      have hne : k.val ≠ j.val := fun he => hd ((Fin.ext he) ▸ h)
      simp only [Fin.val_succ,Fin.val_castSucc] at *
      omega
    · rintro ⟨k,hk,hd⟩
      exact ⟨k, by simpa using Nat.lt_succ_of_lt hk, hd⟩
  simp only [hiff]

theorem lev_last (g w : Word r) (x : Terminal r → Bool) (hx : x (g,false)=x (g,true)) :
    lev g w x (Fin.last r) = VBit (x (w,true)) := by
  classical
  by_cases h : g=w
  · subst w
    simp [lev,hx]
  · have hd : ∃ j, g j ≠ w j := by simpa only [Function.ne_iff] using h
    obtain ⟨j,hj⟩ := hd
    exact if_pos ⟨j,j.isLt,hj⟩

theorem core_build (g : Word r) (x : Terminal r → Bool) (hx : x (g,false)=x (g,true)) :
    Core g x := by
  classical
  refine ⟨heights g x,rfl,?_,?_,?_,?_⟩
  · intro a
    cases a with
    | s => exact Or.inl rfl
    | one => exact Or.inr (Or.inl rfl)
    | hub j f => cases f <;> cases h : g j <;> simp [heights,Bit,h]
    | line w i => exact (lev_values g w x i).imp_right Or.inr
    | mid w j => simp only [heights]; split
                 · exact (lev_values g w x j.castSucc).imp_right Or.inr
                 · simp
    | last w => cases h : x (w,true) <;> simp [heights,VBit,h]
  · rintro ⟨w,b⟩
    cases b <;> simp [port,heights,lev]
  · intro j
    cases h : g j <;> simp [seed,heights,Bit,h]
  · intro e
    cases e with
    | anchor => simp [EdgeOK,code,ends,heights]
    | axes j => cases h : g j <;> simp [EdgeOK,code,ends,heights,Bit,h]
    | lineWire w i =>
      rcases lev_values g w x i with h|h <;> simp [EdgeOK,code,ends,heights,h]
    | midWire w j =>
      rcases lev_values g w x j.castSucc with h|h <;> cases h1 : g j <;> cases h2 : w j <;>
        simp [EdgeOK,code,ends,heights,Bit,h,h1,h2]
    | left w j =>
      rcases lev_values g w x j.castSucc with h|h <;> by_cases h1 : g j = w j <;>
        simp [EdgeOK,code,ends,heights,h,h1]
    | right w j =>
      by_cases h1 : g j = w j
      · simp [EdgeOK,code,ends,heights,h1,lev_unchanged x j h1]
      · rcases lev_values g w x j.succ with h|h <;> simp [EdgeOK,code,ends,heights,h1,h]
    | lastWire w => simp [EdgeOK,code,ends,heights,lev_last g w x hx]

theorem core_forced {g : Word r} {x : Terminal r → Bool} (h : Node r → ℤ)
    (hs : h .s = 0) (hp : ∀ i, h (port i) = VBit (x i))
    (hg : ∀ j, h (seed j) % 2 = Bit (g j)) (he : ∀ e, EdgeOK h e) :
    x (g,false)=x (g,true) := by
  have h1 : h .one = 1 := by
    have h' := he .anchor
    simp [EdgeOK,code,ends,hs] at h'
    exact h'
  have ev (i : Fin (r+1)) : h (.line g i)=0 ∨ h (.line g i)=2 := by
    have h' := he (.lineWire g i)
    simp [EdgeOK,code,ends,h1] at h'
    omega
  have midev (j : Fin r) : h (.mid g j) % 2 = 0 := by
    have hA := he (.axes j)
    have hM := he (.midWire g j)
    have hp' := hg j
    cases hgj : g j <;> simp [EdgeOK,code,ends,seed,Bit,hgj] at hA hM hp' <;> omega
  have consec (j : Fin r) : h (.line g j.succ) = h (.line g j.castSucc) := by
    have hL := he (.left g j)
    have hR := he (.right g j)
    simp [EdgeOK,code,ends] at hL hR
    have mid := midev j
    rcases ev j.succ with hs|hs <;> rcases ev j.castSucc with hc|hc <;> omega
  have same (i : Fin (r+1)) : h (.line g i)=h (.line g 0) :=
    Fin.induction rfl (fun j ih => (consec j).trans ih) i
  have ht := he (.lastWire g)
  have hstart := hp (g,false)
  have hend := hp (g,true)
  simp [EdgeOK,code,ends] at ht
  simp [port] at hstart hend
  have ha := same (Fin.last r)
  cases e : x (g,false) <;> cases f : x (g,true) <;> simp [e,f,VBit] at * <;> omega
end K2768

namespace K2768
private abbrev walkColor (t j : Nat) : Fin 3 := ⟨(if j ≤ t then j else 2*t+12-j)%3, Nat.mod_lt _ (by decide)⟩
private def checkWalk (t : Nat) (z : Int) :=
  walkColor t 0 = 0 ∧ walkColor t 12 = 0 ∧
  (∀ j : Fin 12, walkColor t j.val ≠ walkColor t (j.val+1)) ∧
  (∑ j ∈ Finset.range 12, if ((walkColor t j).val+1)%3 = (walkColor t (j+1)).val then (1 : Int) else -1) = 6*z
private instance (t : Nat) (z : Int) : Decidable (checkWalk t z) := by unfold checkWalk; infer_instance
private theorem checks (z : Int) (hz : z=0 ∨ z=1 ∨ z=2) : ∃ t, checkWalk t z := by
  rcases hz with rfl|rfl|rfl
  · exact ⟨6,by decide⟩
  · exact ⟨9,by decide⟩
  · exact ⟨12,by decide⟩
theorem walk (z : ℤ) (hz : z=0 ∨ z=1 ∨ z=2) :
    ∃ f : ℕ → Fin 3, f 0 = 0 ∧ f 12 = 0 ∧ (∀ j < 12, f j ≠ f (j+1)) ∧
      (∑ j ∈ Finset.range 12, if ((f j).val+1)%3 = (f (j+1)).val then (1 : Int) else -1) = 6*z := by
  obtain ⟨t, h₁, h₂, h₃, h₄⟩ := checks z hz
  exact ⟨walkColor t, h₁, h₂, fun j hj => h₃ ⟨j,hj⟩, h₄⟩

theorem ends_iff {r : ℕ}
    (physical : (Fin r→Bool) → (((Fin r→Bool) × Bool) → Bool) → Prop)
    (h : ∀ g x, physical g x ↔ x (g,false) = x (g,true))
    (S : Finset ((Fin r → Bool) × Bool)) :
    (∃ g x, physical g x ∧ ∀ i ∈ S, x i = i.2) ↔ S ≠ Finset.univ := by
  classical
  constructor
  · rintro ⟨g,x,hx,hS⟩ rfl
    have e := (h g x).mp hx
    simpa [hS (g,false) (Finset.mem_univ _),hS (g,true) (Finset.mem_univ _)] using e
  · intro hn
    obtain ⟨⟨g,b⟩,hb⟩ : ∃ i, i ∉ S := by
      by_contra! ha
      exact hn (Finset.eq_univ_of_forall ha)
    let x : ((Fin r→Bool) × Bool) → Bool := fun i => if i=(g,b) then !b else i.2
    refine ⟨g,x,(h g x).2 ?_,?_⟩
    · cases b <;> simp [x]
    · intro i hi
      have ne : i≠(g,b) := fun he => hb (he ▸ hi)
      simp [x,ne]
end K2768

namespace K2768
theorem reach_map {A B : Type} {L : A → A → Prop} {R : B → B → Prop}
    (f : A→B) (h : ∀ {a b}, L a b → R (f a) (f b)) {a b : A}
    (p : Relation.ReflTransGen L a b) : Relation.ReflTransGen R (f a) (f b) := by
  induction p with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (h hs)
theorem complete :
∀ r : Nat, let W := Fin r → Bool
  let V := W × Bool
  ∃ n q : Nat, n ≤ 16*(r+1)*(2^r+1) ∧ q ≤ 16*(r+1)*(2^r+1) ∧
    ∃ (s : Fin n) (port : V → Fin n) (seed : Fin r → Fin n)
      (u v : Fin q → Fin n) (kind : Fin q → Fin 4) (group : Fin n → Fin (r+1)),
      Function.Injective port ∧ (∀ i, port i ≠ s) ∧ group s = 0 ∧
      (∀ i, group (port i) = 0) ∧ (∀ j, (group (seed j)).val = j.val+1) ∧
      let link := fun a b : Fin n =>
        ∃ e, kind e ≠ 0 ∧ ((u e=a ∧ v e=b) ∨ (u e=b ∧ v e=a))
      (∀ a b, Relation.ReflTransGen link a b ↔ group a = group b) ∧
      let physical := fun (g : W) (x : V → Bool) =>
        ∃ (h : Fin n → Int) (f : Fin n → Nat → Fin 3) (mid : Fin q → Fin 3),
          h s = 0 ∧
          (∀ a, f a 0 = 0 ∧ f a 12 = 0 ∧ (∀ j < 12, f a j ≠ f a (j+1)) ∧
            (∑ j ∈ Finset.range 12,
              if ((f a j).val+1) % 3 = (f a (j+1)).val then (1 : Int) else -1) = 6*h a) ∧
          (∀ i, h (port i) = (if x i then 2 else 0)) ∧
          (∀ j, h (seed j) % 2 = (if g j then 1 else 0)) ∧
          ∀ e, mid e ≠ f (u e) 12 ∧ mid e ≠ f (v e) 12 ∧
            let d := h (v e)-h (u e)
            if kind e = 0 then d.natAbs ≤ 1 else if kind e = 1 then d.natAbs = 1
            else if kind e = 2 then d = 1 else d = 0
      (∀ g x, physical g x ↔ x (g,false) = x (g,true)) ∧
      ∀ S : Finset V,
        (∃ g x, physical g x ∧ ∀ i ∈ S, x i = i.2) ↔ S ≠ Finset.univ := by
  classical
  intro r W V
  let n := Fintype.card (Node r)
  let q := Fintype.card (Edge r)
  let ns : Node r ≃ Fin n := Fintype.equivFin _
  let es : Edge r ≃ Fin q := Fintype.equivFin _
  let s := ns .s
  let p (i : Terminal r) := ns (port i)
  let se (j : Fin r) := ns (seed j)
  let u (j : Fin q) := ns (ends (es.symm j)).1
  let v (j : Fin q) := ns (ends (es.symm j)).2
  let kind (j : Fin q) := code (es.symm j)
  let cl (a : Fin n) := group (ns.symm a)
  refine ⟨n,q,(sizes r).1,(sizes r).2,s,p,se,u,v,kind,cl,ns.injective.comp ports_inj,
    (fun i hn => port_ne i (ns.injective hn)),?_,?_,?_,?_⟩
  · simp [cl,s,group]
  · intro i
    simp [cl,p,port_group]
  · intro j
    simp [cl,se,group,seed]
  · intro link
    have lmap (a b : Node r) : link (ns a) (ns b) ↔ Link a b := by
      dsimp only [link,u,v,kind,Link]
      constructor
      · rintro ⟨i,hk,hs⟩
        exact ⟨es.symm i,hk,by simpa only [Equiv.apply_eq_iff_eq] using hs⟩
      · rintro ⟨i,hk,hs⟩
        refine ⟨es i,by simpa using hk,by simpa using hs⟩
    constructor
    · intro a b
      constructor
      · intro h
        have hl {i j : Fin n} (h : link i j) : Link (ns.symm i) (ns.symm j) :=
          (lmap _ _).mp (by simpa using h)
        exact (reach_iff_group _ _).mp (reach_map ns.symm hl h)
      · intro h
        have h0 := (reach_iff_group _ _).mpr h
        have hl {a b : Node r} (h : Link a b) : link (ns a) (ns b) := (lmap _ _).mpr h
        simpa using reach_map ns hl h0
    · intro physical
      have eqv (g : W) (x : V → Bool) : physical g x ↔ x (g,false)=x (g,true) := by
        constructor
        · rintro ⟨h,f,mid,hs,_,hp,hg,he⟩
          apply core_forced (h:=fun a => h (ns a)) hs hp hg
          intro e
          have h' := (he (es e)).2.2
          simpa only [EdgeOK,u,v,kind,es.symm_apply_apply] using h'
        · intro hx
          obtain ⟨h,hs,hb,hp,hg,he⟩ := core_build g x hx
          choose f hf using fun a => walk (h a) (hb a)
          refine ⟨fun a => h (ns.symm a), fun a => f (ns.symm a),fun _ => 1,
            by simpa [s] using hs,fun a => hf _,?_,?_,?_⟩
          · intro i
            simpa [p,VBit] using hp i
          · intro j
            simpa [se,Bit] using hg j
          · intro j
            refine ⟨?_,?_,?_⟩
            · change (1 : Fin 3) ≠ f (ns.symm (u j)) 12
              rw [(hf _).2.1]
              decide
            · change (1 : Fin 3) ≠ f (ns.symm (v j)) 12
              rw [(hf _).2.1]
              decide
            · simpa [u,v,kind,EdgeOK] using he (es.symm j)
      exact ⟨eqv,ends_iff physical eqv⟩

end K2768
end PEqualNP.Outside.L_lib_2768_aux

theorem PEqualNP.Outside.L_lib_2768 :
∀ r : Nat, let W := Fin r → Bool
  let V := W × Bool
  ∃ n q : Nat, n ≤ 16*(r+1)*(2^r+1) ∧ q ≤ 16*(r+1)*(2^r+1) ∧
    ∃ (s : Fin n) (port : V → Fin n) (seed : Fin r → Fin n)
      (u v : Fin q → Fin n) (kind : Fin q → Fin 4) (group : Fin n → Fin (r+1)),
      Function.Injective port ∧ (∀ i, port i ≠ s) ∧ group s = 0 ∧
      (∀ i, group (port i) = 0) ∧ (∀ j, (group (seed j)).val = j.val+1) ∧
      let link := fun a b : Fin n =>
        ∃ e, kind e ≠ 0 ∧ ((u e=a ∧ v e=b) ∨ (u e=b ∧ v e=a))
      (∀ a b, Relation.ReflTransGen link a b ↔ group a = group b) ∧
      let physical := fun (g : W) (x : V → Bool) =>
        ∃ (h : Fin n → Int) (f : Fin n → Nat → Fin 3) (mid : Fin q → Fin 3),
          h s = 0 ∧
          (∀ a, f a 0 = 0 ∧ f a 12 = 0 ∧ (∀ j < 12, f a j ≠ f a (j+1)) ∧
            (∑ j ∈ Finset.range 12,
              if ((f a j).val+1) % 3 = (f a (j+1)).val then (1 : Int) else -1) = 6*h a) ∧
          (∀ i, h (port i) = (if x i then 2 else 0)) ∧
          (∀ j, h (seed j) % 2 = (if g j then 1 else 0)) ∧
          ∀ e, mid e ≠ f (u e) 12 ∧ mid e ≠ f (v e) 12 ∧
            let d := h (v e)-h (u e)
            if kind e = 0 then d.natAbs ≤ 1 else if kind e = 1 then d.natAbs = 1
            else if kind e = 2 then d = 1 else d = 0
      (∀ g x, physical g x ↔ x (g,false) = x (g,true)) ∧
      ∀ S : Finset V,
        (∃ g x, physical g x ∧ ∀ i ∈ S, x i = i.2) ↔ S ≠ Finset.univ := by
  exact PEqualNP.Outside.L_lib_2768_aux.K2768.complete
