import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2956_aux.DecompImpl

section

namespace SpanningPathFrame
open Finset

abbrev Pos (len : ℕ) := Fin 2 × Fin (len+1)
abbrev Step (len : ℕ) := Fin 2 × Fin len
abbrev E (n : ℕ) := Fin n × Fin n
abbrev Node (n : ℕ) := Fin n ⊕ Fin n

def before {len : ℕ} (p : Step len) : Pos len := (p.1,p.2.castSucc)
def after {len : ℕ} (p : Step len) : Pos len := (p.1,p.2.succ)

def Adj {len : ℕ} (a b : Pos len) : Prop :=
  a.1 = b.1 ∧ (a.2.val + 1 = b.2.val ∨ b.2.val + 1 = a.2.val)

theorem adj_comm {len : ℕ} {a b : Pos len} : Adj a b ↔ Adj b a := by
  unfold Adj
  grind

theorem adj_step {len : ℕ} (z : Step len) : Adj (before z) (after z) := ⟨rfl,Or.inl rfl⟩

theorem fixed_path {len : ℕ} (h : Pos len → Pos len) (hi : Function.Injective h)
    (hh : ∀ j, h (j,0) = (j,0)) (he : ∀ z, Adj (h (before z)) (h (after z))) :
    ∀ p, h p = p := by
  rintro ⟨j,i⟩
  have point : ∀ t (ht : t ≤ len), h (j,⟨t,by omega⟩) = (j,⟨t,by omega⟩) := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht
      cases t with
      | zero => exact hh j
      | succ q =>
        let z : Step len := (j,⟨q,by omega⟩)
        have hq : h (before z) = before z := ih q (by omega) (by omega)
        have ha := he z
        rw [hq] at ha
        let w := h (after z)
        change j = w.1 ∧ (q+1 = w.2.val ∨ w.2.val+1 = q) at ha
        change w = (j,⟨q+1,by omega⟩)
        refine Prod.ext ha.1.symm (Fin.ext ?_)
        change w.2.val = q+1
        rcases ha.2 with hfor | hback
        · omega
        · cases q with
          | zero => omega
          | succ r =>
            let v : Pos len := (j,⟨r,by omega⟩)
            have hv : h v = v := ih r (by omega) (by omega)
            have heq : w = v := Prod.ext ha.1.symm (Fin.ext (by change w.2.val = r; omega))
            have bad := hi (heq.trans hv.symm)
            have := congrArg (fun a : Pos len => a.2.val) bad
            change r+1+1 = r at this
            omega
  exact point i.val (by omega)

def Joins {n : ℕ} (e : E n) (a b : Node n) : Prop :=
  (a = Sum.inl e.1 ∧ b = Sum.inr e.2) ∨ (a = Sum.inr e.2 ∧ b = Sum.inl e.1)

theorem joins_compare {n : ℕ} {e : E n} {a b c d : Node n}
    (h : Joins e a b) (h' : Joins e c d) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases h' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp

theorem step_injective {n len : ℕ} (f : Pos len ≃ Node n) (edge : Step len → E n)
    (he : ∀ p, Joins (edge p) (f (before p)) (f (after p))) : Function.Injective edge := by
  intro x y h
  have h' := he x
  rw [h] at h'
  rcases joins_compare h' (he y) with ⟨a,_⟩ | ⟨a,b⟩
  · have a := f.injective a
    exact Prod.ext (congrArg (fun t : Pos len => t.1) a) (Fin.ext (congrArg (fun t : Pos len => t.2.val) a))
  · have a := congrArg (fun t : Pos len => t.2.val) (f.injective a)
    have b := congrArg (fun t : Pos len => t.2.val) (f.injective b)
    change x.2.val = y.2.val + 1 at a
    change x.2.val + 1 = y.2.val at b
    omega

def Traverses {n len : ℕ} (D : Finset (E n)) (f : Pos len ≃ Node n) : Prop :=
  ∀ z, ∃ e ∈ D, Joins e (f (before z)) (f (after z))

theorem all_edges {n len : ℕ} (D : Finset (E n)) (f : Pos len ≃ Node n)
    (hc : D.card = 2*len) (hf : Traverses D f) :
    ∀ e ∈ D, Adj (f.symm (Sum.inl e.1)) (f.symm (Sum.inr e.2)) := by
  classical
  choose edge hmem he using hf
  have subs : univ.image edge ⊆ D := by
    intro e he
    obtain ⟨z,_,rfl⟩ := mem_image.mp he
    exact hmem z
  have cr : (univ.image edge).card = D.card := by
    rw [card_image_of_injective _ (step_injective f edge he), card_univ, hc]
    simp [Step, Fintype.card_prod]
  have eqD := eq_of_subset_of_card_le subs cr.ge
  intro e h
  obtain ⟨z,_,rfl⟩ := mem_image.1 (eqD ▸ h : e ∈ univ.image edge)
  rcases he z with ⟨a,b⟩ | ⟨a,b⟩
  · rw [← a, ← b, f.symm_apply_apply, f.symm_apply_apply]
    exact adj_step _
  · rw [← b, ← a, f.symm_apply_apply, f.symm_apply_apply]
    exact adj_comm.1 (adj_step _)

theorem traversal_unique {n len : ℕ} (D : Finset (E n)) (f g : Pos len ≃ Node n)
    (hc : D.card = 2*len) (hf : Traverses D f) (hg : Traverses D g)
    (hh : ∀ j, g (j,0) = f (j,0)) : g = f := by
  let h := g.trans f.symm
  have keep := fixed_path h h.injective (fun j => by simp [h,hh]) (fun z => by
    obtain ⟨e,he,j⟩ := hg z
    have hv := all_edges D f hc hf e he
    rcases j with ⟨a,b⟩ | ⟨a,b⟩
    · simpa only [h, Equiv.trans_apply, a, b] using hv
    · simpa only [h, Equiv.trans_apply, a, b] using adj_comm.1 hv)
  apply Equiv.ext
  intro p
  simpa [h] using congrArg f (keep p)

end SpanningPathFrame

end

section

namespace SpanningPathFrame
open Finset

abbrev Label {ι α β : Type} (a : ι ↪ α) (b : ι ↪ β) := {f : α ≃ β // ∀ i, f (a i) = b i}

noncomputable def labelCompl {ι α β : Type} (a : ι ↪ α) (b : ι ↪ β) :
    Label a b ≃ (↥((Set.range a)ᶜ : Set α) ≃ ↥((Set.range b)ᶜ : Set β)) := by
  classical
  let ea := Equiv.ofInjective a a.injective
  let eb := Equiv.ofInjective b b.injective
  let e := ea.symm.trans eb
  refine (Equiv.subtypeEquivRight (fun f => ?_)).trans (Equiv.Set.compl e)
  constructor
  · intro h x
    obtain ⟨i,hi⟩ := x.property
    have ex : x = ea i := Subtype.ext hi.symm
    rw [ex]
    change f (a i) = b (ea.symm (ea i))
    rw [ea.symm_apply_apply, h]
  · intro h i
    have hi := h (ea i)
    change f (a i) = b (ea.symm (ea i)) at hi
    simpa using hi

theorem label_card {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (a : ι ↪ α) (b : ι ↪ β) (hab : Fintype.card α = Fintype.card β) :
    Nat.card (Label a b) = (Fintype.card α - Fintype.card ι).factorial := by
  classical
  let s := (Set.range a)ᶜ
  let t := (Set.range b)ᶜ
  have hs : Fintype.card s = Fintype.card α - Fintype.card ι := by
    exact (Fintype.card_compl_set (Set.range a)).trans (by rw [Fintype.card_range a])
  have ht : Fintype.card t = Fintype.card β - Fintype.card ι := by
    exact (Fintype.card_compl_set (Set.range b)).trans (by rw [Fintype.card_range b])
  let e := Fintype.equivOfCardEq (α := s) (β := t) (by rw [hs,ht,hab])
  rw [Nat.card_congr (labelCompl a b), Nat.card_eq_fintype_card,
    Fintype.card_equiv e, hs]

abbrev Row (m : ℕ) := Fin 2 × Fin (m+1)

def startRow (m : ℕ) : Fin 2 ↪ Row m := ⟨fun j => (j,0), fun _ _ h => congrArg Prod.fst h⟩
def endRow (m : ℕ) : Fin 2 ↪ Row m := ⟨fun j => (j,Fin.last m), fun _ _ h => congrArg Prod.fst h⟩

def terminals {n : ℕ} (s l : Fin n) (h : s ≠ l) : Fin 2 ↪ Fin n :=
  ⟨fun j => if j = 0 then s else l, by
    intro a b he
    fin_cases a <;> fin_cases b <;> simp_all⟩

abbrev Labels {m : ℕ} (s l t r : Fin (2*m+1+1)) (hsl : s ≠ l) (htr : t ≠ r) :=
  Bool × Label (startRow m) (terminals s l hsl) × Label (endRow m) (terminals t r htr)

theorem labels_card {m : ℕ} (s l t r : Fin (2*m+1+1)) (hsl : s ≠ l) (htr : t ≠ r) :
    Nat.card (Labels s l t r hsl htr) = 2*((2*m+1+1-2).factorial)^2 := by
  have hc : Fintype.card (Row m) = Fintype.card (Fin (2*m+1+1)) := by
    simp [Row, Fintype.card_prod]
    omega
  rw [Nat.card_prod,Nat.card_prod, label_card _ _ hc,label_card _ _ hc,hc]
  simp [pow_two]

def splitPos (m : ℕ) : Row m ⊕ Row m ≃ Pos (2*m+1) where
  toFun := Sum.elim (fun z => (z.1,⟨2*z.2.val,by have := z.2.isLt; omega⟩))
    (fun z => (z.1,⟨2*z.2.val+1,by have := z.2.isLt; omega⟩))
  invFun := fun p =>
    let z : Row m := (p.1,⟨p.2.val/2,by have := p.2.isLt; omega⟩)
    if p.2.val % 2 = 0 then Sum.inl z else Sum.inr z
  left_inv := by
    rintro (⟨j,q⟩ | ⟨j,q⟩) <;> simp
    apply Fin.ext
    simp
    omega
  right_inv := by
    rintro ⟨j,q⟩
    dsimp only
    split <;> simp only [Sum.elim_inl,Sum.elim_inr,Prod.mk.injEq,true_and] <;> apply Fin.ext <;> simp <;> omega

end SpanningPathFrame

end

section

namespace SpanningPathFrame
open Finset

abbrev Walk (m : ℕ) := Pos (2*m+1) ≃ Node (2*m+1+1)

def turn (b : Bool) : Equiv.Perm (Fin 2) := if b then Equiv.swap 0 1 else Equiv.refl _

theorem turn_twice (b : Bool) (j : Fin 2) : turn b (turn b j) = j := by
  cases b <;> simp [turn]

theorem turn_inj {b c : Bool} (h : turn b 0 = turn c 0) : b = c := by
  revert h
  cases b <;> cases c <;> decide

def walk {m : ℕ} {s l t r : Fin (2*m+1+1)} {hsl : s ≠ l} {htr : t ≠ r}
    (w : Labels s l t r hsl htr) : Walk m :=
  (splitPos m).symm.trans
    (w.2.1.1.sumCongr (((turn w.1).prodCongr (Equiv.refl _)).trans w.2.2.1))

theorem walk_left {m : ℕ} {s l t r : Fin (2*m+1+1)} {hsl : s ≠ l} {htr : t ≠ r}
    (w : Labels s l t r hsl htr) (z : Row m) :
    walk w (splitPos m (.inl z)) = Sum.inl (w.2.1.1 z) := by simp [walk]
theorem walk_right {m : ℕ} {s l t r : Fin (2*m+1+1)} {hsl : s ≠ l} {htr : t ≠ r}
    (w : Labels s l t r hsl htr) (j : Fin 2) (q : Fin (m+1)) :
    walk w (splitPos m (.inr (j,q))) = Sum.inr (w.2.2.1 (turn w.1 j,q)) := by simp [walk]
theorem walk_start {m : ℕ} {s l t r : Fin (2*m+1+1)} {hsl : s ≠ l} {htr : t ≠ r}
    (w : Labels s l t r hsl htr) (j : Fin 2) :
    walk w (j,0) = Sum.inl (terminals s l hsl j) := by
  change walk w (splitPos m (.inl (startRow m j))) = _
  rw [walk_left,w.2.1.2]
theorem walk_end {m : ℕ} {s l t r : Fin (2*m+1+1)} {hsl : s ≠ l} {htr : t ≠ r}
    (w : Labels s l t r hsl htr) (j : Fin 2) :
    walk w (j,Fin.last (2*m+1)) = Sum.inr (terminals t r htr (turn w.1 j)) := by
  change walk w (splitPos m (.inr (j,Fin.last m))) = _
  rw [walk_right]
  exact congrArg Sum.inr (w.2.2.2 _)

theorem walk_injective {m : ℕ} {s l t r : Fin (2*m+1+1)} {hsl : s ≠ l} {htr : t ≠ r} :
    Function.Injective (@walk m s l t r hsl htr) := by
  rintro ⟨b,L,R⟩ ⟨c,L',R'⟩ h
  have terminal := congrArg (fun f : Walk m => f (0,Fin.last (2*m+1))) h
  rw [walk_end,walk_end] at terminal
  have hb : b = c := turn_inj ((terminals t r htr).injective (Sum.inr.inj terminal))
  subst c
  have hL : L = L' := by
    apply Subtype.ext
    apply Equiv.ext
    intro z
    have := congrArg (fun f : Walk m => f (splitPos m (.inl z))) h
    simpa only [walk_left,Sum.inl.injEq] using this
  have hR : R = R' := by
    apply Subtype.ext
    apply Equiv.ext
    rintro ⟨j,q⟩
    have := congrArg (fun f : Walk m => f (splitPos m (.inr (turn b j,q)))) h
    simpa only [walk_right,turn_twice,Sum.inr.injEq] using this
  rw [hL,hR]

def Sides {m : ℕ} (f : Walk m) : Prop :=
  ∀ p, (f p).isLeft = decide (p.2.val % 2 = 0)

theorem walk_sides {m : ℕ} {s l t r : Fin (2*m+1+1)} {hsl : s ≠ l} {htr : t ≠ r}
    (w : Labels s l t r hsl htr) : Sides (walk w) := by
  intro p
  obtain ⟨z,rfl⟩ := (splitPos m).surjective p
  rcases z with z | ⟨j,q⟩
  · rw [walk_left]
    change true = decide (2*z.2.val % 2 = 0)
    simp
  · rw [walk_right]
    change false = decide ((2*q.val+1) % 2 = 0)
    simp

def value {n : ℕ} : Node n → Fin n := Sum.elim id id
def stepEdge {n len : ℕ} (f : Pos len ≃ Node n) (z : Step len) : E n :=
  let a := f (before z)
  let b := f (after z)
  if a.isLeft then (value a,value b) else (value b,value a)

theorem step_joins {m : ℕ} (f : Walk m) (hf : Sides f) (z : Step (2*m+1)) :
    Joins (stepEdge f z) (f (before z)) (f (after z)) := by
  have ha := hf (before z)
  have hb := hf (after z)
  change _ = decide (z.2.val % 2 = 0) at ha
  change _ = decide ((z.2.val + 1) % 2 = 0) at hb
  generalize hx : f (before z) = x at ha ⊢
  generalize hy : f (after z) = y at hb ⊢
  cases x <;> cases y <;> simp [stepEdge,hx,hy,Joins,value] at * <;> omega

def graph {n len : ℕ} (f : Pos len ≃ Node n) := univ.image (stepEdge f)

theorem graph_spec {m : ℕ} (f : Walk m) (hf : Sides f) :
    (graph f).card = 2*(2*m+1) ∧ Traverses (graph f) f := by
  constructor
  · rw [graph, card_image_of_injective _ (step_injective f _ (step_joins f hf))]
    simp [Step,Fintype.card_prod]
  · intro z
    exact ⟨stepEdge f z, mem_image_of_mem _ (mem_univ z), step_joins f hf z⟩

theorem sides_of_traversal {m : ℕ} (D : Finset (E (2*m+1+1))) (f : Walk m)
    (hf : Traverses D f) (hh : ∀ j, (f (j,0)).isLeft = true) : Sides f := by
  rintro ⟨j,i⟩
  have side : ∀ q (hq : q ≤ 2*m+1), (f (j,⟨q,by omega⟩)).isLeft = decide (q % 2 = 0) := by
    intro q
    induction q with
    | zero => exact fun _ => hh j
    | succ q ih =>
      intro hq
      let z : Step (2*m+1) := (j,⟨q,by omega⟩)
      have hw : (f (before z)).isLeft = decide (q % 2 = 0) := ih (by omega)
      change (f (after z)).isLeft = decide ((q+1) % 2 = 0)
      obtain ⟨e,_,⟨a,b⟩ | ⟨a,b⟩⟩ := hf z <;> rw [a] at hw <;> rw [b] <;> simp at * <;> omega
  exact side i.val (by omega)

theorem graph_eq {n len : ℕ} (D : Finset (E n)) (f : Pos len ≃ Node n)
    (hf : Traverses D f) (hc : D.card = 2*len) : graph f = D := by
  choose e hem hj using hf
  have ident z : stepEdge f z = e z := by
    rcases hj z with ⟨a,b⟩ | ⟨a,b⟩ <;> simp [stepEdge,a,b,value]
  have sub : graph f ⊆ D := by
    intro x hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    rw [ident]
    exact hem z
  apply eq_of_subset_of_card_le sub
  have hi : Function.Injective (stepEdge f) := by
    simpa only [funext ident] using step_injective f e hj
  rw [graph,card_image_of_injective _ hi,hc]
  simp [Step,Fintype.card_prod]

end SpanningPathFrame

end

section

namespace SpanningPathFrame
open Finset

theorem classify {m : ℕ} {s l t r : Fin (2*m+1+1)} (hsl : s ≠ l) (htr : t ≠ r)
    (f : Walk m) (b : Bool) (hf : Sides f)
    (hs : ∀ j, f (j,0) = Sum.inl (terminals s l hsl j))
    (ht : ∀ j, f (j,Fin.last (2*m+1)) = Sum.inr (terminals t r htr (turn b j))) :
    ∃ w : Labels s l t r hsl htr, walk w = f := by
  let gL (z : Row m) := value (f (splitPos m (.inl z)))
  let gR (z : Row m) := value (f (splitPos m (.inr (turn b z.1,z.2))))
  have hl z : f (splitPos m (.inl z)) = Sum.inl (gL z) := by
    have h := hf (splitPos m (.inl z))
    change _ = decide (2*z.2.val % 2 = 0) at h
    cases e : f (splitPos m (.inl z)) with
    | inl x => simp [gL,e,value]
    | inr x => simp [e] at h
  have hr (j q) : f (splitPos m (.inr (j,q))) = Sum.inr (gR (turn b j,q)) := by
    have h := hf (splitPos m (.inr (j,q)))
    change _ = decide ((2*q.val+1) % 2 = 0) at h
    cases e : f (splitPos m (.inr (j,q))) with
    | inl x => simp [e] at h
    | inr x => simp [gR,e,value,turn_twice]
  have card : Fintype.card (Row m) = Fintype.card (Fin (2*m+1+1)) := by
    simp [Row,Fintype.card_prod]
    omega
  have iL : Function.Injective gL := by
    intro z z' h
    exact Sum.inl.inj ((splitPos m).injective (f.injective
      ((hl z).trans ((congrArg Sum.inl h).trans (hl z').symm))))
  have iR : Function.Injective gR := by
    rintro ⟨j,q⟩ ⟨j',q'⟩ h
    have eq : f (splitPos m (.inr (turn b j,q))) = f (splitPos m (.inr (turn b j',q'))) := by
      rw [hr,hr,turn_twice,turn_twice,h]
    have eq' := Sum.inr.inj ((splitPos m).injective (f.injective eq))
    obtain ⟨ej,eq⟩ := Prod.mk.inj eq'
    exact Prod.ext ((turn b).injective ej) eq
  let eL := Equiv.ofBijective gL ((Fintype.bijective_iff_injective_and_card _).2 ⟨iL,card⟩)
  let eR := Equiv.ofBijective gR ((Fintype.bijective_iff_injective_and_card _).2 ⟨iR,card⟩)
  have pinL j : eL (startRow m j) = terminals s l hsl j :=
    Sum.inl.inj ((hl (startRow m j)).symm.trans (hs j))
  have pinR j : eR (endRow m j) = terminals t r htr j := by
    have e := (hr (turn b j) (Fin.last m)).symm.trans (ht (turn b j))
    change gR (j,Fin.last m) = terminals t r htr j
    simpa only [turn_twice,Sum.inr.injEq] using e
  let w : Labels s l t r hsl htr := (b,⟨eL,pinL⟩,⟨eR,pinR⟩)
  refine ⟨w, Equiv.ext fun p => ?_⟩
  obtain ⟨z,rfl⟩ := (splitPos m).surjective p
  rcases z with z | ⟨j,q⟩
  · rw [walk_left]
    exact (hl z).symm
  · rw [walk_right]
    exact (hr j q).symm

def PairPaths {m : ℕ} (s l t r : Fin (2*m+1+1)) (D : Finset (E (2*m+1+1))) : Prop :=
  D.card = 2*(2*m+1) ∧ ∃ f : Walk m,
    f (0,0) = Sum.inl s ∧ f (1,0) = Sum.inl l ∧
    ((f (0,Fin.last (2*m+1)) = Sum.inr t ∧ f (1,Fin.last (2*m+1)) = Sum.inr r) ∨
     (f (0,Fin.last (2*m+1)) = Sum.inr r ∧ f (1,Fin.last (2*m+1)) = Sum.inr t)) ∧
    Traverses D f

theorem graph_pair {m : ℕ} {s l t r : Fin (2*m+1+1)} {hsl : s ≠ l} {htr : t ≠ r}
    (w : Labels s l t r hsl htr) : PairPaths s l t r (graph (walk w)) := by
  obtain ⟨hc,hf⟩ := graph_spec (walk w) (walk_sides w)
  refine ⟨hc,walk w,walk_start w 0,walk_start w 1,?_,hf⟩
  have h0 := walk_end w 0
  have h1 := walk_end w 1
  cases hh : w.1 <;> simp [hh,turn,terminals] at h0 h1 <;> tauto

theorem graph_bij {m : ℕ} {s l t r : Fin (2*m+1+1)} (hsl : s ≠ l) (htr : t ≠ r) :
    Function.Bijective (fun w : Labels s l t r hsl htr =>
      (⟨graph (walk w),graph_pair w⟩ : {D // PairPaths s l t r D})) := by
  constructor
  · intro w w' h
    have g := congrArg Subtype.val h
    change graph (walk w) = graph (walk w') at g
    obtain ⟨hc,hf⟩ := graph_spec _ (walk_sides w)
    have hf' := (graph_spec _ (walk_sides w')).2
    rw [← g] at hf'
    exact walk_injective (traversal_unique _ _ _ hc hf hf'
      (fun j => by rw [walk_start,walk_start])).symm
  · rintro ⟨D,hD⟩
    obtain ⟨hc,f,h0,h1,ht,hf⟩ := hD
    have hs (j : Fin 2) : f (j,0) = Sum.inl (terminals s l hsl j) := by
      fin_cases j <;> assumption
    have sides := sides_of_traversal D f hf fun j => by rw [hs]; rfl
    have ends : ∃ b, ∀ j, f (j,Fin.last (2*m+1)) = Sum.inr (terminals t r htr (turn b j)) := by
      rcases ht with ⟨a,b⟩ | ⟨a,b⟩
      · exact ⟨false, Fin.forall_fin_two.2 ⟨a,b⟩⟩
      · exact ⟨true, Fin.forall_fin_two.2 ⟨a,b⟩⟩
    obtain ⟨b,hb⟩ := ends
    obtain ⟨w,hw⟩ := classify hsl htr f b sides hs hb
    exact ⟨w,Subtype.ext (by change graph (walk w) = D; rw [hw]; exact graph_eq D f hf hc)⟩

theorem count_paths {m : ℕ} {s l t r : Fin (2*m+1+1)} (hsl : s ≠ l) (htr : t ≠ r)
    [DecidablePred (PairPaths s l t r)] :
    (univ.filter (PairPaths s l t r)).card = 2*((2*m+1+1-2).factorial)^2 := by
  classical
  have he := Equiv.ofBijective _ (graph_bij hsl htr)
  calc
    _ = Nat.card {D // PairPaths s l t r D} := by
      rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    _ = _ := (Nat.card_congr he).symm.trans (labels_card s l t r hsl htr)

end SpanningPathFrame

end

section

namespace SpanningPathFrame
open Finset

def Good {n : ℕ} (s t : Fin n) (D : Finset (E n)) : Prop :=
  ∃ (c p : Fin 3) (left right : Fin n → Fin 3), c ≠ p ∧ left s ≠ p ∧ right t ≠ p ∧
    (∀ i, left i ≠ c ∧ right i ≠ c) ∧ ∀ e ∈ D, left e.1 ≠ right e.2

private theorem alternate : ∀ c p a b : Fin 3, c ≠ p → a ≠ c → b ≠ c → a ≠ b →
    (b = p ↔ a ≠ p) := by decide

theorem good_walk {m : ℕ} {s l t r : Fin (2*m+1+1)} {hsl : s ≠ l} {htr : t ≠ r}
    (w : Labels s l t r hsl htr) : Good s t (graph (walk w)) ↔ w.1 = true := by
  let f := walk w
  let D := graph f
  have hs : f (0,0) = Sum.inl s := walk_start w 0
  obtain ⟨hc,hf⟩ := graph_spec f (walk_sides w)
  constructor
  · rintro ⟨c,p,L,R,cp,hL,hR,hn,he⟩
    by_contra hh
    have h : w.1 = false := by cases e : w.1 <;> simp_all
    have ht : f (0,Fin.last (2*m+1)) = Sum.inr t := by
      rw [show f = walk w from rfl,walk_end,h]
      rfl
    let C : Node (2*m+1+1) → Fin 3 := Sum.elim L R
    have nc (x : Node (2*m+1+1)) : C x ≠ c := by
      cases x with
      | inl i => exact (hn i).1
      | inr i => exact (hn i).2
    have alt (z : Step (2*m+1)) :
        C (f (after z)) = p ↔ C (f (before z)) ≠ p := by
      apply alternate c p _ _ cp (nc _) (nc _)
      obtain ⟨e,hem,⟨a,b⟩ | ⟨a,b⟩⟩ := hf z
      · rw [a,b]
        exact he e hem
      · rw [a,b]
        exact (he e hem).symm
    have prop : ∀ q (hq : q ≤ 2*m+1), (C (f (0,⟨q,by omega⟩)) = p ↔ q % 2 = 1) := by
      intro q
      induction q with
      | zero => intro _; rw [show (⟨0,_⟩ : Fin (2*m+1+1)) = 0 from rfl,hs]; simpa [C] using hL
      | succ q ih =>
        intro hq
        let z : Step (2*m+1) := (0,⟨q,by omega⟩)
        have hprev : C (f (before z)) = p ↔ q % 2 = 1 := ih (by omega)
        change C (f (after z)) = p ↔ (q+1) % 2 = 1
        rw [alt,ne_eq,hprev]
        omega
    have contradiction := (prop (2*m+1) le_rfl).2 (by omega)
    change C (f (0,Fin.last (2*m+1))) = p at contradiction
    rw [ht] at contradiction
    exact hR contradiction
  · intro hh
    have ht : f (1,Fin.last (2*m+1)) = Sum.inr t := by
      rw [show f = walk w from rfl,walk_end,hh]
      rfl
    let L := fun i => if (f.symm (Sum.inl i)).1 = 0 then (0 : Fin 3) else 1
    let R := fun i => if (f.symm (Sum.inr i)).1 = 0 then (1 : Fin 3) else 0
    refine ⟨2,1,L,R,by decide,?_,?_,?_,?_⟩
    · simp [L,← hs]
    · simp [R,← ht]
    · intro i
      dsimp only [L,R]
      split <;> split <;> decide
    · intro e he
      have h := (all_edges D f hc hf e he).1
      simp only [L,R,h]
      split <;> decide

noncomputable def trueLabels {m : ℕ} {s l t r : Fin (2*m+1+1)} (hsl : s ≠ l) (htr : t ≠ r) :
    {w : Labels s l t r hsl htr // w.1 = true} ≃
      Label (startRow m) (terminals s l hsl) × Label (endRow m) (terminals t r htr) where
  toFun w := w.1.2
  invFun z := ⟨(true,z),rfl⟩
  left_inv := by rintro ⟨⟨b,z⟩,hb⟩; change b = true at hb; subst b; rfl
  right_inv _ := rfl

theorem balanced_paths {m : ℕ} {s l t r : Fin (2*m+1+1)} (hsl : s ≠ l) (htr : t ≠ r)
    [DecidablePred (PairPaths s l t r)] [DecidablePred (Good s t)] :
    2*((univ.filter (PairPaths s l t r)).filter (Good s t)).card =
      (univ.filter (PairPaths s l t r)).card := by
  classical
  let e := Equiv.ofBijective _ (graph_bij hsl htr)
  let es := e.subtypeEquiv (p := fun w => w.1 = true) (q := fun D => Good s t D.1)
    fun w => (good_walk w).symm
  have c1 : ((univ.filter (PairPaths s l t r)).filter (Good s t)).card =
      Nat.card {D : {D // PairPaths s l t r D} // Good s t D.1} := by
    let T := (univ.filter (PairPaths s l t r)).filter (Good s t)
    let eg : ↥T ≃ {D : {D // PairPaths s l t r D} // Good s t D.1} :=
      { toFun := fun x => ⟨⟨x.1,(mem_filter.1 (mem_filter.1 x.2).1).2⟩,(mem_filter.1 x.2).2⟩
        invFun := fun x => ⟨x.1.1,mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _,x.1.2⟩,x.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (show T.card = Nat.card ↥T by simp).trans (Nat.card_congr eg)
  have c2 : (univ.filter (PairPaths s l t r)).card = Nat.card (Labels s l t r hsl htr) :=
    (count_paths hsl htr).trans (labels_card s l t r hsl htr).symm
  rw [c1,c2,← Nat.card_congr es,Nat.card_congr (trueLabels hsl htr)]
  rw [Nat.card_prod (α := Bool)]
  simp

end SpanningPathFrame

end

section

theorem SpanningPathFrame.posted_counts : (letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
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
  F.card = 2*((n-2).factorial)^2 ∧ 2*(F.filter good).card = F.card) := by
  intro m len n V E s l t r hsl htr F good
  classical
  let A := Finset.univ.filter (PairPaths s l t r)
  have eq : F = A := by
    ext D
    simp only [F,A,Finset.mem_filter,Finset.mem_univ,true_and, PairPaths,Traverses,
      Prod.forall, Joins, before, after,len]
    rfl
  rw [eq]
  exact ⟨count_paths hsl htr,balanced_paths hsl htr⟩

end

section

namespace SpanningPathGadget

def sgB : Bool → Bool → Bool → List ℕ
  | false, false, false => [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 3, 1, 17, 8, 10, 5, 7, 12]
  | false, false, true => [34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 6, 4, 16, 15, 14, 0, 2, 9, 11, 46, 47, 13]
  | false, true, false => [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 3, 1, 17, 8, 11, 46, 47, 13]
  | false, true, true => [34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 6, 4, 16, 15, 14, 0, 2, 9, 10, 5, 7, 12]
  | true, false, false => [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 3, 0, 14, 15, 16, 4, 7, 12]
  | true, false, true => [34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 6, 5, 10, 8, 17, 1, 2, 9, 11, 46, 47, 13]
  | true, true, false => [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 3, 0, 14, 15, 16, 4, 7, 12]
  | true, true, true => [34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 6, 5, 10, 9, 2, 1, 17, 8, 11, 46, 47, 13]

abbrev Slot := Bool × Fin 24

def node (x y j : Bool) (p : ℕ) : ℕ :=
  if p = 0 then 48+j.toNat else (sgB x y j).getD (p-1) 50

def edge (x y : Bool) (z : Slot) : ℕ × ℕ :=
  let a := node x y z.1 z.2.val
  let b := node x y z.1 (z.2.val+1)
  if z.2.val % 2 = 0 then (a,b) else (b,a)

def inSquare (e : ℕ × ℕ) : Bool :=
  decide (e.1 < 12 ∧ e.2 < 12 ∧ e.1 / 4 = e.2 / 4 ∧ e.1 % 4 < 2 ∧ 2 ≤ e.2 % 4)

def baseKey (e : ℕ × ℕ) : ℕ × ℕ :=
  if inSquare e then (e.1,4*(e.1/4)+2+e.1 % 2) else e

theorem exact_sockets : ∀ (x y : Bool) (z : Slot), ∃ j : Slot, baseKey (edge x y z) = edge false false j := by
  decide +kernel

theorem keys_injective : ∀ (x y : Bool) (a b : Slot),
    baseKey (edge x y a) = baseKey (edge x y b) → a = b := by decide +kernel

theorem traversal : ∀ (x y b : Bool), node x y b 0 = 48+b.toNat ∧
    node x y b 24 = 12+(xor b (!x && y)).toNat := by decide

noncomputable def socket (x y : Bool) : Equiv.Perm Slot := by
  let f := fun z => Classical.choose (exact_sockets x y z)
  have hf (z : Slot) : baseKey (edge x y z) = edge false false (f z) := Classical.choose_spec (exact_sockets x y z)
  have hi : Function.Injective f := by
    intro a b eq
    exact keys_injective x y a b ((hf a).trans ((congrArg (edge false false) eq).trans (hf b).symm))
  exact Equiv.ofBijective f ((Finite.injective_iff_bijective).1 hi)

theorem socket_spec (x y : Bool) (z : Slot) :
    baseKey (edge x y z) = edge false false (socket x y z) := Classical.choose_spec (exact_sockets x y z)

end SpanningPathGadget

end

section

namespace SpanningPathGadget

def port : Fin 3 → Bool → Slot
  | 0,false => (true,18)
  | 0,true => (false,17)
  | 1,false => (true,13)
  | 1,true => (false,22)
  | 2,false => (false,20)
  | 2,true => (true,20)

def phase (a : Fin 3 → Bool) (z : Slot) : Slot :=
  if z = port 0 false then port 0 (a 0)
  else if z = port 0 true then port 0 (!(a 0))
  else if z = port 1 false then port 1 (a 1)
  else if z = port 1 true then port 1 (!(a 1))
  else if z = port 2 false then port 2 (a 2)
  else if z = port 2 true then port 2 (!(a 2))
  else z

theorem phase_port : ∀ (a : Fin 3 → Bool) (i : Fin 3) (j : Bool),
    phase a (port i j) = port i (xor j (a i)) := by decide +kernel

theorem phase_comp : ∀ (a b : Fin 3 → Bool) (z : Slot),
    phase b (phase a z) = phase (fun i => xor (a i) (b i)) z := by decide +kernel

theorem phase_zero : ∀ z, phase (fun _ => false) z = z := by decide +kernel

def phaseEquiv (a : Fin 3 → Bool) : Equiv.Perm Slot where
  toFun := phase a
  invFun := phase a
  left_inv := fun z => by rw [phase_comp]; simpa using phase_zero z
  right_inv := fun z => by rw [phase_comp]; simpa using phase_zero z

def controls (x y : Bool) (i : Fin 3) := if i = 2 then y else x

theorem socket_formula : ∀ (x y : Bool) (z t : Slot), baseKey (edge x y z) = edge false false t →
    edge x y z = ((edge false false t).1,(edge false false (phase (controls x y) t)).2) := by
  decide +kernel

theorem socket_endpoints (x y : Bool) (z : Slot) :
    edge x y z = ((edge false false (socket x y z)).1,
      (edge false false (phase (controls x y) (socket x y z))).2) :=
  socket_formula x y z _ (socket_spec x y z)

theorem read_ports : ∀ (g : Fin 3) (a : Bool),
    edge false false (port g a) = (4*g.val+a.toNat,4*g.val+2+a.toNat) := by decide +kernel

theorem static_phase {z : Slot} (h : ∀ g a, z ≠ port g a) (v : Fin 3 → Bool) : phase v z = z := by
  simp [phase,h]

end SpanningPathGadget

end

section

namespace SpanningPathShares
open Finset

abbrev Bit := ZMod 2

def force {ι : Type} [Fintype ι] [DecidableEq ι] (pivot : ι) (p : Bit) (w : ι → Bit) : ι → Bit :=
  Function.update w pivot (p-∑ j ∈ univ.erase pivot, w j)

theorem off_pivot {ι : Type} [Fintype ι] [DecidableEq ι] {pivot j : ι} (h : j ≠ pivot)
    (p : Bit) (w : ι → Bit) : force pivot p w j = w j := by simp [force,h]

theorem sum_force {ι : Type} [Fintype ι] [DecidableEq ι] (pivot : ι) (p : Bit) (w : ι → Bit) :
    ∑ j, force pivot p w j = p := by
  rw [← add_sum_erase univ _ (mem_univ pivot)]
  have e : (∑ j ∈ univ.erase pivot, force pivot p w j) = ∑ j ∈ univ.erase pivot, w j :=
    sum_congr rfl fun j hj => off_pivot (mem_erase.mp hj).1 _ _
  rw [e]
  simp [force]

theorem fiber_iff {ι : Type} [Fintype ι] [DecidableEq ι] (pivot : ι) (p : Bit) (v w : ι → Bit)
    (hv : ∑ j, v j = p) : force pivot p w = v ↔ ∀ j, j ≠ pivot → w j = v j := by
  constructor
  · intro h j hj
    simpa only [off_pivot hj] using congrFun h j
  · intro h
    funext j
    by_cases hj : j = pivot
    · subst j
      have e := sum_congr (s₁ := univ.erase pivot) rfl fun i hi => h i (mem_erase.mp hi).1
      have hv' := add_sum_erase univ v (mem_univ pivot)
      rw [force, Function.update_self, e, ← hv, ← hv']
      abel
    · exact (off_pivot hj _ _).trans (h j hj)

end SpanningPathShares

end

section

namespace SpanningPathStretch
open Finset
open SpanningPathShares

def partialParity {n : ℕ} (w : Fin n → Bit) (t : ℕ) := ∑ j : Fin n with j.val < t, w j

theorem prefix_step {n : ℕ} (w : Fin n → Bit) (t : Fin n) :
    partialParity w (t.val+1) = partialParity w t.val + w t := by
  have hi : (univ.filter fun j : Fin n => j.val < t.val+1) =
      insert t (univ.filter fun j : Fin n => j.val < t.val) := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff]
    omega
  simp only [partialParity,hi]
  rw [sum_insert (by simp)]
  abel

theorem prefix_zero {n : ℕ} (w : Fin n → Bit) : partialParity w 0 = 0 := by simp [partialParity]
theorem prefix_all {n : ℕ} (w : Fin n → Bit) : partialParity w n = ∑ j, w j := by simp [partialParity]

end SpanningPathStretch

end

section

namespace SpanningPathBlock
open SpanningPathGadget SpanningPathShares SpanningPathStretch

private theorem node_lt : ∀ (x y : Bool) (z : Slot), node x y z.1 (z.2.val+1) < 48 := by decide +kernel
private theorem node_inj : ∀ (x y : Bool) (a b : Slot),
    node x y a.1 (a.2.val+1) = node x y b.1 (b.2.val+1) → a = b := by decide +kernel

noncomputable def baseNodes (x y : Bool) : Slot ≃ Fin 48 := by
  let f (z : Slot) : Fin 48 := ⟨node x y z.1 (z.2.val+1), node_lt x y z⟩
  have hf : Function.Injective f := fun a b h => node_inj x y a b (congrArg Fin.val h)
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).2 ⟨hf,by decide⟩)

def bit (a : Bit) : Bool := decide (a ≠ 0)

private theorem bit_add : ∀ a b : Bit, bit (a+b) = xor (bit a) (bit b) := by decide

abbrev Word (t : ℕ) := Fin 3 → Fin (t+1) → Bit

def phaseAt {t : ℕ} (w : Word t) (i : ℕ) := fun g => bit (partialParity (w g) i)
def shareAt {t : ℕ} (w : Word t) (i : Fin (t+1)) := fun g => bit (w g i)

theorem phase_step {t : ℕ} (w : Word t) (i : Fin (t+1)) (z : Slot) :
    phase (phaseAt w (i.val+1)) z = phase (shareAt w i) (phase (phaseAt w i.val) z) := by
  rw [phase_comp]
  congr 1
  funext g
  exact (congrArg bit (prefix_step (w g) i)).trans (bit_add _ _)

theorem phase_start {t : ℕ} (w : Word t) (z : Slot) : phase (phaseAt w 0) z = z := by
  have h : phaseAt w 0 = fun _ => false := by funext; simp [phaseAt,bit,prefix_zero]
  rw [h,phase_zero]

def reflect {t : ℕ} (z : Slot) (r : Fin t) := if z.2.val % 2 = 0 then r else r.rev

theorem reflect_twice {t : ℕ} (z : Slot) (r : Fin t) : reflect z (reflect z r) = r := by
  by_cases h : z.2.val % 2 = 0 <;> simp [reflect,h]

abbrev Vert (t : ℕ) := Fin 48 ⊕ (Fin (2*t) × Slot)
abbrev Loc (t : ℕ) := Slot × Option (Fin (2*t))

noncomputable def visit {t : ℕ} (x y : Bool) (w : Word t) : Loc t ≃ Vert t where
  toFun := fun u => match u.2 with
    | none => Sum.inl (baseNodes x y u.1)
    | some r =>
      let q := reflect u.1 r
      Sum.inr (q,phase (phaseAt w (q.val/2+1)) (socket x y u.1))
  invFun := fun h => match h with
    | Sum.inl v => ((baseNodes x y).symm v, none)
    | Sum.inr (q,s) =>
      let z := (socket x y).symm ((phaseEquiv (phaseAt w (q.val/2+1))).symm s)
      (z,some (reflect z q))
  left_inv := by
    rintro ⟨z,_|r⟩
    · simp
    · dsimp only
      let q := reflect z r
      have h (p : Fin (2*t)) : (phaseEquiv (phaseAt w (p.val/2+1))).symm
          (phase (phaseAt w (p.val/2+1)) (socket x y z)) = socket x y z :=
        Equiv.symm_apply_apply _ _
      rw [h,Equiv.symm_apply_apply,reflect_twice]
  right_inv := by
    rintro (v|⟨q,s⟩)
    · simp
    · dsimp only
      rw [reflect_twice,Equiv.apply_symm_apply]
      exact congrArg (fun a => Sum.inr (q,a)) ((phaseEquiv _).apply_symm_apply s)

end SpanningPathBlock

end

section

namespace SpanningPathBlock
open Finset SpanningPathGadget SpanningPathShares SpanningPathStretch

abbrev Raw (t : ℕ) := ℕ ⊕ (Fin (2*t) × Slot)
abbrev Arc (t : ℕ) := Raw t × Raw t

def leftAt {t : ℕ} (i : Fin (t+1)) (z : Slot) : Raw t :=
  if h : i.val = 0 then .inl (edge false false z).1
  else .inr (⟨2*i.val-1,by have := i.isLt; omega⟩,z)

def rightAt {t : ℕ} (i : Fin (t+1)) (z : Slot) : Raw t :=
  if h : i.val = t then .inl (edge false false z).2
  else .inr (⟨2*i.val,by have := i.isLt; omega⟩,z)

def matchLayer {t : ℕ} (w : Word t) (i : Fin (t+1)) : Finset (Arc t) :=
  univ.image fun z => (leftAt i z,rightAt i (phase (shareAt w i) z))

def connectorLayer {t : ℕ} (i : Fin t) : Finset (Arc t) :=
  univ.image fun z => (leftAt i.succ z,rightAt i.castSucc z)

def localEdges {t : ℕ} (w : Word t) : Finset (Arc t) :=
  univ.biUnion (matchLayer w) ∪ univ.biUnion (connectorLayer (t := t))

def along {t : ℕ} (w : Word t) (z : Slot) (p : Fin (2*t+2)) : Raw t :=
  if h0 : p.val = 0 then .inl (edge false false z).1
  else if h1 : p.val = 2*t+1 then .inl (edge false false (phase (phaseAt w (t+1)) z)).2
  else .inr (⟨p.val-1,by have := p.isLt; omega⟩,phase (phaseAt w ((p.val-1)/2+1)) z)

theorem along_even {t : ℕ} (w : Word t) (z : Slot) (i : Fin (t+1)) :
    along w z ⟨2*i.val,by have := i.isLt; omega⟩ = leftAt i (phase (phaseAt w i.val) z) := by
  by_cases h : i.val=0
  · simp [along,leftAt,h,phase_start]
  · have hn : 2*i.val ≠ 0 := by omega
    have he : 2*i.val ≠ 2*t+1 := by omega
    have hq : (2*i.val-1)/2+1 = i.val := by omega
    simp [along,leftAt,h,hn,he,hq]

theorem along_odd {t : ℕ} (w : Word t) (z : Slot) (i : Fin (t+1)) :
    along w z ⟨2*i.val+1,by have := i.isLt; omega⟩ = rightAt i (phase (phaseAt w (i.val+1)) z) := by
  by_cases h : i.val=t
  · simp [along,rightAt,h]
  · simp [along,rightAt,h]

theorem along_edge {t : ℕ} (w : Word t) (z : Slot) (i : Fin (2*t+1)) :
    (along w z i.castSucc,along w z i.succ) ∈ localEdges w ∨
      (along w z i.succ,along w z i.castSucc) ∈ localEdges w := by
  by_cases he : i.val % 2 = 0
  · let j : Fin (t+1) := ⟨i.val/2,by have := i.isLt; omega⟩
    have h0 : i.castSucc = (⟨2*j.val,by have := j.isLt; omega⟩ : Fin (2*t+2)) := Fin.ext (by dsimp [j]; omega)
    have h1 : i.succ = (⟨2*j.val+1,by have := j.isLt; omega⟩ : Fin (2*t+2)) := Fin.ext (by dsimp [j]; omega)
    rw [h0,h1,along_even,along_odd,phase_step]
    exact Or.inl (mem_union_left _ (mem_biUnion.mpr ⟨j,mem_univ _,
      mem_image_of_mem _ (mem_univ (phase (phaseAt w j.val) z))⟩))
  · let j : Fin t := ⟨i.val/2,by have := i.isLt; omega⟩
    have h0 : i.castSucc = (⟨2*j.castSucc.val+1,by have := j.isLt; dsimp; omega⟩ : Fin (2*t+2)) :=
      Fin.ext (by dsimp [j]; omega)
    have h1 : i.succ = (⟨2*j.succ.val,by have := j.isLt; dsimp; omega⟩ : Fin (2*t+2)) :=
      Fin.ext (by dsimp [j]; omega)
    rw [h0,h1,along_even,along_odd]
    exact Or.inr (mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,
      mem_image_of_mem _ (mem_univ (phase (phaseAt w (j.val+1)) z))⟩))

theorem along_ports {t : ℕ} (w : Word t) (z : Slot) :
    along w z 0 = .inl (edge false false z).1 ∧
    along w z (Fin.last (2*t+1)) = .inl (edge false false (phase (phaseAt w (t+1)) z)).2 := by
  simp [along]

theorem routing_ports {t : ℕ} (w : Word t) (x y : Bool) (h : phaseAt w (t+1) = controls x y)
    (z : Slot) : along w (socket x y z) 0 = .inl (edge x y z).1 ∧
      along w (socket x y z) (Fin.last (2*t+1)) = .inl (edge x y z).2 := by
  obtain ⟨a,b⟩ := along_ports w (socket x y z)
  rw [h] at b
  have e := socket_endpoints x y z
  exact ⟨a.trans (congrArg (fun q : ℕ × ℕ => Sum.inl q.1) e).symm,
    b.trans (congrArg (fun q : ℕ × ℕ => Sum.inl q.2) e).symm⟩

end SpanningPathBlock

end

section

namespace SpanningPathBlock
open SpanningPathGadget

def raw {t : ℕ} : Vert t → Raw t := Sum.map Fin.val id

def tailLoc {t : ℕ} (r : Fin (2*t+1)) : Option (Fin (2*t)) :=
  if h : r.val < 2*t then some ⟨r.val,h⟩ else none

def tailEquiv (t : ℕ) : Fin (2*t+1) ≃ Option (Fin (2*t)) where
  toFun := tailLoc
  invFun := fun x => x.elim (Fin.last (2*t)) Fin.castSucc
  left_inv := by
    intro x
    unfold tailLoc
    split
    · rfl
    · apply Fin.ext
      change 2*t = x.val
      have := x.isLt
      omega
  right_inv := by
    rintro (_|x) <;> simp [tailLoc]

noncomputable def cell {t : ℕ} (w : Word t) (x y : Bool) (z : Slot) (d : Fin (2*t+2)) : Raw t :=
  along w (socket x y z) (if z.2.val % 2 = 0 then d else d.rev)

theorem cell_ports {t : ℕ} (w : Word t) (x y : Bool) (h : phaseAt w (t+1) = controls x y)
    (z : Slot) : cell w x y z 0 = .inl (node x y z.1 z.2.val) ∧
      cell w x y z (Fin.last (2*t+1)) = .inl (node x y z.1 (z.2.val+1)) := by
  obtain ⟨a,b⟩ := routing_ports w x y h z
  by_cases hz : z.2.val % 2 = 0
  · simpa only [cell,hz,ite_true,Fin.rev_zero,Fin.rev_last,edge] using And.intro a b
  · simpa only [cell,hz,ite_false,Fin.rev_zero,Fin.rev_last,edge] using And.intro b a

theorem cell_edge {t : ℕ} (w : Word t) (x y : Bool) (z : Slot) (i : Fin (2*t+1)) :
    (cell w x y z i.castSucc,cell w x y z i.succ) ∈ localEdges w ∨
    (cell w x y z i.succ,cell w x y z i.castSucc) ∈ localEdges w := by
  by_cases hz : z.2.val % 2 = 0
  · simpa only [cell,hz,ite_true] using along_edge w (socket x y z) i
  · have h := (along_edge w (socket x y z) i.rev).symm
    simpa only [cell,hz,ite_false,Fin.rev_castSucc,Fin.rev_succ] using h

theorem cell_visit {t : ℕ} (w : Word t) (x y : Bool) (hp : phaseAt w (t+1) = controls x y)
    (z : Slot) (r : Fin (2*t+1)) :
    cell w x y z r.succ = raw (visit x y w (z,tailLoc r)) := by
  by_cases hr : r.val < 2*t
  · let d : Fin (2*t) := ⟨r.val,hr⟩
    have htail : tailLoc r = some d := by simp [tailLoc,hr,d]
    rw [htail]
    change cell w x y z r.succ = .inr (reflect z d,phase (phaseAt w ((reflect z d).val/2+1)) (socket x y z))
    by_cases hz : z.2.val % 2 = 0
    · have hn : r.val ≠ 2*t := by omega
      simp [cell,hz,reflect,along,d,hn]
    · have hr0 : (r.succ.rev).val ≠ 0 := by simp [Fin.rev]; omega
      have hr1 : (r.succ.rev).val ≠ 2*t+1 := by simp [Fin.rev]; omega
      have eq : (r.succ.rev).val - 1 = d.rev.val := by simp [Fin.rev,d]; omega
      simp only [cell,hz,ite_false,along,hr0,hr1,reflect,eq,dite_false]
  · have hlast : r.succ = Fin.last (2*t+1) := by apply Fin.ext; have := r.isLt; change r.val+1 = 2*t+1; omega
    rw [hlast,(cell_ports w x y hp z).2]
    simp only [tailLoc,hr,dite_false]
    rfl

def FullLoc (t : ℕ) := Bool × Fin (24*(2*t+1))

noncomputable def fullVisit {t : ℕ} (w : Word t) (x y : Bool) : FullLoc t ≃ Vert t :=
  ((Equiv.refl Bool).prodCongr finProdFinEquiv.symm).trans
    ((Equiv.prodAssoc Bool (Fin 24) (Fin (2*t+1))).symm.trans
      (((Equiv.refl Slot).prodCongr (tailEquiv t)).trans (visit x y w)))

theorem visit_index {t : ℕ} (w : Word t) (x y : Bool) (hp : phaseAt w (t+1) = controls x y)
    (j : Bool) (q : Fin 24) (r : Fin (2*t+1)) :
    raw (fullVisit w x y (j,finProdFinEquiv (q,r))) = cell w x y (j,q) r.succ := by
  change raw (visit x y w ((j,(finProdFinEquiv.symm (finProdFinEquiv (q,r))).1),
    tailLoc ((finProdFinEquiv.symm (finProdFinEquiv (q,r))).2))) = _
  rw [Equiv.symm_apply_apply]
  exact (cell_visit w x y hp (j,q) r).symm

end SpanningPathBlock

end

section

namespace SpanningPathWhole
open SpanningPathBlock SpanningPathGadget

abbrev width (t : ℕ) := 24*(2*t+1)
abbrev Length (k t pad : ℕ) := k*width t + pad
abbrev Time (k t pad : ℕ) := Option ((Fin k × Fin (width t)) ⊕ Fin pad)
abbrev Site (k t pad : ℕ) := Bool ⊕ ((Fin k × Vert t) ⊕ (Bool × Fin pad))

def times (k t pad : ℕ) : Fin (Length k t pad+1) ≃ Time k t pad :=
  (finSuccEquiv _).trans ((finSumFinEquiv.symm.trans
    (finProdFinEquiv.symm.sumCongr (Equiv.refl _))).optionCongr)

def within {k t pad : ℕ} (i : Fin k) (q : Fin (width t)) : Fin (Length k t pad+1) :=
  ((finProdFinEquiv (i,q)).castAdd pad).succ
def padding {k t pad : ℕ} (q : Fin pad) : Fin (Length k t pad+1) :=
  (q.natAdd (k*width t)).succ

theorem time_start {k t pad : ℕ} : times k t pad 0 = none := by simp [times]
theorem time_within {k t pad : ℕ} (i : Fin k) (q : Fin (width t)) :
    times k t pad (within i q) = some (.inl (i,q)) := by
  change Option.map _ (finSuccEquiv _ ((finProdFinEquiv (i,q)).castAdd pad).succ) = _
  rw [finSuccEquiv_succ,Option.map_some]
  change some (Sum.map finProdFinEquiv.symm id (finSumFinEquiv.symm ((finProdFinEquiv (i,q)).castAdd pad))) = _
  rw [finSumFinEquiv_symm_apply_castAdd]
  change some (Sum.inl (finProdFinEquiv.symm (finProdFinEquiv (i,q))) : (Fin k × Fin (width t)) ⊕ Fin pad) = _
  rw [Equiv.symm_apply_apply]
theorem time_padding {k t pad : ℕ} (q : Fin pad) :
    times k t pad (padding q) = some (.inr q) := by
  change Option.map _ (finSuccEquiv _ (q.natAdd (k*width t)).succ) = _
  rw [finSuccEquiv_succ,Option.map_some]
  change some (Sum.map finProdFinEquiv.symm id (finSumFinEquiv.symm (q.natAdd (k*width t)))) = _
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

def carry {k : ℕ} (x y : Fin k → Bool) : ℕ → Bool
  | 0 => false
  | i+1 => xor (carry x y i) (if h : i<k then !(x ⟨i,h⟩) && y ⟨i,h⟩ else false)

theorem carry_step {k : ℕ} (x y : Fin k → Bool) (i : Fin k) :
    carry x y (i.val+1) = xor (carry x y i.val) (!(x i) && y i) := by simp [carry,i.isLt]

def swapRail (s : Bool) : Equiv.Perm Bool where
  toFun := fun b => xor b s
  invFun := fun b => xor b s
  left_inv := by cases s <;> decide
  right_inv := by cases s <;> decide

noncomputable def visits {k t pad : ℕ} (x y : Fin k → Bool) (w : Fin k → Word t) :
    Bool × Time k t pad ≃ Site k t pad where
  toFun := fun a => match a.2 with
    | none => .inl a.1
    | some (.inl (i,q)) => .inr (.inl (i,fullVisit (w i) (x i) (y i) (swapRail (carry x y i.val) a.1,q)))
    | some (.inr q) => .inr (.inr (swapRail (carry x y k) a.1,q))
  invFun := fun a => match a with
    | .inl b => (b,none)
    | .inr (.inl (i,v)) =>
      let z := (fullVisit (w i) (x i) (y i)).symm v
      ((swapRail (carry x y i.val)).symm z.1,some (.inl (i,z.2)))
    | .inr (.inr (b,q)) => ((swapRail (carry x y k)).symm b,some (.inr q))
  left_inv := by
    rintro ⟨b,_|(⟨i,q⟩|q)⟩ <;> simp
    have e := (fullVisit (w i) (x i) (y i)).symm_apply_apply ((swapRail (carry x y i.val) b,q) : FullLoc t)
    rw [e]
    simp
  right_inv := by
    rintro (b | (⟨i,v⟩ | ⟨b,q⟩)) <;> simp
    exact (fullVisit (w i) (x i) (y i)).apply_symm_apply v

noncomputable def walk {k t pad : ℕ} (x y : Fin k → Bool) (w : Fin k → Word t) :
    Bool × Fin (Length k t pad+1) ≃ Site k t pad :=
  ((Equiv.refl Bool).prodCongr (times k t pad)).trans (visits x y w)

theorem start {k t pad : ℕ} (x y : Fin k → Bool) (w : Fin k → Word t) (b : Bool) :
    walk (pad := pad) x y w (b,0) = .inl b := by
  change visits x y w (b,times k t pad 0) = _
  rw [time_start]; rfl

theorem inside {k t pad : ℕ} (x y : Fin k → Bool) (w : Fin k → Word t) (b : Bool)
    (i : Fin k) (q : Fin (width t)) :
    walk (pad := pad) x y w (b,within i q) =
      .inr (.inl (i,fullVisit (w i) (x i) (y i) (xor b (carry x y i.val),q))) := by
  change visits x y w (b,times k t pad (within i q)) = _
  rw [time_within]; rfl

theorem padded {k t pad : ℕ} (x y : Fin k → Bool) (w : Fin k → Word t) (b : Bool)
    (q : Fin pad) : walk x y w (b,padding q) = .inr (.inr (xor b (carry x y k),q)) := by
  change visits x y w (b,times k t pad (padding q)) = _
  rw [time_padding]; rfl

def exitSite {k t pad : ℕ} (i : Fin k) (b : Bool) : Site k t pad :=
  .inr (.inl (i,.inl ⟨12+b.toNat,by cases b <;> decide⟩))

def boundary {k t pad : ℕ} (i : Fin (k+1)) (b : Bool) : Site k t pad :=
  if h : i.val=0 then .inl b else exitSite ⟨i.val-1,by have := i.isLt; omega⟩ b

def mount {k t pad : ℕ} (i : Fin k) : Raw t → Site k t pad :=
  Sum.elim (fun a => if h : a < 48 then .inr (.inl (i,.inl ⟨a,h⟩)) else
    boundary i.castSucc (decide (a=49))) (fun z => .inr (.inl (i,.inr z)))

theorem mount_vert {k t pad : ℕ} (i : Fin k) (v : Vert t) :
    mount (pad := pad) i (raw v) = .inr (.inl (i,v)) := by
  rcases v with a | z
  · simp [mount,raw,a.isLt]
  · rfl

theorem mount_entry {k t pad : ℕ} (i : Fin k) (b : Bool) :
    mount (t := t) (pad := pad) i (.inl (48+b.toNat)) = boundary i.castSucc b := by
  cases b <;> simp [mount]

theorem mount_exit {k t pad : ℕ} (i : Fin k) (b : Bool) :
    mount (t := t) (pad := pad) i (.inl (12+b.toNat)) = boundary i.succ b := by
  cases b <;> simp [mount,boundary,exitSite]

end SpanningPathWhole

end

section

namespace SpanningPathWhole
open Finset SpanningPathBlock SpanningPathGadget

def sdB : List Bool := [true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, true, false, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, false]

def siteLeft {k t pad : ℕ} : Site k t pad → Bool
  | .inl _ => true
  | .inr (.inl (_, .inl v)) => sdB.getD v.val false
  | .inr (.inl (_, .inr (q,_))) => decide (q.val % 2 = 1)
  | .inr (.inr (_,q)) => decide (q.val % 2 = 1)

def rawLeft {t : ℕ} : Raw t → Bool
  | .inl v => if v < 48 then sdB.getD v false else true
  | .inr (q,_) => decide (q.val % 2 = 1)

theorem left_exit (b : Bool) : sdB.getD (12+b.toNat) false = true := by cases b <;> decide

theorem boundary_left {k t pad : ℕ} (i : Fin (k+1)) (b : Bool) :
    siteLeft (boundary (t := t) (pad := pad) i b) = true := by
  unfold boundary
  split
  · rfl
  · exact left_exit b

theorem side_mount {k t pad : ℕ} (i : Fin k) (p : Raw t) :
    siteLeft (mount (pad := pad) i p) = rawLeft p := by
  rcases p with v | ⟨q,s⟩
  · by_cases h : v<48
    · simp [mount,rawLeft,h,siteLeft]
    · simp [mount,rawLeft,h,boundary_left]
  · rfl

theorem baseline_sides : ∀ z : Slot,
    (if (edge false false z).1 < 48 then sdB.getD (edge false false z).1 false else true) = true ∧
    (if (edge false false z).2 < 48 then sdB.getD (edge false false z).2 false else true) = false := by
  decide +kernel

theorem layer_sides {t : ℕ} (i : Fin (t+1)) (a b : Slot) :
    rawLeft (leftAt i a) = true ∧ rawLeft (rightAt i b) = false := by
  constructor
  · unfold leftAt
    split
    · exact (baseline_sides a).1
    · change decide ((2*i.val-1) % 2 = 1) = true
      simp only [decide_eq_true_eq]
      omega
  · unfold rightAt
    split
    · exact (baseline_sides b).2
    · simp [rawLeft]

theorem edges_sides {t : ℕ} (w : Word t) {e : Arc t} (he : e ∈ localEdges w) :
    rawLeft e.1 = true ∧ rawLeft e.2 = false := by
  rcases mem_union.mp he with hm | hj
  · obtain ⟨i,_,h⟩ := mem_biUnion.mp hm
    obtain ⟨z,_,rfl⟩ := mem_image.mp h
    exact layer_sides _ _ _
  · obtain ⟨i,_,h⟩ := mem_biUnion.mp hj
    obtain ⟨z,_,rfl⟩ := mem_image.mp h
    exact ⟨(layer_sides i.succ z z).1,(layer_sides i.castSucc z z).2⟩

end SpanningPathWhole

end

section

namespace SpanningPathWhole
open Finset SpanningPathBlock SpanningPathGadget

variable {k t pad : ℕ} (x y : Fin k → Bool) (w : Fin k → Word t)
variable (hp : ∀ i, phaseAt (w i) (t+1) = controls (x i) (y i))

include hp in
theorem post_at (b : Bool) (i : Fin k) (q : Fin 24) (r : Fin (2*t+1))
    (p : Fin (Length k t pad+1)) (h : p.val = width t*i.val + (2*t+1)*q.val + r.val+1) :
    walk x y w (b,p) = mount i (cell (w i) (x i) (y i) (xor b (carry x y i.val),q) r.succ) := by
  have e : p = within i (finProdFinEquiv (q,r)) := by
    apply Fin.ext
    rw [h]
    change _ = r.val+(2*t+1)*q.val+width t*i.val+1
    omega
  rw [e,inside,← visit_index _ _ _ (hp i),mount_vert]

include hp in
theorem at_boundary (b : Bool) (i : Fin (k+1)) (p : Fin (Length k t pad+1))
    (h : p.val = width t * i.val) :
    walk x y w (b,p) = boundary i (xor b (carry x y i.val)) := by
  refine Fin.cases ?_ (fun j => ?_) i p h
  · intro p h
    have he : p = 0 := Fin.ext (by simpa using h)
    rw [he,start]
    simp [boundary,carry]
  · intro p h
    have hz : p.val = width t*j.val + (2*t+1)*(Fin.last 23).val + (Fin.last (2*t)).val + 1 := by
      rw [h]
      change width t*(j.val+1) = width t*j.val + (2*t+1)*23 + 2*t+1
      unfold width
      ring
    rw [post_at x y w hp b j (Fin.last 23) (Fin.last (2*t)) p hz]
    change mount j (cell (w j) (x j) (y j) (xor b (carry x y j.val),Fin.last 23)
      (Fin.last (2*t+1))) = _
    rw [(cell_ports _ _ _ (hp j) _).2]
    change mount j (.inl (node (x j) (y j) (xor b (carry x y j.val)) 24)) = _
    rw [(traversal _ _ _).2,mount_exit]
    change boundary j.succ _ = boundary j.succ (xor b (carry x y (j.val+1)))
    rw [carry_step,Bool.xor_assoc]

include hp in
theorem at_cell (b : Bool) (i : Fin k) (q : Fin 24) (d : Fin (2*t+2))
    (p : Fin (Length k t pad+1)) (h : p.val = width t*i.val + (2*t+1)*q.val + d.val) :
    walk x y w (b,p) = mount i (cell (w i) (x i) (y i) (xor b (carry x y i.val),q) d) := by
  revert p
  refine Fin.cases ?_ (fun r p h => post_at x y w hp b i q r p (by simpa [Nat.add_assoc] using h)) d
  intro p h
  rw [(cell_ports _ _ _ (hp i) _).1]
  by_cases hq : q.val=0
  · have h' : p.val = width t*i.castSucc.val := by simpa [hq] using h
    rw [at_boundary x y w hp b i.castSucc p h']
    simp [node,hq,mount_entry]
  · let q' : Fin 24 := ⟨q.val-1,by have := q.isLt; omega⟩
    have qq : q'.val+1=q.val := by dsimp [q']; omega
    have hz : p.val = width t*i.val+(2*t+1)*q'.val+(Fin.last (2*t)).val+1 := by
      simpa [← qq, Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
    rw [post_at x y w hp b i q' (Fin.last (2*t)) p hz]
    change mount i (cell (w i) (x i) (y i) (xor b (carry x y i.val),q') (Fin.last (2*t+1))) = _
    rw [(cell_ports _ _ _ (hp i) _).2]
    simp only [qq]

def padStart (k t pad : ℕ) (b : Bool) := boundary (t := t) (pad := pad) (Fin.last k) b

def padFrom {k t pad : ℕ} (q : Fin pad) (b : Bool) : Site k t pad :=
  if h : q.val = 0 then padStart k t pad b else .inr (.inr (b,⟨q.val-1,by have := q.isLt; omega⟩))

def padTo {k t pad : ℕ} (q : Fin pad) (b : Bool) : Site k t pad := .inr (.inr (b,q))

include hp in
theorem at_pad_source (b : Bool) (q : Fin pad) :
    walk x y w (b,(q.natAdd (k*width t)).castSucc) = padFrom q (xor b (carry x y k)) := by
  by_cases h : q.val=0
  · rw [at_boundary x y w hp b (Fin.last k) _ (by change k*width t + q.val = width t*k; rw [h]; ring)]
    simp [padFrom,h,padStart]
  · let q' : Fin pad := ⟨q.val-1,by have := q.isLt; omega⟩
    have pq : (q.natAdd (k*width t)).castSucc = padding q' := by
      apply Fin.ext
      change k*width t+q.val = k*width t + (q.val-1)+1
      omega
    rw [pq,padded]
    simp [padFrom,h,q']

def imageArc {α β : Type} (g : α → β) (e : α × α) := (g e.1,g e.2)

open Classical in
noncomputable def rawEdges (k t pad : ℕ) (w : Fin k → Word t) : Finset (Site k t pad × Site k t pad) :=
  (univ.biUnion fun i => (localEdges (w i)).image (imageArc (mount i))) ∪
    univ.image (fun z : Bool × Fin pad =>
      if z.2.val % 2 = 0 then (padFrom z.2 z.1,padTo z.2 z.1) else (padTo z.2 z.1,padFrom z.2 z.1))

include hp in
theorem traces (b : Bool) (p : Fin (Length k t pad)) :
    (walk x y w (b,p.castSucc),walk x y w (b,p.succ)) ∈ rawEdges k t pad w ∨
    (walk x y w (b,p.succ),walk x y w (b,p.castSucc)) ∈ rawEdges k t pad w := by
  classical
  obtain ⟨sl,rfl⟩ := finSumFinEquiv.surjective p
  rcases sl with v | v
  · obtain ⟨⟨i,z⟩,rfl⟩ := finProdFinEquiv.surjective v
    obtain ⟨⟨q,r⟩,rfl⟩ := finProdFinEquiv.surjective z
    rw [at_cell x y w hp b i q r.castSucc _ (by
      change (r.val+(2*t+1)*q.val)+width t*i.val = width t*i.val+(2*t+1)*q.val+r.val; omega),
      at_cell x y w hp b i q r.succ _ (by
      change (r.val+(2*t+1)*q.val)+width t*i.val+1 = width t*i.val+(2*t+1)*q.val+(r.val+1); omega)]
    have h := cell_edge (w i) (x i) (y i) (xor b (carry x y i.val),q) r
    rcases h with h | h
    · exact Or.inl (mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem (imageArc (mount i)) h⟩))
    · exact Or.inr (mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem (imageArc (mount i)) h⟩))
  · rw [finSumFinEquiv_apply_right,at_pad_source x y w hp b v]
    change (_,walk x y w (b,padding v)) ∈ _ ∨ (walk x y w (b,padding v),_) ∈ _
    rw [padded]
    let a := xor b (carry x y k)
    have h := mem_image_of_mem (fun z : Bool × Fin pad =>
      if z.2.val % 2 = 0 then (padFrom (k := k) (t := t) z.2 z.1,padTo (k := k) (t := t) z.2 z.1)
      else (padTo z.2 z.1,padFrom z.2 z.1)) (mem_univ (a,v))
    by_cases hv : v.val % 2 = 0
    · exact Or.inl (mem_union_right _ (by simpa [hv,a,padTo] using h))
    · exact Or.inr (mem_union_right _ (by simpa [hv,a,padTo] using h))

end SpanningPathWhole

end

section

namespace SpanningPathWhole
open Finset SpanningPathGadget SpanningPathBlock SpanningPathFrame
open Classical

abbrev LeftSite (k t pad : ℕ) := {v : Site k t pad // siteLeft v = true}
abbrev RightSite (k t pad : ℕ) := {v : Site k t pad // siteLeft v = false}

theorem local_card {t : ℕ} (w : Word t) : (localEdges w).card ≤ 2*width t := by
  have p (i : Fin (t+1)) : (matchLayer w i).card ≤ 48 := calc
    _ ≤ (univ : Finset Slot).card := card_image_le
    _ = _ := by decide
  have q (i : Fin t) : (connectorLayer i).card ≤ 48 := calc
    _ ≤ (univ : Finset Slot).card := card_image_le
    _ = _ := by decide
  have h1 := (card_biUnion_le (s := univ) (t := matchLayer w)).trans
    (sum_le_sum fun i _ => p i)
  have h2 := (card_biUnion_le (s := univ) (t := connectorLayer (t := t))).trans
    (sum_le_sum fun i _ => q i)
  have hu := card_union_le (univ.biUnion (matchLayer w)) (univ.biUnion (connectorLayer (t := t)))
  change _ ≤ 2*(24*(2*t+1))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h1 h2
  change (univ.biUnion (matchLayer w) ∪ univ.biUnion (connectorLayer (t := t))).card ≤ _
  change (univ.biUnion (matchLayer w)).card ≤ (t+1)*48 at h1
  change (univ.biUnion (connectorLayer (t := t))).card ≤ t*48 at h2
  omega

theorem raw_card {k t pad : ℕ} (w : Fin k → Word t) : (rawEdges k t pad w).card ≤ 2*Length k t pad := by
  let blocks (i : Fin k) := (localEdges (w i)).image (imageArc (mount (pad := pad) i))
  let tails (z : Bool × Fin pad) := if z.2.val % 2 = 0 then
    (padFrom (k := k) (t := t) z.2 z.1,padTo (k := k) (t := t) z.2 z.1) else
    (padTo z.2 z.1,padFrom z.2 z.1)
  have blk (i : Fin k) : (blocks i).card ≤ 2*width t := card_image_le.trans (local_card (w i))
  have h := (card_biUnion_le (s := univ) (t := blocks)).trans (sum_le_sum fun i _ => blk i)
  have ht : (univ.image tails).card ≤ (univ : Finset (Bool × Fin pad)).card := card_image_le
  have hu := card_union_le (univ.biUnion blocks) (univ.image tails)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  simp only [card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at ht
  change (univ.biUnion blocks ∪ univ.image tails).card ≤ 2*(k*width t+pad)
  nlinarith

theorem pad_sides {k t pad : ℕ} (q : Fin pad) (b : Bool) :
    (siteLeft (padFrom (k := k) (t := t) q b) = decide (q.val % 2 = 0)) ∧
    (siteLeft (padTo (k := k) (t := t) q b) = decide (q.val % 2 = 1)) := by
  refine ⟨?_,rfl⟩
  unfold padFrom
  split
  · rename_i h; simp [padStart,boundary_left,h]
  · change decide ((q.val-1)%2=1) = decide (q.val % 2=0)
    rw [decide_eq_decide]
    omega

theorem raw_sides {k t pad : ℕ} (w : Fin k → Word t) {e : Site k t pad × Site k t pad}
    (he : e ∈ rawEdges k t pad w) : siteLeft e.1 = true ∧ siteLeft e.2 = false := by
  rcases mem_union.mp he with hc | ht
  · obtain ⟨i,_,hm⟩ := mem_biUnion.mp hc
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hm
    simpa only [imageArc,side_mount] using edges_sides _ hz
  · obtain ⟨⟨b,q⟩,_,rfl⟩ := mem_image.mp ht
    have hp := pad_sides (k := k) (t := t) q b
    by_cases h : q.val % 2 = 0
    · simp [h,hp]
    · have h' : q.val % 2 = 1 := by omega
      simp [h',hp]

theorem sides_at {k t pad : ℕ} (x y : Fin k → Bool) (w : Fin k → Word t)
    (hp : ∀ i, phaseAt (w i) (t+1) = controls (x i) (y i)) (b : Bool) (p : Fin (Length k t pad+1)) :
    siteLeft (walk x y w (b,p)) = decide (p.val % 2=0) := by
  refine Fin.induction ?_ (fun i ih => ?_) p
  · rw [start]; rfl
  · rcases traces x y w hp b i with h | h
    · obtain ⟨a,c⟩ := raw_sides w h
      change siteLeft (walk x y w (b,i.castSucc)) = true at a
      change siteLeft (walk x y w (b,i.succ)) = false at c
      rw [a] at ih
      rw [c]
      have he : i.val % 2 = 0 := of_decide_eq_true ih.symm
      exact (decide_eq_false (by change ¬((i.val+1)%2=0); omega)).symm
    · obtain ⟨a,c⟩ := raw_sides w h
      change siteLeft (walk x y w (b,i.castSucc)) = false at c
      change siteLeft (walk x y w (b,i.succ)) = true at a
      rw [c] at ih
      rw [a]
      have he : i.val % 2 ≠ 0 := of_decide_eq_false ih.symm
      exact (decide_eq_true (by change (i.val+1)%2=0; omega)).symm

def sideEquiv {k t pad : ℕ} : Site k t pad ≃ LeftSite k t pad ⊕ RightSite k t pad where
  toFun v := if h : siteLeft v = true then .inl ⟨v,h⟩ else .inr ⟨v,Bool.eq_false_iff.mpr h⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv v := by dsimp only; split <;> rfl
  right_inv := by
    rintro (⟨v,h⟩ | ⟨v,h⟩) <;> simp [h]

def newLabels {k t pad n : ℕ} (L : LeftSite k t pad ≃ Fin n) (R : RightSite k t pad ≃ Fin n) :
    Site k t pad ≃ SpanningPathFrame.Node n := sideEquiv.trans (L.sumCongr R)

theorem relabel_left {k t pad n : ℕ} (L : LeftSite k t pad ≃ Fin n) (R : RightSite k t pad ≃ Fin n)
    (v : Site k t pad) (h : siteLeft v = true) : newLabels L R v = Sum.inl (L ⟨v,h⟩) := by
  simp [newLabels,sideEquiv,h]
theorem relabel_right {k t pad n : ℕ} (L : LeftSite k t pad ≃ Fin n) (R : RightSite k t pad ≃ Fin n)
    (v : Site k t pad) (h : siteLeft v = false) : newLabels L R v = Sum.inr (R ⟨v,h⟩) := by
  simp [newLabels,sideEquiv,h]

end SpanningPathWhole

end

section

namespace SpanningPathWhole
open Finset SpanningPathBlock SpanningPathGadget SpanningPathFrame

def firstPin (k t h : ℕ) : Fin 2 ↪ LeftSite k t (2*h+1) :=
  ⟨fun j => ⟨.inl (finTwoEquiv j),rfl⟩, fun _ _ e =>
    finTwoEquiv.injective (Sum.inl.inj (congrArg Subtype.val e))⟩

def lastPin (k t h : ℕ) : Fin 2 ↪ RightSite k t (2*h+1) :=
  ⟨fun j => ⟨.inr (.inr (finTwoEquiv j,Fin.last (2*h))),by simp [siteLeft]⟩, by
    intro i j e
    have eq := Sum.inr.inj (Sum.inr.inj (congrArg Subtype.val e))
    exact finTwoEquiv.injective (congrArg Prod.fst eq)⟩

def reindex {k t h m : ℕ} (hlen : Length k t (2*h+1) = 2*m+1) :
    Pos (2*m+1) ≃ Bool × Fin (Length k t (2*h+1)+1) :=
  finTwoEquiv.prodCongr (finCongr (by omega))

noncomputable def shape {k t h m : ℕ} (hlen : Length k t (2*h+1) = 2*m+1)
    (x y : Fin k → Bool) (w : Fin k → Word t) : Pos (2*m+1) ≃ Site k t (2*h+1) :=
  (reindex hlen).trans (walk x y w)

theorem shape_sides {k t h m : ℕ} (hlen : Length k t (2*h+1) = 2*m+1)
    (x y : Fin k → Bool) (w : Fin k → Word t) (hp : ∀ i, phaseAt (w i) (t+1) = controls (x i) (y i))
    (p : Pos (2*m+1)) : siteLeft (shape hlen x y w p) = decide (p.2.val % 2=0) :=
  sides_at x y w hp _ _

theorem shape_start {k t h m : ℕ} (hlen : Length k t (2*h+1) = 2*m+1)
    (x y : Fin k → Bool) (w : Fin k → Word t) (j : Fin 2) :
    shape hlen x y w (j,0) = (firstPin k t h j).1  := by
  change walk (pad := 2*h+1) x y w (finTwoEquiv j,0) = .inl (finTwoEquiv j)
  exact start x y w _

theorem xor_turn : ∀ j b, xor (finTwoEquiv j) b = finTwoEquiv (turn b j) := by decide

theorem shape_end {k t h m : ℕ} (hlen : Length k t (2*h+1) = 2*m+1)
    (x y : Fin k → Bool) (w : Fin k → Word t) (j : Fin 2) :
    shape hlen x y w (j,Fin.last (2*m+1)) = (lastPin k t h (turn (carry x y k) j)).1 := by
  let p : Fin (Length k t (2*h+1)+1) := (finCongr (by omega : 2*m+1+1 = Length k t (2*h+1)+1)) (Fin.last (2*m+1))
  have e : p = padding (Fin.last (2*h)) := by
    apply Fin.ext
    change 2*m+1 = k*width t+2*h+1
    change k*width t+(2*h+1) = 2*m+1 at hlen
    omega
  change walk x y w (finTwoEquiv j,p) = _
  rw [e,padded,xor_turn]
  rfl

variable {k t h m : ℕ} (f : Pos (2*m+1) ≃ Site k t (2*h+1))
variable (hf : ∀ p, siteLeft (f p) = decide (p.2.val % 2=0))

def leftTraceFun (z : Row m) : LeftSite k t (2*h+1) :=
  ⟨f (splitPos m (.inl z)),by rw [hf]; change decide ((2*z.2.val)%2=0)=true; simp⟩
def rightTraceFun (z : Row m) : RightSite k t (2*h+1) :=
  ⟨f (splitPos m (.inr z)),by rw [hf]; change decide ((2*z.2.val+1)%2=0)=false; simp⟩

noncomputable def leftTrace : Row m ≃ LeftSite k t (2*h+1) := Equiv.ofBijective (leftTraceFun f hf) (by
  constructor
  · intro a b e
    exact Sum.inl.inj ((splitPos m).injective (f.injective (congrArg Subtype.val e)))
  · rintro ⟨v,hv⟩
    obtain ⟨p,rfl⟩ := f.surjective v
    obtain ⟨z,rfl⟩ := (splitPos m).surjective p
    rcases z with a | a
    · exact ⟨a,rfl⟩
    · have ha := (rightTraceFun f hf a).2
      exact False.elim (Bool.noConfusion (hv.symm.trans ha)))

noncomputable def rightTrace : Row m ≃ RightSite k t (2*h+1) := Equiv.ofBijective (rightTraceFun f hf) (by
  constructor
  · intro a b e
    exact Sum.inr.inj ((splitPos m).injective (f.injective (congrArg Subtype.val e)))
  · rintro ⟨v,hv⟩
    obtain ⟨p,rfl⟩ := f.surjective v
    obtain ⟨z,rfl⟩ := (splitPos m).surjective p
    rcases z with a | a
    · have ha := (leftTraceFun f hf a).2
      exact False.elim (Bool.noConfusion (ha.symm.trans hv))
    · exact ⟨a,rfl⟩)

include f hf in
theorem site_sizes :
    Nat.card (LeftSite k t (2*h+1)) = 2*m+1+1 ∧ Nat.card (RightSite k t (2*h+1)) = 2*m+1+1 := by
  have r : Nat.card (Row m) = 2*m+1+1 := by simp [Row]; omega
  exact ⟨(Nat.card_congr (leftTrace f hf)).symm.trans r,(Nat.card_congr (rightTrace f hf)).symm.trans r⟩

end SpanningPathWhole

end

section

namespace SpanningPathWhole
open Finset SpanningPathFrame SpanningPathBlock SpanningPathGadget
open Classical

def nameArc {k t pad n : ℕ} (L : LeftSite k t pad ≃ Fin n) (R : RightSite k t pad ≃ Fin n)
    (e : Site k t pad × Site k t pad) : E n :=
  (value (newLabels L R e.1),value (newLabels L R e.2))

noncomputable def namedEdges {k t pad n : ℕ} (L : LeftSite k t pad ≃ Fin n)
    (R : RightSite k t pad ≃ Fin n) (w : Fin k → Word t) : Finset (E n) :=
  (rawEdges k t pad w).image (nameArc L R)

theorem named_join {k t pad n : ℕ} (L : LeftSite k t pad ≃ Fin n) (R : RightSite k t pad ≃ Fin n)
    (w : Fin k → Word t) (a b : Site k t pad) (e : (a,b) ∈ rawEdges k t pad w) :
    Joins (nameArc L R (a,b)) (newLabels L R a) (newLabels L R b) := by
  obtain ⟨ha,hb⟩ := raw_sides w e
  have la := relabel_left L R a ha
  have rb := relabel_right L R b hb
  exact Or.inl (by simp [nameArc,la,rb,value])

variable {k t h m : ℕ} (hlen : Length k t (2*h+1) = 2*m+1)
variable (x y : Fin k → Bool) (w : Fin k → Word t)
variable (hp : ∀ i, phaseAt (w i) (t+1) = controls (x i) (y i))
variable (L : LeftSite k t (2*h+1) ≃ Fin (2*m+1+1)) (R : RightSite k t (2*h+1) ≃ Fin (2*m+1+1))

include hp in
theorem named_traversal :
    Traverses (namedEdges L R w) ((shape hlen x y w).trans (newLabels L R)) := by
  intro z
  let i : Fin (Length k t (2*h+1)) := (finCongr hlen.symm) z.2
  let b := finTwoEquiv z.1
  let p := walk x y w (b,i.castSucc)
  let q := walk x y w (b,i.succ)
  change ∃ e ∈ namedEdges L R w, Joins e (newLabels L R p) (newLabels L R q)
  rcases traces x y w hp b i with he | he
  · exact ⟨_,mem_image_of_mem (nameArc L R) he,named_join L R w p q he⟩
  · obtain ⟨a,b⟩ | ⟨a,b⟩ := named_join L R w q p he
    · exact ⟨_,mem_image_of_mem (nameArc L R) he,Or.inr ⟨b,a⟩⟩
    · exact ⟨_,mem_image_of_mem (nameArc L R) he,Or.inl ⟨b,a⟩⟩

include hp in
theorem named_graph :
    namedEdges L R w = graph ((shape hlen x y w).trans (newLabels L R)) := by
  let f := (shape hlen x y w).trans (newLabels L R)
  let D := namedEdges L R w
  have tr : Traverses D f := named_traversal hlen x y w hp L R
  choose e hem hj using tr
  have hi := step_injective f e hj
  have sub : univ.image e ⊆ D := by
    intro v hv
    obtain ⟨z,_,rfl⟩ := mem_image.mp hv
    exact hem z
  have lo := card_le_card sub
  rw [card_image_of_injective _ hi,card_univ] at lo
  have upper : D.card ≤ 2*(2*m+1) := card_image_le.trans ((raw_card w).trans (by rw [hlen]))
  exact (graph_eq D f (named_traversal hlen x y w hp L R) (le_antisymm upper (by simpa [Step,Fintype.card_prod] using lo))).symm

theorem named_label_walk {s l u r : Fin (2*m+1+1)} {hs : s ≠ l} {ht : u ≠ r}
    (f : Pos (2*m+1) ≃ Site k t (2*h+1)) (hf : ∀ p, siteLeft (f p) = decide (p.2.val % 2=0))
    (z : Labels s l u r hs ht)
    (hL : ∀ a, z.2.1.1 a = L (leftTrace f hf a))
    (hR : ∀ j q, z.2.2.1 (turn z.1 j,q) = R (rightTrace f hf (j,q))) :
    f.trans (newLabels L R) = SpanningPathFrame.walk z := by
  apply Equiv.ext
  intro p
  obtain ⟨v,rfl⟩ := (splitPos m).surjective p
  rcases v with a | ⟨j,q⟩
  · rw [walk_left,hL]
    exact relabel_left L R _ (leftTraceFun f hf a).2
  · rw [walk_right,hR]
    exact relabel_right L R _ (rightTraceFun f hf (j,q)).2

end SpanningPathWhole

end

section

namespace LabelTransport

open SpanningPathFrame

def relabel {Index OldIndex Site OldSite V : Type}
    (a : OldIndex ↪ OldSite) (b : OldIndex ↪ V)
    (a' : Index ↪ Site) (b' : Index ↪ V)
    (τ : Site ≃ OldSite) (θ : Index ≃ OldIndex)
    (on_input : ∀ i, τ (a' i) = a (θ i))
    (on_output : ∀ i, b' i = b (θ i)) :
    Label a b ≃ Label a' b' where
  toFun f := ⟨τ.trans f.val, fun i => by
    change f.val (τ (a' i)) = b' i
    rw [on_input, on_output]
    exact f.property _⟩
  invFun f := ⟨τ.symm.trans f.val, fun i => by
    change f.val (τ.symm (a i)) = b i
    have hleft : τ.symm (a i) = a' (θ.symm i) := by
      apply τ.injective
      simp [on_input]
    have hright : b' (θ.symm i) = b i := by simp [on_output]
    rw [hleft, ← hright]
    exact f.property _⟩
  left_inv f := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    simp
  right_inv f := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    simp

theorem terminalSwap_other {X : Type} [DecidableEq X] (left right x : X)
    (hl : x ≠ left) (hr : x ≠ right) (flip : Bool) :
    (if flip then Equiv.swap left right else Equiv.refl X) x = x := by
  cases flip <;> simp [Equiv.swap_apply_of_ne_of_ne, hl, hr]

end LabelTransport

end

section

namespace SpanningPathWhole
open SpanningPathFrame SpanningPathBlock SpanningPathGadget
open Classical

abbrev RawLabels (k t h : ℕ) {n : ℕ} (s l u r : Fin n) (hs : s ≠ l) (ht : u ≠ r) :=
  Bool × Label (firstPin k t h) (terminals s l hs) × Label (lastPin k t h) (terminals u r ht)

noncomputable def endSwap (k t h : ℕ) (b : Bool) : Equiv.Perm (RightSite k t (2*h+1)) :=
  if b then Equiv.swap (lastPin k t h 0) (lastPin k t h 1) else Equiv.refl _

theorem swap_pin (k t h : ℕ) (b : Bool) (j : Fin 2) :
    endSwap k t h b (lastPin k t h j) = lastPin k t h (turn b j) := by
  cases b <;> fin_cases j <;> simp [endSwap,turn]

theorem turn_cancel : ∀ (p c : Bool) (j : Fin 2), turn p (turn c (turn (xor p c) j)) = j := by decide

def flagged {A A' B B' : Type} (p : Equiv.Perm Bool) (q : A ≃ A') (r : Bool → B ≃ B') :
    Bool × A × B ≃ Bool × A' × B' where
  toFun z := (p z.1,q z.2.1,r z.1 z.2.2)
  invFun z := (p.symm z.1,q.symm z.2.1,(r (p.symm z.1)).symm z.2.2)
  left_inv := by rintro ⟨b,a,z⟩; simp
  right_inv := by rintro ⟨b,a,z⟩; simp

variable {k t h m : ℕ} {s l u r : Fin (2*m+1+1)} (hs : s ≠ l) (ht : u ≠ r)
variable (hlen : Length k t (2*h+1) = 2*m+1) (x y : Fin k → Bool) (w : Fin k → Word t)
variable (hp : ∀ i, phaseAt (w i) (t+1) = controls (x i) (y i))

noncomputable def leftLabels :
    Label (firstPin k t h) (terminals s l hs) ≃ Label (startRow m) (terminals s l hs) :=
  LabelTransport.relabel _ _ _ _ (leftTrace _ (shape_sides hlen x y w hp)) (Equiv.refl _) (fun j =>
    Subtype.ext (shape_start hlen x y w j)) (fun _ => rfl)

noncomputable def rightTransport (b : Bool) :
    Row m ≃ RightSite k t (2*h+1) :=
  (((turn (xor b (carry x y k))).prodCongr (Equiv.refl _)).trans
    (rightTrace _ (shape_sides hlen x y w hp))).trans (endSwap k t h b)

theorem right_pins (b : Bool) (j : Fin 2) :
    rightTransport hlen x y w hp b (endRow m j) = lastPin k t h j := by
  have hj : rightTrace _ (shape_sides hlen x y w hp)
      (turn (xor b (carry x y k)) j,Fin.last m) =
      lastPin k t h (turn (carry x y k) (turn (xor b (carry x y k)) j)) :=
    Subtype.ext (shape_end hlen x y w _)
  change endSwap k t h b (rightTrace _ (shape_sides hlen x y w hp) (turn (xor b (carry x y k)) j,Fin.last m)) = _
  rw [hj,swap_pin,turn_cancel]

noncomputable def rightLabels (b : Bool) :
    Label (lastPin k t h) (terminals u r ht) ≃ Label (endRow m) (terminals u r ht) :=
  LabelTransport.relabel _ _ _ _ (rightTransport hlen x y w hp b) (Equiv.refl _)
    (right_pins hlen x y w hp b) (fun _ => rfl)

noncomputable def frameLabels : RawLabels k t h s l u r hs ht ≃ Labels s l u r hs ht :=
  flagged (swapRail (carry x y k)) (leftLabels hs hlen x y w hp)
    (rightLabels ht hlen x y w hp)

noncomputable def realized (a : RawLabels k t h s l u r hs ht) :=
  namedEdges a.2.1.1 ((endSwap k t h a.1).trans a.2.2.1) w

theorem frame_realized (a : RawLabels k t h s l u r hs ht) :
    realized hs ht w a = graph (SpanningPathFrame.walk (frameLabels hs ht hlen x y w hp a)) := by
  rw [realized,named_graph hlen x y w hp]
  apply congrArg graph
  apply named_label_walk _ _ _ (shape_sides hlen x y w hp)
  · intro z; rfl
  · intro j q
    change a.2.2.1 (endSwap k t h a.1 (rightTrace _ (shape_sides hlen x y w hp) (turn (xor a.1 (carry x y k))
      (turn (xor a.1 (carry x y k)) j),q))) = _
    rw [turn_twice]
    rfl

noncomputable def fixedEquiv : RawLabels k t h s l u r hs ht ≃ {D // PairPaths s l u r D} :=
  (frameLabels hs ht hlen x y w hp).trans (Equiv.ofBijective _ (graph_bij hs ht))

theorem fixed_graph (a : RawLabels k t h s l u r hs ht) :
    (fixedEquiv hs ht hlen x y w hp a).1 = realized hs ht w a :=
  (frame_realized hs ht hlen x y w hp a).symm

include hlen hp in
theorem fixed_good (a : RawLabels k t h s l u r hs ht) :
    Good s u (realized hs ht w a) ↔ xor a.1 (carry x y k) = true := by
  rw [frame_realized hs ht hlen x y w hp]
  exact good_walk _

end SpanningPathWhole

end

section

namespace SpanningPathMoment
open Finset

private theorem bernoulli_nat (x m : ℕ) : x^m + m*x^(m-1) ≤ (x+1)^m := by
  cases m with
  | zero => simp
  | succ m =>
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [Nat.add_one_sub_one] at ih ⊢
      have h := Nat.mul_le_mul_right (x+1) ih
      simp only [pow_succ] at h ⊢
      calc
        _ ≤ x^m*x*x + (m+1+1)*(x^m*x) + (m+1)*x^m := Nat.le_add_right _ _
        _ = (x^m*x+(m+1)*x^m)*(x+1) := by ring
        _ ≤ _ := h

theorem bank_tail (t : ℕ) (ht : 0 < t) :
    16*(t-1)^(4*t) ≤ t^(4*t) := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have hb := bernoulli_nat x (x+1)
  simp only [Nat.add_one_sub_one] at hb ⊢
  have h : 2*x^(x+1) ≤ (x+1)^(x+1) := by
    rw [pow_succ x] at hb ⊢
    calc
      _ ≤ 2*(x^x*x) + x^x := Nat.le_add_right _ _
      _ = x^x*x+(x+1)*x^x := by ring
      _ ≤ _ := hb
  have := Nat.pow_le_pow_left h 4
  rw [mul_pow] at this
  simpa only [show 2^4=16 by decide,pow_mul,(Nat.mul_comm 4 (x+1))] using this

theorem fiber_step {U H : Type} [Fintype U] [Fintype H] [DecidableEq H]
    (view : U → H) (w : H → ℕ) (hit : U → Prop) [DecidablePred hit]
    (hprob : ∀ h, let T := univ.filter fun u => view u = h
      5*T.card ≤ 8*(T.filter hit).card) :
    8*(∑ u, if hit u then w (view u) else 2*w (view u)) ≤ 11*∑ u, w (view u) := by
  classical
  rw [← sum_fiberwise univ view (fun u => if hit u then w (view u) else 2*w (view u)),
      ← sum_fiberwise univ view (fun u => w (view u)),mul_sum,mul_sum]
  apply sum_le_sum
  intro h _
  let T := univ.filter fun u => view u = h
  change 8*(∑ u ∈ T, if hit u then w (view u) else 2*w (view u)) ≤
    11*∑ u ∈ T, w (view u)
  have he : ∀ u ∈ T, view u = h := fun _ hu => (mem_filter.mp hu).2
  have hc := T.card_filter_add_card_filter_not hit
  have hp := hprob h
  change 5*T.card ≤ 8*(T.filter hit).card at hp
  have count : 8*((T.filter hit).card + 2*(T.filter fun u => ¬hit u).card) ≤ 11*T.card := by omega
  have e1 : (∑ u ∈ T, if hit u then w (view u) else 2*w (view u)) =
      ∑ u ∈ T, if hit u then w h else 2*w h := by
    apply sum_congr rfl
    intro u hu
    rw [he u hu]
  have e2 : (∑ u ∈ T, w (view u)) = T.card * w h := sum_const_nat (fun u hu => congrArg w (he u hu))
  rw [e1,e2,sum_ite]
  simp only [sum_const,nsmul_eq_mul]
  nlinarith only [Nat.mul_le_mul_right (w h) count]

def misses {k : ℕ} (J : Finset (Fin k)) (t : ℕ) : ℕ :=
  (univ.filter fun j => j.val < t ∧ j ∉ J).card

theorem misses_step {k : ℕ} (J : Finset (Fin k)) (i : Fin k) :
    misses J (i.val+1) = if i ∈ J then misses J i.val else misses J i.val + 1 := by
  unfold misses
  by_cases hi : i ∈ J
  · simp only [hi,ite_true]
    apply congrArg Finset.card
    ext j
    simp only [mem_filter,mem_univ,true_and]
    by_cases h : j = i
    · simp_all
    · have hv : j.val ≠ i.val := fun e => h (Fin.ext e)
      have ha : j.val < i.val+1 ↔ j.val < i.val := by omega
      rw [ha]
  · simp only [hi,ite_false]
    let T := univ.filter fun j : Fin k => j.val < i.val ∧ j ∉ J
    have hni : i ∉ T := by simp [T]
    rw [← card_insert_of_notMem hni]
    apply congrArg Finset.card
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_insert,T]
    by_cases h : j = i
    · subst j; simp [hi]
    · have hv : j.val ≠ i.val := fun he => h (Fin.ext he)
      simp only [h,false_or]
      have ha : j.val < i.val+1 ↔ j.val < i.val := by omega
      rw [ha]

theorem masked_moment {k : ℕ} {U : Type} [Fintype U] (J : U → Finset (Fin k))
    (hprob : ∀ (i : Fin k) (q : Fin (k+1)),
      let T := univ.filter fun u => misses (J u) i.val = q.val
      5*T.card ≤ 8*(T.filter fun u => i ∈ J u).card) :
    16^k*(∑ u, 2^(k-(J u).card)) ≤ 11^k*Fintype.card U*2^k := by
  let mass (i : ℕ) := ∑ u, 2^misses (J u) i
  have iter : ∀ i ≤ k, 8^i * mass i ≤ 11^i * Fintype.card U := by
    intro i
    induction i with
    | zero => simp [mass,misses]
    | succ i ih =>
      intro hi
      let j : Fin k := ⟨i,by omega⟩
      let view (u : U) : Fin (k+1) := ⟨misses (J u) i,by
        have h := card_le_univ (univ.filter fun v : Fin k => v.val < i ∧ v ∉ J u)
        simpa [misses] using Nat.lt_succ_of_le h⟩
      have prob (q : Fin (k+1)) : (univ.filter fun u => view u = q) =
          (univ.filter fun u => misses (J u) i = q.val) := by
        ext u; simp [view,Fin.ext_iff]
      have hstep := fiber_step view (fun q => 2^q.val) (fun u => j ∈ J u) (by
        intro q; dsimp only; rw [prob]; exact hprob j q)
      have hm : mass (i+1) = ∑ u, if j ∈ J u then 2^(view u).val else 2*2^(view u).val := by
        unfold mass
        apply sum_congr rfl
        intro u _
        rw [show i+1=j.val+1 from rfl,misses_step]
        split <;> simp [view,j,pow_succ,Nat.mul_comm]
      rw [hm]
      have hind := ih (by omega)
      change 8 * _ ≤ 11 * mass i at hstep
      calc
        _ = 8^i * (8 * ∑ u, if j ∈ J u then 2^(view u).val else 2*2^(view u).val) := by ring
        _ ≤ 8^i * (11 * mass i) := Nat.mul_le_mul_left _ hstep
        _ = 11 * (8^i * mass i) := by ring
        _ ≤ 11 * (11^i * Fintype.card U) := Nat.mul_le_mul_left _ hind
        _ = _ := by ring
  have mk : mass k = ∑ u, 2^(k-(J u).card) := by
    unfold mass
    apply sum_congr rfl
    intro u _
    have eq : (univ.filter fun j : Fin k => j.val < k ∧ j ∉ J u) = (J u)ᶜ := by ext; simp
    rw [misses,eq,card_compl,Fintype.card_fin]
  have h := Nat.mul_le_mul_right (2^k) (iter k le_rfl)
  rw [mk] at h
  calc
    _ = 8^k * (∑ u, 2^(k-(J u).card)) * 2^k := by rw [show 16=8*2 by decide,mul_pow]; ring
    _ ≤ _ := h

end SpanningPathMoment

end

section

namespace SpanningPathWhole
open Finset SpanningPathMoment

def parity (a : ℕ) : Bool := decide (a % 2 = 1)

theorem parity_succ (a : ℕ) : parity (a+1) = !parity a := by
  by_cases e : a % 2 = 1
  · have h : (a+1)%2 ≠ 1 := by omega
    simp [parity,e,h]
  · have h : (a+1)%2 = 1 := by omega
    simp [parity,e,h]

theorem parity_add (a b : ℕ) : parity (a+b) = xor (parity a) (parity b) := by
  induction b with
  | zero => simp [parity]
  | succ b ih =>
    rw [← Nat.add_assoc,parity_succ,ih,parity_succ]
    cases parity a <;> cases parity b <;> decide

theorem carry_count {k : ℕ} (x y : Fin k → Bool) :
    carry x y k = parity (univ.filter fun i => !(x i) && y i).card := by
  let J := univ.filter fun i => (!(x i) && y i) = false
  have hp : ∀ q ≤ k, carry x y q = parity (misses J q) := by
    intro q
    induction q with
    | zero => simp [carry,misses,parity]
    | succ q ih =>
      intro hq
      let j : Fin k := ⟨q,by omega⟩
      rw [show q+1=j.val+1 from rfl,carry_step,misses_step,ih (by omega)]
      by_cases hh : !(x j) && y j
      · have hj : j ∉ J := fun h => by have e := (mem_filter.mp h).2; rw [hh] at e; contradiction
        simp only [hj,ite_false,parity_succ,hh]
        cases parity (misses J j.val) <;> rfl
      · have hc : (!(x j) && y j) = false := Bool.eq_false_iff.mpr hh
        have hj : j ∈ J := mem_filter.mpr ⟨mem_univ _,hc⟩
        simp [hj,hc,j]
  rw [hp k le_rfl]
  have eq : (univ.filter fun j : Fin k => j.val < k ∧ j ∉ J) =
      (univ.filter fun i => !(x i) && y i) := by ext i; simp [J]
  rw [misses,eq]

def frozenHits {k : ℕ} (J : Finset (Fin k)) (frozen : Fin k → Bool) :=
  univ.filter fun i => i ∉ J ∧ frozen i = true

def testFlip {k : ℕ} (e : Bool) (J : Finset (Fin k)) (frozen : Fin k → Bool) :=
  !(xor e (parity (frozenHits J frozen).card))

theorem masked_criterion {k : ℕ} (x y : Fin k → Bool) (J X Y : Finset (Fin k))
    (frozen : Fin k → Bool) (e : Bool)
    (hs : ∀ i, (!(x i) && y i) = if i ∈ J then decide (i ∈ X ∧ i ∈ Y) else frozen i) :
    xor e (carry x y k) = true ↔ ((X ∩ Y ∩ J).card + (testFlip e J frozen).toNat) % 2 = 0 := by
  have eq : (univ.filter fun i => !(x i) && y i) = (X ∩ Y ∩ J) ∪ frozenHits J frozen := by
    ext i
    by_cases hi : i ∈ J <;> simp [hs,hi,frozenHits]
  have hd : Disjoint (X ∩ Y ∩ J) (frozenHits J frozen) :=
    disjoint_left.mpr fun _ hi ho => ((mem_filter.mp ho).2.1) (mem_inter.mp hi).2
  rw [carry_count,eq,card_union_of_disjoint hd,parity_add]
  let a := (X ∩ Y ∩ J).card
  let b := (frozenHits J frozen).card
  change xor e (xor (parity a) (parity b)) = true ↔ (a+(!(xor e (parity b))).toNat)%2=0
  by_cases pa : a % 2=1 <;> by_cases pb : b % 2=1 <;> cases e <;> simp [parity,pa,pb] <;> omega

theorem dimensions {m d k : ℕ} (hk : 0<k) (hd : 2≤d) (hn : 16384*d^5*k ≤ 2*m+1+1) :
    ∃ t h, 0<t ∧ t+1=128*d^4 ∧ Length k t (2*h+1)=2*m+1 ∧
      64*d^4 ≤ 2*m+1+1 ∧ 2*d*(4+4*(k*3*(128*d^4))) ≤ 2*m+1+1 := by
  let v := d^4*k
  have pv : 1 ≤ v := by change 0 < d^4*k; positivity
  have pd : d ≤ d*v := by simpa using Nat.mul_le_mul_left d pv
  have vv : v ≤ d*v := by simpa using Nat.mul_le_mul_right v (by omega : 1≤d)
  have powle : d^4 ≤ v := by simpa [v] using Nat.mul_le_mul_left (d^4) (by omega : 1≤k)
  have big : 16384*(d*v) ≤ 2*m+1+1 := by simpa [v,pow_succ d 4,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hn
  let t := 128*d^4-1
  have p4 : 0 < d^4 := by positivity
  have et : t+1=128*d^4 := by dsimp [t]; omega
  have two : 2*t+1 ≤ 256*d^4 := by omega
  have bound : k*width t ≤ 6144*v := by
    have := Nat.mul_le_mul_left (24*k) two
    dsimp [width,v]
    nlinarith only [this]
  let half := k*(12*(2*t+1))
  have eh : k*width t=2*half := by dsimp [width,half]; ring
  have room : half ≤ m := by omega
  refine ⟨t,m-half,by omega,et,?_,by omega,?_⟩
  · dsimp [Length]; rw [eh]; omega
  · have eq : 2*d*(4+4*(k*3*(128*d^4))) = 8*d+3072*(d*v) := by dsimp [v]; ring
    rw [eq]; omega

end SpanningPathWhole

end

section

namespace SpanningPathSquare
open Finset

abbrev V (n : ℕ) := Fin n
abbrev E (n : ℕ) := V n × V n
abbrev Square (n : ℕ) := (V n × V n) × (V n × V n)

def neighbors {n : ℕ} (A : Finset (E n)) (u : V n) : Finset (V n) :=
  univ.filter fun v => (u,v) ∈ A

def common {n : ℕ} (A : Finset (E n)) (z : V n × V n) : Finset (V n) :=
  univ.filter fun u => (u,z.1) ∈ A ∧ (u,z.2) ∈ A

def owned {n : ℕ} (A : Finset (E n)) : Finset (Square n) :=
  univ.filter fun z => (z.1.1,z.2.1) ∈ A ∧ (z.1.1,z.2.2) ∈ A ∧
    (z.1.2,z.2.1) ∈ A ∧ (z.1.2,z.2.2) ∈ A

def properOwned {n : ℕ} (A : Finset (E n)) : Finset (Square n) :=
  (owned A).filter fun z => z.1.1 ≠ z.1.2 ∧ z.2.1 ≠ z.2.2

theorem edge_degree_sum {n : ℕ} (A : Finset (E n)) :
    ∑ u, (neighbors A u).card = A.card := by
  classical
  calc
    _ = ∑ z : E n, if z ∈ A then 1 else 0 := by
      rw [Fintype.sum_prod_type]
      exact sum_congr rfl fun _ _ => by rw [neighbors, card_filter]
    _ = _ := by rw [← card_filter]; simp

theorem wedge_count {n : ℕ} (A : Finset (E n)) :
    ∑ u, (neighbors A u).card ^ 2 = ∑ z, (common A z).card := by
  classical
  have expand (u : V n) : (neighbors A u).card ^ 2 =
      ∑ z : V n × V n, if (u,z.1) ∈ A ∧ (u,z.2) ∈ A then 1 else 0 := by
    rw [sq, ← card_product, ← card_filter]
    apply congrArg Finset.card
    ext z
    simp [neighbors]
  simp_rw [expand]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => by rw [common, card_filter]

theorem rectangle_count {n : ℕ} (A : Finset (E n)) :
    (owned A).card = ∑ z, (common A z).card ^ 2 := by
  classical
  rw [owned, card_filter, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sq, ← card_product, ← card_filter]
  apply congrArg Finset.card
  ext p
  simp [common, and_assoc]

theorem hom_lower {n : ℕ} (A : Finset (E n)) :
    A.card ^ 4 ≤ n ^ 4 * (owned A).card := by
  have hcs {ι : Type} [Fintype ι] (f : ι → ℕ) :
      (∑ i, f i) ^ 2 ≤ Fintype.card ι * ∑ i, f i ^ 2 := by
    simpa only [one_mul, one_pow, sum_const, card_univ, smul_eq_mul, mul_one] using
      sum_mul_sq_le_sq_mul_sq univ (fun _ : ι => (1 : ℕ)) f
  have hd := hcs fun u => (neighbors A u).card
  rw [edge_degree_sum, wedge_count, Fintype.card_fin] at hd
  have hc := hcs fun z => (common A z).card
  rw [← rectangle_count, Fintype.card_prod, Fintype.card_fin] at hc
  calc
    A.card ^ 4 = (A.card ^ 2) ^ 2 := by ring
    _ ≤ (n * ∑ z, (common A z).card) ^ 2 := Nat.pow_le_pow_left hd _
    _ = n^2 * (∑ z, (common A z).card)^2 := by ring
    _ ≤ n^2 * ((n*n) * (owned A).card) := Nat.mul_le_mul_left _ hc
    _ = _ := by ring

theorem nonproper_bound {n : ℕ} (A : Finset (E n)) :
    (owned A).card ≤ (properOwned A).card + 2*n^3 := by
  classical
  let triples := (univ : Finset (V n × (V n × V n)))
  let left := triples.image fun z => ((z.1,z.1),z.2)
  let right := triples.image fun z => (z.2,(z.1,z.1))
  have cover : owned A ⊆ properOwned A ∪ (left ∪ right) := by
    intro z hz
    by_cases hl : z.1.1 = z.1.2
    · exact mem_union_right _ (mem_union_left _
        (mem_image.2 ⟨(z.1.1,z.2), mem_univ _, Prod.ext (Prod.ext rfl hl) rfl⟩))
    by_cases hr : z.2.1 = z.2.2
    · exact mem_union_right _ (mem_union_right _
        (mem_image.2 ⟨(z.2.1,z.1), mem_univ _, Prod.ext rfl (Prod.ext rfl hr)⟩))
    exact mem_union_left _ (mem_filter.2 ⟨hz,hl,hr⟩)
  have ct : triples.card = n^3 := by simp [triples, Fintype.card_prod, pow_succ, mul_assoc]
  have cl : left.card ≤ triples.card := card_image_le
  have cr : right.card ≤ triples.card := card_image_le
  have h := (card_le_card cover).trans (card_union_le _ _)
  have hb := card_union_le left right
  omega

def available {n : ℕ} (A : Finset (E n)) (L R : Finset (V n)) :=
  A.filter fun x => x.1 ∉ L ∧ x.2 ∉ R

theorem available_card {n : ℕ} (A : Finset (E n)) (L R : Finset (V n)) :
    A.card ≤ (available A L R).card + (L.card + R.card)*n := by
  have inc : A ⊆ available A L R ∪ (L ×ˢ univ ∪ univ ×ˢ R) := by
    intro z hz
    by_cases hl : z.1 ∈ L
    · exact mem_union_right _ (mem_union_left _ (mem_product.2 ⟨hl,mem_univ _⟩))
    by_cases hr : z.2 ∈ R
    · exact mem_union_right _ (mem_union_right _ (mem_product.2 ⟨mem_univ _,hr⟩))
    exact mem_union_left _ (mem_filter.2 ⟨hz,hl,hr⟩)
  have h := (card_le_card inc).trans (card_union_le _ _)
  have hb := card_union_le (L ×ˢ (univ : Finset (Fin n))) ((univ : Finset (Fin n)) ×ˢ R)
  rw [card_product, card_product, card_univ, Fintype.card_fin] at hb
  nlinarith

theorem owned_square_rate {n d : ℕ} (A : Finset (E n)) (L R : Finset (V n))
    (hn : 64*d^4 ≤ n) (hpos : 0 < n) (hd : n*n ≤ d*A.card)
    (hused : 2*d*(L.card + R.card) ≤ n) :
    n^4 ≤ 32*d^4 * (properOwned (available A L R)).card := by
  let B := available A L R
  have rem := available_card A L R
  change A.card ≤ B.card + _ at rem
  have hrem : n*n ≤ (2*d)*B.card := by
    have h1 := Nat.mul_le_mul_left (2*d) rem
    have h2 := Nat.mul_le_mul_right n hused
    nlinarith only [hd,h1,h2]
  have h4 := Nat.pow_le_pow_left hrem 4
  have hhom := Nat.mul_le_mul_left ((2*d)^4) (hom_lower B)
  have hpos4 : 0 < n^4 := by positivity
  have hquant : n^4 ≤ 16*d^4 * (owned B).card := by
    apply Nat.le_of_mul_le_mul_left (a := n^4)
    · calc
        n^4 * n^4 = (n*n)^4 := by ring
        _ ≤ ((2*d)*B.card)^4 := h4
        _ = (2*d)^4 * B.card^4 := by ring
        _ ≤ (2*d)^4 * (n^4 * (owned B).card) := hhom
        _ = _ := by ring
    · exact hpos4
  have hdiag := Nat.mul_le_mul_left (32*d^4) (nonproper_bound B)
  have hroom := Nat.mul_le_mul_right (n^3) hn
  nlinarith only [hquant, hdiag, hroom]

end SpanningPathSquare

end

section

namespace SpanningPathSampling
open Finset SpanningPathFrame

def combine {ι κ α : Type} (a : ι ↪ α) (b : κ ↪ α) (h : ∀ i j, a i ≠ b j) : ι ⊕ κ ↪ α :=
  ⟨Sum.elim a b, by
    rintro (i|j) (i'|j') e
    · exact congrArg Sum.inl (a.injective e)
    · exact (h i j' e).elim
    · exact (h i' j e.symm).elim
    · exact congrArg Sum.inr (b.injective e)⟩

def draw {ι α β : Type} (a : ι ↪ α) (b : ι ↪ β) (q : Fin 2 ↪ α) (f : Label a b) :=
  (f.1 (q 0), f.1 (q 1))

def blocked {ι β : Type} [Fintype ι] [DecidableEq β] (b : ι ↪ β) := univ.image b

def Valid {ι β : Type} [Fintype ι] [DecidableEq β] (b : ι ↪ β) (r : β × β) : Prop :=
  r.1 ≠ r.2 ∧ r.1 ∉ blocked b ∧ r.2 ∉ blocked b

theorem valid_draw {ι α β : Type} [Fintype ι] [DecidableEq β]
    (a : ι ↪ α) (b : ι ↪ β) (q : Fin 2 ↪ α) (fresh : ∀ i j, a i ≠ q j) (f : Label a b) :
    Valid b (draw a b q f) := by
  have out j : f.1 (q j) ∉ blocked b := by
    intro h
    obtain ⟨i,_,hi⟩ := mem_image.1 h
    exact fresh i j (f.1.injective ((f.2 i).trans hi))
  exact ⟨fun h => (by decide : (0 : Fin 2) ≠ 1) (q.injective (f.1.injective h)),out 0,out 1⟩

def pairEmb {β : Type} (z : β × β) (h : z.1 ≠ z.2) : Fin 2 ↪ β :=
  ⟨fun i => if i=0 then z.1 else z.2, by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all⟩

theorem draw_fiber {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (a : ι ↪ α) (b : ι ↪ β) (q : Fin 2 ↪ α) (fresh : ∀ i j, a i ≠ q j)
    (card : Fintype.card α = Fintype.card β) (r : β × β) (hr : Valid b r) :
    Nat.card {f : Label a b // draw a b q f = r} = (Fintype.card α-(Fintype.card ι+2)).factorial := by
  classical
  let v := pairEmb r hr.1
  have hv i j : b i ≠ v j := by
    have hb : b i ∈ blocked b := mem_image_of_mem _ (mem_univ i)
    fin_cases j
    · change b i ≠ r.1
      exact fun eq => hr.2.1 (eq ▸ hb)
    · change b i ≠ r.2
      exact fun eq => hr.2.2 (eq ▸ hb)
  let e : {f : Label a b // draw a b q f = r} ≃ Label (combine a q fresh) (combine b v hv) :=
    { toFun := fun x => ⟨x.1.1,fun z => by
        rcases z with i | j
        · exact x.1.2 i
        · fin_cases j
          · exact congrArg Prod.fst x.2
          · exact congrArg Prod.snd x.2⟩
      invFun := fun x => ⟨⟨x.1,fun i => x.2 (.inl i)⟩,Prod.ext (x.2 (.inr 0)) (x.2 (.inr 1))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, label_card _ _ card,Fintype.card_sum,Fintype.card_fin]

theorem draw_fiber_le {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (a : ι ↪ α) (b : ι ↪ β) (q : Fin 2 ↪ α) (fresh : ∀ i j, a i ≠ q j)
    (card : Fintype.card α = Fintype.card β) (r : β × β) :
    Nat.card {f : Label a b // draw a b q f = r} ≤ (Fintype.card α-(Fintype.card ι+2)).factorial := by
  by_cases hr : Valid b r
  · exact (draw_fiber a b q fresh card r hr).le
  · have : IsEmpty {f : Label a b // draw a b q f = r} :=
      ⟨fun x => hr (x.2 ▸ valid_draw a b q fresh x.1)⟩
    simp

def pairedFiber {U V α β : Type} (f : U → α) (g : V → β) (s : α × β) :
    {x : U × V // (f x.1, g x.2) = s} ≃ {u // f u = s.1} × {v // g v = s.2} where
  toFun x := (⟨x.1.1,congrArg Prod.fst x.2⟩,⟨x.1.2,congrArg Prod.snd x.2⟩)
  invFun x := ⟨(x.1.1,x.2.1),Prod.ext x.1.2 x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem weighted_count {U α : Type} [Fintype U] [Fintype α] [DecidableEq α]
    (f : U → α) (S : Finset α) (K p : ℕ)
    (upper : ∀ s, Nat.card {u // f u = s} ≤ K)
    (exactly : ∀ s ∈ S, Nat.card {u // f u = s} = K)
    (h : Fintype.card α ≤ p*S.card) :
    Fintype.card U ≤ p*(univ.filter fun u => f u ∈ S).card := by
  classical
  have count (s : α) : (univ.filter fun u => f u = s).card = Nat.card {u // f u = s} := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have hu : Fintype.card U ≤ Fintype.card α * K := by
    calc
      _ = ∑ s : α, (univ.filter fun u => f u = s).card := by simp [sum_card_fiberwise_eq_card_filter]
      _ ≤ ∑ _ : α, K := sum_le_sum (fun s _ => (count s).le.trans (upper s))
      _ = _ := by simp
  have hg : (univ.filter fun u => f u ∈ S).card = S.card*K := by
    rw [← sum_card_fiberwise_eq_card_filter univ S f]
    exact sum_const_nat (fun s hs => (count s).trans (exactly s hs))
  rw [hg]
  exact hu.trans (by simpa [Nat.mul_assoc] using Nat.mul_le_mul_right K h)

theorem ownership_draw {n d : ℕ} {ιL ιR αL αR : Type}
    [Fintype ιL] [Fintype ιR] [Fintype αL] [Fintype αR] [DecidableEq αL] [DecidableEq αR]
    (aL : ιL ↪ αL) (aR : ιR ↪ αR) (bL : ιL ↪ Fin n) (bR : ιR ↪ Fin n)
    (qL : Fin 2 ↪ αL) (qR : Fin 2 ↪ αR)
    (freshL : ∀ i j, aL i ≠ qL j) (freshR : ∀ i j, aR i ≠ qR j)
    (sizeL : Fintype.card αL = Fintype.card (Fin n)) (sizeR : Fintype.card αR = Fintype.card (Fin n))
    (A : Finset (SpanningPathSquare.E n)) (hn : 64*d^4 ≤ n) (hpos : 0<n)
    (hd : n*n ≤ d*A.card) (hused : 2*d*((blocked bL).card+(blocked bR).card) ≤ n) :
    Nat.card (Label aL bL × Label aR bR) ≤ 32*d^4 *
      Nat.card {u : Label aL bL × Label aR bR //
        (draw aL bL qL u.1, draw aR bR qR u.2) ∈ SpanningPathSquare.owned A} := by
  classical
  let B := SpanningPathSquare.available A (blocked bL) (blocked bR)
  let S := SpanningPathSquare.properOwned B
  have hv {s : SpanningPathSquare.Square n} (hs : s ∈ S) : Valid bL s.1 ∧ Valid bR s.2 := by
    simp only [S, B, SpanningPathSquare.properOwned, SpanningPathSquare.owned,
      SpanningPathSquare.available, mem_filter,mem_univ,true_and] at hs
    exact ⟨⟨hs.2.1,hs.1.1.2.1,hs.1.2.2.2.2.1⟩,⟨hs.2.2,hs.1.1.2.2,hs.1.2.2.2.2.2⟩⟩
  have sub : S ⊆ SpanningPathSquare.owned A := by
    intro s hs
    simp only [S, B, SpanningPathSquare.properOwned, SpanningPathSquare.owned,
      SpanningPathSquare.available, mem_filter,mem_univ,true_and] at hs ⊢
    exact ⟨hs.1.1.1,hs.1.2.1.1,hs.1.2.2.1.1,hs.1.2.2.2.1⟩
  let f := draw aL bL qL
  let g := draw aR bR qR
  let K := (Fintype.card αL - (Fintype.card ιL+2)).factorial *
    (Fintype.card αR - (Fintype.card ιR+2)).factorial
  have cnt := weighted_count (fun u : Label aL bL × Label aR bR => (f u.1,g u.2))
    S K (32*d^4) (fun s => by
      rw [Nat.card_congr (pairedFiber f g s), Nat.card_prod]
      exact Nat.mul_le_mul (draw_fiber_le aL bL qL freshL sizeL s.1)
        (draw_fiber_le aR bR qR freshR sizeR s.2)) (fun s hs => by
      rw [Nat.card_congr (pairedFiber f g s), Nat.card_prod,draw_fiber _ _ _ freshL sizeL _ (hv hs).1,
        draw_fiber _ _ _ freshR sizeR _ (hv hs).2]) (by
      have bound := SpanningPathSquare.owned_square_rate A (blocked bL) (blocked bR) hn hpos hd hused
      have size : Fintype.card (SpanningPathSquare.Square n) = n^4 := by
        simp [SpanningPathSquare.Square,Fintype.card_prod]; ring
      rw [size]; exact bound)
  let U := Label aL bL × Label aR bR
  have inc : (univ.filter fun u : U => (f u.1,g u.2) ∈ S) ⊆
      (univ.filter fun u : U => (f u.1,g u.2) ∈ SpanningPathSquare.owned A) := by
    intro u hu
    simp only [mem_filter,mem_univ,true_and] at hu ⊢
    exact sub hu
  have bound := cnt.trans (Nat.mul_le_mul_left (32*d^4) (card_le_card inc))
  have m : (univ.filter fun u : U => (f u.1,g u.2) ∈ SpanningPathSquare.owned A).card =
      Nat.card {u : U // (f u.1,g u.2) ∈ SpanningPathSquare.owned A} := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  change Nat.card U ≤ 32*d^4 * Nat.card {u : U // (f u.1,g u.2) ∈ SpanningPathSquare.owned A}
  rw [Nat.card_eq_fintype_card (α := U),← m]
  exact bound

end SpanningPathSampling

end

section

namespace SpanningPathMoment
open Finset

theorem chain_miss {U : Type} {t : ℕ} (ht : 0 < t) (X : ℕ → Finset U)
    (h : ∀ i < 4*t, t*(X (i+1)).card ≤ (t-1)*(X i).card) :
    16*(X (4*t)).card ≤ (X 0).card := by
  have chain : ∀ i ≤ 4*t, t^i*(X i).card ≤ (t-1)^i*(X 0).card := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      calc
        _ = t^i*(t*(X (i+1)).card) := by ring
        _ ≤ t^i*((t-1)*(X i).card) := Nat.mul_le_mul_left _ (h i (by omega))
        _ = (t-1)*(t^i*(X i).card) := by ring
        _ ≤ (t-1)*((t-1)^i*(X 0).card) := Nat.mul_le_mul_left _ (ih (by omega))
        _ = _ := by ring
  have hc := Nat.mul_le_mul_left 16 (chain _ le_rfl)
  have hb := Nat.mul_le_mul_right (X 0).card (bank_tail t ht)
  refine Nat.le_of_mul_le_mul_left ?_ (pow_pos ht (4*t))
  · calc
      _ = 16*(t^(4*t)*(X (4*t)).card) := by ring
      _ ≤ 16*((t-1)^(4*t)*(X 0).card) := hc
      _ = (16*(t-1)^(4*t))*(X 0).card := by ring
      _ ≤ _ := hb

theorem chain_step {U : Type} (X : Finset U) (hit : U → Prop) [DecidablePred hit]
    {t : ℕ} (ht : 0 < t) (h : X.card ≤ t*(X.filter hit).card) :
    t*(X.filter fun u => ¬hit u).card ≤ (t-1)*X.card := by
  have hc := X.card_filter_add_card_filter_not hit
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  simp only [Nat.add_one_sub_one]
  have hb := congrArg (a * ·) hc
  nlinarith only [h,hb,hc]

theorem three_banks {U : Type} [DecidableEq U] (T : Finset U) (hit : Fin 3 → U → Prop)
    [∀ j, DecidablePred (hit j)] (h : ∀ j, 16*(T.filter fun u => ¬hit j u).card ≤ T.card) :
    5*T.card ≤ 8*(T.filter fun u => ∀ j, hit j u).card := by
  classical
  let bad (j : Fin 3) := T.filter fun u => ¬hit j u
  let anyBad := T.filter fun u => ¬∀ j, hit j u
  have eq : anyBad = univ.biUnion bad := by
    ext u
    simp [anyBad,bad]
  have hb : anyBad.card ≤ ∑ j, (bad j).card := eq ▸ card_biUnion_le
  have ha : 16*∑ j, (bad j).card ≤ 3*T.card := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _ : Fin 3, T.card := sum_le_sum (fun j _ => h j)
      _ = _ := by simp
  have hc := T.card_filter_add_card_filter_not (fun u => ∀ j, hit j u)
  change _ + anyBad.card = _ at hc
  omega

end SpanningPathMoment

end

section

namespace SpanningPathSampling

open Finset SpanningPathFrame SpanningPathMoment

abbrev BankSite (k d : ℕ) := Fin k × Fin 3 × Fin (128 * d ^ 4)

private def queryPair {σ α : Type} (q : σ × Fin 2 ↪ α) (s : σ) : Fin 2 ↪ α :=
  ⟨fun b => q (s, b), fun _ _ h => congrArg Prod.snd (q.injective h)⟩

def squareAt {σ αL αR ιL ιR : Type} {n : ℕ}
    (aL : ιL ↪ αL) (aR : ιR ↪ αR) (bL : ιL ↪ Fin n) (bR : ιR ↪ Fin n)
    (qL : σ × Fin 2 ↪ αL) (qR : σ × Fin 2 ↪ αR) (s : σ)
    (u : Label aL bL × Label aR bR) : SpanningPathSquare.Square n :=
  (draw aL bL (queryPair qL s) u.1, draw aR bR (queryPair qR s) u.2)

abbrev ownedAt {k d n : ℕ} {αL αR ιL ιR : Type}
    (aL : ιL ↪ αL) (aR : ιR ↪ αR) (bL : ιL ↪ Fin n) (bR : ιR ↪ Fin n)
    (qL : BankSite k d × Fin 2 ↪ αL) (qR : BankSite k d × Fin 2 ↪ αR)
    (owners : Fin 3 → Finset (SpanningPathSquare.E n)) (s : BankSite k d)
    (u : Label aL bL × Label aR bR) : Prop :=
  squareAt aL aR bL bR qL qR s u ∈ SpanningPathSquare.owned (owners s.2.1)

noncomputable def kept {k d n : ℕ} {αL αR ιL ιR : Type}
    (aL : ιL ↪ αL) (aR : ιR ↪ αR) (bL : ιL ↪ Fin n) (bR : ιR ↪ Fin n)
    (qL : BankSite k d × Fin 2 ↪ αL) (qR : BankSite k d × Fin 2 ↪ αR)
    (owners : Fin 3 → Finset (SpanningPathSquare.E n)) (u : Label aL bL × Label aR bR) :
    Finset (Fin k) := by
  classical
  exact univ.filter fun g => ∀ h, ∃ t, ownedAt aL aR bL bR qL qR owners (g, h, t) u

theorem mem_kept {k d n : ℕ} {αL αR ιL ιR : Type}
    (aL : ιL ↪ αL) (aR : ιR ↪ αR) (bL : ιL ↪ Fin n) (bR : ιR ↪ Fin n)
    (qL : BankSite k d × Fin 2 ↪ αL) (qR : BankSite k d × Fin 2 ↪ αR)
    (owners : Fin 3 → Finset (SpanningPathSquare.E n)) (u : Label aL bL × Label aR bR)
    (g : Fin k) : g ∈ kept aL aR bL bR qL qR owners u ↔
      ∀ h, ∃ t, ownedAt aL aR bL bR qL qR owners (g, h, t) u := by
  simp [kept]

private theorem pair_eq_iff {α : Type} (f g : Fin 2 → α) :
    (f 0, f 1) = (g 0, g 1) ↔ ∀ j, f j = g j := by
  constructor
  · intro h j
    fin_cases j
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  · intro h
    exact Prod.ext (h 0) (h 1)

private theorem card_members {U : Type} (X : Finset U) : Nat.card ↥X = X.card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]

private theorem conditional_ownership {n d : ℕ} {σ αL αR ιL ιR : Type}
    [Fintype σ] [Fintype αL] [Fintype αR] [Fintype ιL] [Fintype ιR]
    [DecidableEq αL] [DecidableEq αR]
    (aL : ιL ↪ αL) (aR : ιR ↪ αR) (bL : ιL ↪ Fin n) (bR : ιR ↪ Fin n)
    (qL : σ × Fin 2 ↪ αL) (qR : σ × Fin 2 ↪ αR)
    (freshL : ∀ i s b, aL i ≠ qL (s, b)) (freshR : ∀ i s b, aR i ≠ qR (s, b))
    (sizeL : Fintype.card αL = Fintype.card (Fin n)) (sizeR : Fintype.card αR = Fintype.card (Fin n))
    (S : Finset σ) (s : σ) (fresh : s ∉ S)
    (A : Finset (SpanningPathSquare.E n)) (hn : 64 * d ^ 4 ≤ n) (hpos : 0 < n)
    (hd : n * n ≤ d * A.card) (budget : 2 * d * (Fintype.card ιL + Fintype.card ιR + 4 * S.card) ≤ n)
    (selected : Label aL bL × Label aR bR → Prop) [DecidablePred selected]
    (depends : ∀ u v, (∀ z ∈ S, squareAt aL aR bL bR qL qR z u =
      squareAt aL aR bL bR qL qR z v) → (selected u ↔ selected v)) :
    (univ.filter selected).card ≤ 32 * d ^ 4 * ((univ.filter selected).filter
      fun u => squareAt aL aR bL bR qL qR s u ∈ SpanningPathSquare.owned A).card := by
  classical
  let U := Label aL bL × Label aR bR
  let V := ↥S → SpanningPathSquare.Square n
  let view (u : U) : V := fun z => squareAt aL aR bL bR qL qR z.val u
  let X := univ.filter selected
  let hit (u : U) := squareAt aL aR bL bR qL qR s u ∈ SpanningPathSquare.owned A
  let fiber (v : V) := X.filter fun u => view u = v
  have local_bound (v : V) : (fiber v).card ≤ 32 * d ^ 4 * ((fiber v).filter hit).card := by
    by_cases hw : (fiber v).Nonempty
    · obtain ⟨w, hw⟩ := hw
      have hview : view w = v := (mem_filter.mp hw).2
      have hselected : selected w := (mem_filter.mp (mem_filter.mp hw).1).2
      let pastL : (↥S × Fin 2) ↪ αL :=
        ⟨fun z => qL (z.1.val, z.2), fun x y h => by
          have eq : (x.1.val, x.2) = (y.1.val, y.2) := qL.injective h
          exact Prod.ext (Subtype.ext (congrArg Prod.fst eq)) (congrArg (@Prod.snd σ (Fin 2)) eq)⟩
      let pastR : (↥S × Fin 2) ↪ αR :=
        ⟨fun z => qR (z.1.val, z.2), fun x y h => by
          have eq : (x.1.val, x.2) = (y.1.val, y.2) := qR.injective h
          exact Prod.ext (Subtype.ext (congrArg Prod.fst eq)) (congrArg (@Prod.snd σ (Fin 2)) eq)⟩
      let aL' := combine aL pastL (fun i z => freshL i _ _)
      let aR' := combine aR pastR (fun i z => freshR i _ _)
      let bL' := combine bL (pastL.trans w.1.1.toEmbedding)
        (fun i z e => freshL i _ _ (w.1.1.injective ((w.1.2 i).trans e)))
      let bR' := combine bR (pastR.trans w.2.1.toEmbedding)
        (fun i z e => freshR i _ _ (w.2.1.injective ((w.2.2 i).trans e)))
      have extL (i : ιL ⊕ (↥S × Fin 2)) (b : Fin 2) : aL' i ≠ queryPair qL s b := by
        rcases i with i | ⟨z, c⟩
        · exact freshL i s b
        · intro e
          have hz : z.val = s := congrArg Prod.fst (qL.injective e)
          exact fresh (hz ▸ z.property)
      have extR (i : ιR ⊕ (↥S × Fin 2)) (b : Fin 2) : aR' i ≠ queryPair qR s b := by
        rcases i with i | ⟨z, c⟩
        · exact freshR i s b
        · intro e
          have hz : z.val = s := congrArg Prod.fst (qR.injective e)
          exact fresh (hz ▸ z.property)
      have used : 2 * d * ((blocked bL').card + (blocked bR').card) ≤ n := by
        rw [blocked, blocked, card_image_of_injective _ bL'.injective,
          card_image_of_injective _ bR'.injective]
        simp only [card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
        have he : Fintype.card ιL + S.card * 2 + (Fintype.card ιR + S.card * 2) =
            Fintype.card ιL + Fintype.card ιR + 4 * S.card := by omega
        rwa [he]
      have in_fiber (u : U) : u ∈ fiber v ↔
          ∀ z : ↥S, ∀ b : Fin 2, u.1.1 (qL (z.val, b)) = w.1.1 (qL (z.val, b)) ∧
            u.2.1 (qR (z.val, b)) = w.2.1 (qR (z.val, b)) := by
        constructor
        · intro hu z b
          have e := congrFun ((mem_filter.mp hu).2.trans hview.symm) z
          exact ⟨(pair_eq_iff (fun c => u.1.1 (qL (z.val, c))) (fun c => w.1.1 (qL (z.val, c)))).mp
              (congrArg Prod.fst e) b,
            (pair_eq_iff (fun c => u.2.1 (qR (z.val, c))) (fun c => w.2.1 (qR (z.val, c)))).mp
              (congrArg Prod.snd e) b⟩
        · intro h
          have equal (z : ↥S) : view u z = view w z :=
            Prod.ext ((pair_eq_iff _ _).mpr fun b => (h z b).1)
              ((pair_eq_iff _ _).mpr fun b => (h z b).2)
          have sel := (depends u w (fun z hz => equal ⟨z, hz⟩)).mpr hselected
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, sel⟩, (funext equal).trans hview⟩
      let U' := Label aL' bL' × Label aR' bR'
      let e : ↥(fiber v) ≃ U' :=
        { toFun := fun u => (⟨u.1.1.1, fun i => by
            rcases i with i | ⟨z, b⟩
            · exact u.1.1.2 i
            · exact ((in_fiber u.1).mp u.2 z b).1⟩,
          ⟨u.1.2.1, fun i => by
            rcases i with i | ⟨z, b⟩
            · exact u.1.2.2 i
            · exact ((in_fiber u.1).mp u.2 z b).2⟩)
          invFun := fun u => ⟨(⟨u.1.1, fun i => u.1.2 (.inl i)⟩, ⟨u.2.1, fun i => u.2.2 (.inl i)⟩),
            in_fiber _ |>.mpr (fun z b => ⟨u.1.2 (.inr (z, b)), u.2.2 (.inr (z, b))⟩)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let hit' (u : U') :=
        (draw aL' bL' (queryPair qL s) u.1, draw aR' bR' (queryPair qR s) u.2) ∈ SpanningPathSquare.owned A
      let eHit : ↥((fiber v).filter hit) ≃ {u : U' // hit' u} :=
        { toFun := fun u => ⟨e ⟨u.1, (mem_filter.mp u.2).1⟩, (mem_filter.mp u.2).2⟩
          invFun := fun u => ⟨(e.symm u.1).val, mem_filter.mpr ⟨(e.symm u.1).property, u.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← card_members (fiber v), ← card_members ((fiber v).filter hit), Nat.card_congr e, Nat.card_congr eHit]
      exact ownership_draw aL' aR' bL' bR' (queryPair qL s) (queryPair qR s) extL extR
        sizeL sizeR A hn hpos hd used
    · simp [not_nonempty_iff_eq_empty.mp hw]
  have fibers (Y : Finset U) : Y.card = ∑ v : V, (Y.filter fun u => view u = v).card :=
    card_eq_sum_card_fiberwise (f := view) (t := univ) (fun _ _ => mem_univ _)
  change X.card ≤ 32 * d ^ 4 * (X.filter hit).card
  rw [fibers X, fibers (X.filter hit), mul_sum]
  apply sum_le_sum
  intro v _
  simpa only [fiber, filter_filter, and_comm] using local_bound v

theorem bank_moment {k d n : ℕ} {αL αR ιL ιR : Type}
    [Fintype αL] [Fintype αR] [Fintype ιL] [Fintype ιR] [DecidableEq αL] [DecidableEq αR]
    (aL : ιL ↪ αL) (aR : ιR ↪ αR) (bL : ιL ↪ Fin n) (bR : ιR ↪ Fin n)
    (qL : BankSite k d × Fin 2 ↪ αL) (qR : BankSite k d × Fin 2 ↪ αR)
    (freshL : ∀ i s b, aL i ≠ qL (s, b)) (freshR : ∀ i s b, aR i ≠ qR (s, b))
    (sizeL : Fintype.card αL = Fintype.card (Fin n)) (sizeR : Fintype.card αR = Fintype.card (Fin n))
    (owners : Fin 3 → Finset (SpanningPathSquare.E n)) (density : ∀ h, n * n ≤ d * (owners h).card)
    (hn : 64 * d ^ 4 ≤ n) (hpos : 0 < n) (hd : 0 < d)
    (budget : 2 * d * (Fintype.card ιL + Fintype.card ιR + 4 * Fintype.card (BankSite k d)) ≤ n) :
    16 ^ k * (∑ u : Label aL bL × Label aR bR, 2 ^ (k - (kept aL aR bL bR qL qR owners u).card)) ≤
      11 ^ k * Fintype.card (Label aL bL × Label aR bR) * 2 ^ k := by
  classical
  let U := Label aL bL × Label aR bR
  let J := kept aL aR bL bR qL qR owners
  let owned := ownedAt aL aR bL bR qL qR owners
  let C := 32 * d ^ 4
  have Cpos : 0 < C := by dsimp [C]; positivity
  have width : 4 * C = 128 * d ^ 4 := by dsimp [C]; ring
  refine masked_moment J ?_
  intro g p
  dsimp only
  let keepCount (u : U) := misses (J u) g.val = p.val
  let T := (univ : Finset U).filter keepCount
  let bankHit (h : Fin 3) (u : U) := ∃ t, owned (g, h, t) u
  have miss_bank (h : Fin 3) : 16 * (T.filter fun u => ¬bankHit h u).card ≤ T.card := by
    let selected (i : ℕ) (u : U) := keepCount u ∧ ∀ t : Fin (128 * d ^ 4), t.val < i → ¬owned (g, h, t) u
    let X (i : ℕ) := (univ : Finset U).filter (selected i)
    have transition (i : ℕ) (hi : i < 4 * C) : C * (X (i + 1)).card ≤ (C - 1) * (X i).card := by
      let t : Fin (128 * d ^ 4) := ⟨i, width ▸ hi⟩
      let s : BankSite k d := (g, h, t)
      let P := (univ : Finset (BankSite k d)).filter fun z =>
        z.1.val < g.val ∨ (z.1 = g ∧ z.2.1 = h ∧ z.2.2.val < i)
      have fresh : s ∉ P := by simp [P, s, t]
      have used : 2 * d * (Fintype.card ιL + Fintype.card ιR + 4 * P.card) ≤ n :=
        (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (card_le_univ P)) _)).trans budget
      have stable (u v : U) (agree : ∀ z ∈ P, squareAt aL aR bL bR qL qR z u =
          squareAt aL aR bL bR qL qR z v) : selected i u ↔ selected i v := by
        have hit_iff (z : BankSite k d) (hz : z ∈ P) : owned z u ↔ owned z v := by
          change squareAt aL aR bL bR qL qR z u ∈ _ ↔ squareAt aL aR bL bR qL qR z v ∈ _
          rw [agree z hz]
        have prior_mask : misses (J u) g.val = misses (J v) g.val := by
          unfold misses
          apply congrArg Finset.card
          ext j
          simp only [mem_filter, mem_univ, true_and]
          by_cases hj : j.val < g.val
          · simp only [hj, true_and]
            apply not_congr
            simp only [J, mem_kept]
            apply forall_congr'
            intro b
            apply exists_congr
            intro r
            exact hit_iff (j, b, r) (mem_filter.mpr ⟨mem_univ _, Or.inl hj⟩)
          · simp [hj]
        refine and_congr ?_ ?_
        · change (misses (J u) g.val = p.val) ↔ (misses (J v) g.val = p.val)
          rw [prior_mask]
        · apply forall_congr'
          intro r
          apply imp_congr_right
          intro hr
          exact not_congr (hit_iff (g, h, r) (by simp [P, hr]))
      have positive := conditional_ownership aL aR bL bR qL qR freshL freshR sizeL sizeR
        P s fresh (owners h) hn hpos (density h) used (selected i) stable
      have upper := chain_step (X i) (owned s) Cpos positive
      have next : X (i + 1) = (X i).filter (fun u => ¬owned s u) := by
        ext u
        simp only [X, selected, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨hc, hm⟩
          exact ⟨⟨hc, fun r hr => hm r (by omega)⟩, hm t (by simp [t])⟩
        · rintro ⟨⟨hc, hm⟩, hs⟩
          refine ⟨hc, fun r hr => ?_⟩
          by_cases hr' : r.val < i
          · exact hm r hr'
          · have same : r = t := Fin.ext (by dsimp [t]; omega)
            subst r
            exact hs
      rw [next]
      exact upper
    have initial : X 0 = T := by
      ext u
      simp [X, selected, T]
    have final : X (4 * C) = T.filter (fun u => ¬bankHit h u) := by
      ext u
      simp only [X, selected, T, bankHit, mem_filter, mem_univ, true_and, not_exists, width]
      exact and_congr Iff.rfl ⟨fun hm t => hm t t.isLt, fun hm t _ => hm t⟩
    simpa only [initial, final] using chain_miss Cpos X transition
  have upper := three_banks T bankHit miss_bank
  have hf : (T.filter fun u => ∀ j, bankHit j u) = T.filter (fun u => g ∈ J u) := by
    ext u
    simp only [mem_filter, J, mem_kept, bankHit, owned]
  exact hf ▸ upper

end SpanningPathSampling

end

section

namespace SpanningPathWhole

open SpanningPathBlock SpanningPathGadget

abbrev QueryIndex (k t : ℕ) := Fin k × Fin 3 × Fin (t+1)

def pivotLeft {k t pad : ℕ} (i : Fin k) (g : Fin 3) (j : Fin (t+1)) (b : Bool) : Site k t pad :=
  mount i (leftAt j (port g b))

def pivotRight {k t pad : ℕ} (i : Fin k) (g : Fin 3) (j : Fin (t+1)) (b : Bool) : Site k t pad :=
  mount i (rightAt j (port g b))

theorem pivot_port_inj : Function.Injective (fun z : Fin 3 × Bool => port z.1 z.2) := by decide +kernel

private theorem port_label_inj {g h : Fin 3} {b c : Bool}
    (e : 4*g.val+b.toNat = 4*h.val+c.toNat) : g = h ∧ b = c := by
  cases b <;> cases c <;> simp at e
  all_goals first | exact ⟨Fin.ext (by omega), rfl⟩ | omega

private theorem left_base {k t pad : ℕ} (i : Fin k) (g : Fin 3) (j : Fin (t+1)) (b : Bool)
    (hj : j.val = 0) : pivotLeft (pad := pad) i g j b =
      .inr (.inl (i, .inl ⟨4*g.val+b.toNat, by
        have hg := g.isLt; cases b <;> simp <;> omega⟩)) := by
  have hv : 4*g.val+b.toNat < 48 := by have hg := g.isLt; cases b <;> simp <;> omega
  simp [pivotLeft, leftAt, hj, read_ports, mount, hv]

private theorem right_base {k t pad : ℕ} (i : Fin k) (g : Fin 3) (j : Fin (t+1)) (b : Bool)
    (hj : j.val = t) : pivotRight (pad := pad) i g j b =
      .inr (.inl (i, .inl ⟨4*g.val+2+b.toNat, by
        have hg := g.isLt; cases b <;> simp <;> omega⟩)) := by
  have hv : 4*g.val+2+b.toNat < 48 := by have hg := g.isLt; cases b <;> simp <;> omega
  simp [pivotRight, rightAt, hj, read_ports, mount, hv]

def interior {k t pad : ℕ} : Site k t pad → Option (Fin k × Fin (2*t) × Slot)
  | .inr (.inl (i, .inr (j,z))) => some (i,j,z)
  | _ => none

theorem interior_boundary {k t pad : ℕ} (i : Fin (k+1)) (b : Bool) :
    interior (boundary (t := t) (pad := pad) i b) = none := by
  by_cases h : i.val = 0 <;> simp [boundary, h, exitSite, interior]

theorem interior_left_base {k t pad : ℕ} (i : Fin k) (j : Fin (t+1)) (z : Slot)
    (hj : j.val = 0) : interior (mount (pad := pad) i (leftAt j z)) = none := by
  by_cases h : (edge false false z).1 < 48
  · simp [leftAt, hj, mount, h, interior]
  · simp [leftAt, hj, mount, h, interior_boundary]

theorem interior_right_base {k t pad : ℕ} (i : Fin k) (j : Fin (t+1)) (z : Slot)
    (hj : j.val = t) : interior (mount (pad := pad) i (rightAt j z)) = none := by
  by_cases h : (edge false false z).2 < 48
  · simp [rightAt, hj, mount, h, interior]
  · simp [rightAt, hj, mount, h, interior_boundary]

theorem interior_left {k t pad : ℕ} (i : Fin k) (j : Fin (t+1)) (z : Slot)
    (hj : j.val ≠ 0) : interior (mount (pad := pad) i (leftAt j z)) =
      some (i, ⟨2*j.val-1, by have := j.isLt; omega⟩, z) := by
  simp [leftAt, hj, mount, interior]

theorem interior_right {k t pad : ℕ} (i : Fin k) (j : Fin (t+1)) (z : Slot)
    (hj : j.val ≠ t) : interior (mount (pad := pad) i (rightAt j z)) =
      some (i, ⟨2*j.val, by have := j.isLt; omega⟩, z) := by
  simp [rightAt, hj, mount, interior]

theorem left_recover {k t pad : ℕ} {i i' : Fin k} {j j' : Fin (t+1)} {z z' : Slot}
    (hj' : j'.val ≠ 0) (he : mount (pad := pad) i (leftAt j z) = mount i' (leftAt j' z')) :
    i = i' ∧ j = j' ∧ z = z' := by
  have h := congrArg interior he
  rw [interior_left _ _ _ hj'] at h
  by_cases hj : j.val = 0
  · rw [interior_left_base _ _ _ hj] at h
    cases h
  · rw [interior_left _ _ _ hj] at h
    have hh := Option.some.inj h
    refine ⟨congrArg Prod.fst hh, Fin.ext ?_, congrArg (fun z => z.2.2) hh⟩
    have hd := congrArg (fun z => z.2.1.val) hh
    dsimp at hd
    omega

theorem right_recover {k t pad : ℕ} {i i' : Fin k} {j j' : Fin (t+1)} {z z' : Slot}
    (hj' : j'.val ≠ t) (he : mount (pad := pad) i (rightAt j z) = mount i' (rightAt j' z')) :
    i = i' ∧ j = j' ∧ z = z' := by
  have h := congrArg interior he
  rw [interior_right _ _ _ hj'] at h
  by_cases hj : j.val = t
  · rw [interior_right_base _ _ _ hj] at h
    cases h
  · rw [interior_right _ _ _ hj] at h
    have hh := Option.some.inj h
    refine ⟨congrArg Prod.fst hh, Fin.ext ?_, congrArg (fun z => z.2.2) hh⟩
    have hd := congrArg (fun z => z.2.1.val) hh
    dsimp at hd
    omega

private theorem pivotLeft_inj {k t pad : ℕ} : Function.Injective
    (fun z : QueryIndex k t × Bool => pivotLeft (pad := pad) z.1.1 z.1.2.1 z.1.2.2 z.2) := by
  rintro ⟨⟨i,g,j⟩,b⟩ ⟨⟨i',g',j'⟩,b'⟩ h
  change pivotLeft i g j b = pivotLeft i' g' j' b' at h
  have finish (e₁ : i = i') (e₂ : j = j') (e₃ : g = g') (e₄ : b = b') :
      ((i,g,j),b) = ((i',g',j'),b') := by rw [e₁,e₂,e₃,e₄]
  by_cases hj' : j'.val = 0
  · by_cases hj : j.val = 0
    · rw [left_base _ _ _ _ hj, left_base _ _ _ _ hj'] at h
      simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
      have he := port_label_inj (congrArg Fin.val h.2)
      exact finish h.1 (Fin.ext (hj.trans hj'.symm)) he.1 he.2
    · obtain ⟨_,he,_⟩ := left_recover hj h.symm
      exact False.elim (hj (he ▸ hj'))
  · obtain ⟨hi,hj,hz⟩ := left_recover hj' h
    have he : (g,b) = (g',b') := pivot_port_inj hz
    exact finish hi hj (congrArg Prod.fst he) (congrArg Prod.snd he)

private theorem pivotRight_inj {k t pad : ℕ} : Function.Injective
    (fun z : QueryIndex k t × Bool => pivotRight (pad := pad) z.1.1 z.1.2.1 z.1.2.2 z.2) := by
  rintro ⟨⟨i,g,j⟩,b⟩ ⟨⟨i',g',j'⟩,b'⟩ h
  change pivotRight i g j b = pivotRight i' g' j' b' at h
  have finish (e₁ : i = i') (e₂ : j = j') (e₃ : g = g') (e₄ : b = b') :
      ((i,g,j),b) = ((i',g',j'),b') := by rw [e₁,e₂,e₃,e₄]
  by_cases hj' : j'.val = t
  · by_cases hj : j.val = t
    · rw [right_base _ _ _ _ hj, right_base _ _ _ _ hj'] at h
      simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
      have he := congrArg Fin.val h.2
      have hn : 4*g.val+b.toNat = 4*g'.val+b'.toNat := by dsimp at he; omega
      obtain ⟨hg,hb⟩ := port_label_inj hn
      exact finish h.1 (Fin.ext (hj.trans hj'.symm)) hg hb
    · obtain ⟨_,he,_⟩ := right_recover hj h.symm
      exact False.elim (hj (he ▸ hj'))
  · obtain ⟨hi,hj,hz⟩ := right_recover hj' h
    have he : (g,b) = (g',b') := pivot_port_inj hz
    exact finish hi hj (congrArg Prod.fst he) (congrArg Prod.snd he)

def queryBit (b : Fin 2) : Bool := decide (b ≠ 0)

private theorem queryBit_inj : Function.Injective queryBit := by decide +kernel

def queryLeft (k t pad : ℕ) : (QueryIndex k t × Fin 2) ↪ Site k t pad :=
  ⟨fun z => pivotLeft z.1.1 z.1.2.1 z.1.2.2 (queryBit z.2), fun x y h => by
    have he : (x.1,queryBit x.2) = (y.1,queryBit y.2) := pivotLeft_inj h
    exact Prod.ext (congrArg (@Prod.fst _ Bool) he) (queryBit_inj (congrArg (@Prod.snd _ Bool) he))⟩

def queryRight (k t pad : ℕ) : (QueryIndex k t × Fin 2) ↪ Site k t pad :=
  ⟨fun z => pivotRight z.1.1 z.1.2.1 z.1.2.2 (queryBit z.2), fun x y h => by
    have he : (x.1,queryBit x.2) = (y.1,queryBit y.2) := pivotRight_inj h
    exact Prod.ext (congrArg (@Prod.fst _ Bool) he) (queryBit_inj (congrArg (@Prod.snd _ Bool) he))⟩

theorem left_ne_boundary {k t pad : ℕ} (i : Fin k) (g : Fin 3) (j : Fin (t+1)) (a : Bool)
    (q : Fin (k+1)) (b : Bool) : pivotLeft (pad := pad) i g j a ≠ boundary q b := by
  by_cases hj : j.val = 0
  · rw [left_base _ _ _ _ hj]
    by_cases hq : q.val = 0
    · simp [boundary, hq]
    · intro he
      simp only [boundary, hq, dite_false, exitSite, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at he
      have hn := congrArg Fin.val he.2
      have hg := g.isLt
      cases a <;> cases b <;> simp at hn <;> omega
  · intro he
    have hn := congrArg interior he
    rw [pivotLeft, interior_left _ _ _ hj, interior_boundary] at hn
    cases hn

theorem left_ne_padding {k t pad : ℕ} (i : Fin k) (g : Fin 3) (j : Fin (t+1)) (a b : Bool)
    (q : Fin pad) : pivotLeft i g j a ≠ .inr (.inr (b,q)) := by
  by_cases hj : j.val = 0
  · rw [left_base _ _ _ _ hj]; simp
  · simp [pivotLeft, leftAt, hj, mount]

theorem right_ne_padding {k t pad : ℕ} (i : Fin k) (g : Fin 3) (j : Fin (t+1)) (a b : Bool)
    (q : Fin pad) : pivotRight i g j a ≠ .inr (.inr (b,q)) := by
  by_cases hj : j.val = t
  · rw [right_base _ _ _ _ hj]; simp
  · simp [pivotRight, rightAt, hj, mount]

theorem pivot_left_side {k t pad : ℕ} (i : Fin k) (g : Fin 3) (j : Fin (t+1)) (b : Bool) :
    siteLeft (pivotLeft (pad := pad) i g j b) = true := by
  rw [pivotLeft, side_mount]
  exact (layer_sides j (port g b) (port g b)).1

theorem pivot_right_side {k t pad : ℕ} (i : Fin k) (g : Fin 3) (j : Fin (t+1)) (b : Bool) :
    siteLeft (pivotRight (pad := pad) i g j b) = false := by
  rw [pivotRight, side_mount]
  exact (layer_sides j (port g b) (port g b)).2

def queryLeftOnSide (k t pad : ℕ) :
    (QueryIndex k t × Fin 2) ↪ {v : Site k t pad // siteLeft v = true} :=
  ⟨fun z => ⟨queryLeft k t pad z, pivot_left_side _ _ _ _⟩,
    fun _ _ e => (queryLeft k t pad).injective (congrArg Subtype.val e)⟩

def queryRightOnSide (k t pad : ℕ) :
    (QueryIndex k t × Fin 2) ↪ {v : Site k t pad // siteLeft v = false} :=
  ⟨fun z => ⟨queryRight k t pad z, pivot_right_side _ _ _ _⟩,
    fun _ _ e => (queryRight k t pad).injective (congrArg Subtype.val e)⟩

end SpanningPathWhole

end

section

namespace SpanningPathWhole

open Finset SpanningPathBlock SpanningPathGadget SpanningPathShares
open Classical

abbrev WholeArc (k t pad : ℕ) := Site k t pad × Site k t pad

def pivotArc {k t pad : ℕ} (i : Fin k) (g : Fin 3) (j : Fin (t+1)) (a b : Bool) : WholeArc k t pad :=
  (pivotLeft i g j a, pivotRight i g j b)

private def matchArc {k t pad : ℕ} (w : Fin k → Word t) (i : Fin k) (j : Fin (t+1)) (z : Slot) :
    WholeArc k t pad :=
  (mount i (leftAt j z), mount i (rightAt j (phase (shareAt (w i) j) z)))

private def connectorArc {k t pad : ℕ} (i : Fin k) (j : Fin t) (z : Slot) : WholeArc k t pad :=
  (mount i (leftAt j.succ z), mount i (rightAt j.castSucc z))

private def extraArc {k t pad : ℕ} (z : Bool × Fin pad) : WholeArc k t pad :=
  if z.2.val % 2 = 0 then (padFrom z.2 z.1, padTo z.2 z.1) else (padTo z.2 z.1, padFrom z.2 z.1)

private def pivotSlot {k t : ℕ} (J : Finset (Fin k)) (piv : Fin k → Fin 3 → Fin (t+1))
    (i : Fin k) (j : Fin (t+1)) (z : Slot) : Prop :=
  i ∈ J ∧ ∃ g b, j = piv i g ∧ z = port g b

noncomputable def fixedRaw {k t pad : ℕ} (J : Finset (Fin k)) (piv : Fin k → Fin 3 → Fin (t+1))
    (base : Fin k → Word t) : Finset (WholeArc k t pad) := by
  classical
  exact (univ.biUnion fun i => ((univ : Finset (Fin (t+1) × Slot)).filter
    (fun z => ¬pivotSlot J piv i z.1 z.2)).image (fun z => matchArc base i z.1 z.2)) ∪
      (univ.biUnion fun i => (univ : Finset (Fin t × Slot)).image (fun z => connectorArc i z.1 z.2)) ∪
      univ.image extraArc

noncomputable def pivotRaw {k t pad : ℕ} (J : Finset (Fin k)) (piv : Fin k → Fin 3 → Fin (t+1))
    (banks : Finset (Fin 3)) (value : Fin k → Fin 3 → Bit) : Finset (WholeArc k t pad) :=
  ((J ×ˢ banks) ×ˢ (univ : Finset Bool)).image (fun z =>
    pivotArc z.1.1 z.1.2 (piv z.1.1 z.1.2) z.2 (xor z.2 (bit (value z.1.1 z.1.2))))

theorem mem_pivotRaw {k t pad : ℕ} (J : Finset (Fin k)) (piv : Fin k → Fin 3 → Fin (t+1))
    (banks : Finset (Fin 3)) (value : Fin k → Fin 3 → Bit) (e : WholeArc k t pad) :
    e ∈ pivotRaw J piv banks value ↔ ∃ i ∈ J, ∃ g ∈ banks, ∃ a : Bool,
      pivotArc i g (piv i g) a (xor a (bit (value i g))) = e := by
  constructor
  · intro he
    obtain ⟨⟨⟨i,g⟩,a⟩,hi,eq⟩ := mem_image.mp he
    obtain ⟨hm,hn⟩ := mem_product.mp (mem_product.mp hi).1
    exact ⟨i,hm,g,hn,a,eq⟩
  · rintro ⟨i,hi,g,hg,a,e⟩
    exact mem_image.mpr ⟨((i,g),a), mem_product.mpr ⟨mem_product.mpr ⟨hi,hg⟩,mem_univ _⟩,e⟩

private theorem mem_fixed {k t pad : ℕ} (J : Finset (Fin k)) (piv : Fin k → Fin 3 → Fin (t+1))
    (base : Fin k → Word t) (e : WholeArc k t pad) : e ∈ fixedRaw J piv base ↔
      ((∃ i j z, ¬pivotSlot J piv i j z ∧ matchArc base i j z = e) ∨
      (∃ i j z, connectorArc i j z = e)) ∨ ∃ z, extraArc z = e := by
  simp [fixedRaw, Prod.exists, or_assoc]

private theorem raw_mem {k t pad : ℕ} (w : Fin k → Word t) (e : WholeArc k t pad) :
    e ∈ rawEdges k t pad w ↔ ((∃ i j z, matchArc w i j z = e) ∨
      (∃ i j z, connectorArc i j z = e)) ∨ ∃ z, extraArc z = e := by
  constructor
  · intro he
    rcases mem_union.mp he with hl | hr
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp hl
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hi
      rcases mem_union.mp hq with h | h
      · obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
        obtain ⟨z,_,rfl⟩ := mem_image.mp hj
        exact Or.inl (Or.inl ⟨i,j,z,rfl⟩)
      · obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
        obtain ⟨z,_,rfl⟩ := mem_image.mp hj
        exact Or.inl (Or.inr ⟨i,j,z,rfl⟩)
    · obtain ⟨z,_,rfl⟩ := mem_image.mp hr
      exact Or.inr ⟨z,rfl⟩
  · rintro ((⟨i,j,z,rfl⟩ | ⟨i,j,z,rfl⟩) | ⟨z,rfl⟩)
    · have h : (leftAt j z, rightAt j (phase (shareAt (w i) j) z)) ∈ localEdges (w i) :=
        mem_union_left _ (mem_biUnion.mpr ⟨j,mem_univ _,mem_image_of_mem _ (mem_univ z)⟩)
      exact mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem (imageArc (mount i)) h⟩)
    · have h : (leftAt j.succ z, rightAt j.castSucc z) ∈ localEdges (w i) :=
        mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,mem_image_of_mem _ (mem_univ z)⟩)
      exact mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem (imageArc (mount i)) h⟩)
    · exact mem_union_right _ (mem_image_of_mem extraArc (mem_univ z))

private theorem match_at_port {k t pad : ℕ} (w : Fin k → Word t) (i : Fin k) (g : Fin 3)
    (j : Fin (t+1)) (a : Bool) : matchArc (pad := pad) w i j (port g a) =
      pivotArc i g j a (xor a (bit (w i g j))) := by
  simp only [matchArc, pivotArc, pivotLeft, pivotRight, phase_port, shareAt]

private theorem match_off_pivot {k t pad : ℕ} (J : Finset (Fin k)) (piv : Fin k → Fin 3 → Fin (t+1))
    (base w : Fin k → Word t) (off : ∀ i g j, i ∉ J ∨ j ≠ piv i g → w i g j = base i g j)
    (i : Fin k) (j : Fin (t+1)) (z : Slot) (h : ¬pivotSlot J piv i j z) :
    matchArc (pad := pad) w i j z = matchArc base i j z := by
  by_cases hp : ∃ g a, z = port g a
  · obtain ⟨g,a,rfl⟩ := hp
    have outside : i ∉ J ∨ j ≠ piv i g := by
      by_cases hi : i ∈ J
      · exact Or.inr (fun hj => h ⟨hi,g,a,hj,rfl⟩)
      · exact Or.inl hi
    rw [match_at_port, match_at_port, off i g j outside]
  · have not_port (g : Fin 3) (a : Bool) : z ≠ port g a := fun eq => hp ⟨g,a,eq⟩
    simp only [matchArc, static_phase not_port]

theorem pivot_raw_congr {k t pad : ℕ} (J : Finset (Fin k)) (piv : Fin k → Fin 3 → Fin (t+1))
    (banks : Finset (Fin 3)) (v v' : Fin k → Fin 3 → Bit)
    (equal : ∀ i ∈ J, ∀ g ∈ banks, v i g = v' i g) :
    pivotRaw (pad := pad) J piv banks v = pivotRaw J piv banks v' := by
  unfold pivotRaw
  apply image_congr
  rintro ⟨⟨i,g⟩,a⟩ hm
  obtain ⟨hi,hg⟩ := mem_product.mp (mem_product.mp hm).1
  simp only [equal i hi g hg]

theorem raw_partition {k t pad : ℕ} (J : Finset (Fin k)) (piv : Fin k → Fin 3 → Fin (t+1))
    (base w : Fin k → Word t) (banksA banksB : Finset (Fin 3))
    (cover : ∀ g, g ∈ banksA ∨ g ∈ banksB)
    (off : ∀ i g j, i ∉ J ∨ j ≠ piv i g → w i g j = base i g j) :
    rawEdges k t pad w = fixedRaw J piv base ∪
      pivotRaw J piv banksA (fun i g => w i g (piv i g)) ∪ pivotRaw J piv banksB (fun i g => w i g (piv i g)) := by
  classical
  ext e
  simp only [raw_mem, mem_union, mem_fixed, mem_pivotRaw]
  constructor
  · rintro ((⟨i,j,z,rfl⟩ | hj) | hp)
    · by_cases active : pivotSlot J piv i j z
      · obtain ⟨hi,g,a,rfl,rfl⟩ := active
        rcases cover g with ha | hb
        · exact Or.inl (Or.inr ⟨i,hi,g,ha,a,(match_at_port _ _ _ _ _).symm⟩)
        · exact Or.inr ⟨i,hi,g,hb,a,(match_at_port _ _ _ _ _).symm⟩
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨i,j,z,active,
          (match_off_pivot J piv base w off i j z active).symm⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hj)))
    · exact Or.inl (Or.inl (Or.inr hp))
  · rintro ((((⟨i,j,z,hn,rfl⟩ | hj) | hp) | ⟨i,_,g,_,a,rfl⟩) | ⟨i,_,g,_,a,rfl⟩)
    · exact Or.inl (Or.inl ⟨i,j,z,match_off_pivot J piv base w off i j z hn⟩)
    · exact Or.inl (Or.inr hj)
    · exact Or.inr hp
    · exact Or.inl (Or.inl ⟨i,piv i g,port g a,match_at_port _ _ _ _ _⟩)
    · exact Or.inl (Or.inl ⟨i,piv i g,port g a,match_at_port _ _ _ _ _⟩)

private theorem match_hits_pivot {k t pad : ℕ} (ht : 0 < t) (w : Fin k → Word t)
    (i i' : Fin k) (j j' : Fin (t+1)) (z : Slot) (g : Fin 3) (a b : Bool)
    (eq : matchArc (pad := pad) w i j z = pivotArc i' g j' a b) :
    i = i' ∧ j = j' ∧ ∃ c, z = port g c := by
  by_cases hj' : j'.val = 0
  · have hr : j'.val ≠ t := by omega
    obtain ⟨hi,hj,hp⟩ := right_recover hr (congrArg Prod.snd eq)
    let v := shareAt (w i) j
    refine ⟨hi,hj,xor b (v g),(phaseEquiv v).injective ?_⟩
    change phase v z = phase v (port g (xor b (v g)))
    rw [show phase v z = port g b from hp, phase_port]
    simp
  · obtain ⟨hi,hj,hp⟩ := left_recover hj' (congrArg Prod.fst eq)
    exact ⟨hi,hj,a,hp⟩

private theorem connector_ne_pivot {k t pad : ℕ} (i i' : Fin k) (j : Fin t) (j' : Fin (t+1))
    (z : Slot) (g : Fin 3) (a b : Bool) : connectorArc (pad := pad) i j z ≠ pivotArc i' g j' a b := by
  intro eq
  have hl : j.succ.val ≠ 0 := by simp
  have hr : j.castSucc.val ≠ t := Nat.ne_of_lt j.isLt
  obtain ⟨_,left,_⟩ := left_recover hl (congrArg Prod.fst eq.symm)
  obtain ⟨_,right,_⟩ := right_recover hr (congrArg Prod.snd eq.symm)
  have impossible := congrArg Fin.val (left.symm.trans right)
  change j.val+1 = j.val at impossible
  omega

private theorem extra_ne_pivot {k t pad : ℕ} (p : Bool × Fin pad) (i : Fin k) (g : Fin 3)
    (j : Fin (t+1)) (a b : Bool) : extraArc p ≠ pivotArc i g j a b := by
  unfold extraArc
  split
  · intro e
    exact right_ne_padding i g j b p.1 p.2 (congrArg Prod.snd e.symm)
  · intro e
    exact left_ne_padding i g j a p.1 p.2 (congrArg Prod.fst e.symm)

theorem fixed_disjoint_pivot {k t pad : ℕ} (ht : 0 < t) (J : Finset (Fin k))
    (piv : Fin k → Fin 3 → Fin (t+1)) (base : Fin k → Word t) (banks : Finset (Fin 3))
    (value : Fin k → Fin 3 → Bit) : Disjoint (fixedRaw (pad := pad) J piv base) (pivotRaw J piv banks value) := by
  refine disjoint_left.mpr fun e he hactive => ?_
  obtain ⟨i,hi,g,_,a,rfl⟩ := (mem_pivotRaw _ _ _ _ _).mp hactive
  rcases (mem_fixed _ _ _ _).mp he with ((⟨i',j,z,hn,eq⟩ | ⟨i',j,z,eq⟩) | ⟨p,eq⟩)
  · obtain ⟨rfl,rfl,b,rfl⟩ := match_hits_pivot ht _ _ _ _ _ _ _ _ _ eq
    exact hn ⟨hi,g,b,rfl,rfl⟩
  · exact connector_ne_pivot _ _ _ _ _ _ _ _ eq
  · exact extra_ne_pivot _ _ _ _ _ _ eq

end SpanningPathWhole

end

section

namespace SpanningPathWhole

open Finset SpanningPathBlock SpanningPathFrame SpanningPathShares SpanningPathSampling
open Classical

private def bankIndex {k t d : ℕ} (size : t+1 = 128*d^4) :
    (BankSite k d × Fin 2) ≃ (QueryIndex k t × Fin 2) :=
  ((Equiv.refl (Fin k)).prodCongr ((Equiv.refl (Fin 3)).prodCongr (finCongr size.symm))).prodCongr
    (Equiv.refl (Fin 2))

def bankQueryLeft {k t pad d : ℕ} (size : t+1 = 128*d^4) :
    (BankSite k d × Fin 2) ↪ LeftSite k t pad :=
  (bankIndex size).toEmbedding.trans (queryLeftOnSide k t pad)

def bankQueryRight {k t pad d : ℕ} (size : t+1 = 128*d^4) :
    (BankSite k d × Fin 2) ↪ RightSite k t pad :=
  (bankIndex size).toEmbedding.trans (queryRightOnSide k t pad)

theorem bank_query_left_fresh {k t h d : ℕ} (size : t+1 = 128*d^4)
    (a : Fin 2) (z : BankSite k d) (b : Fin 2) :
    firstPin k t h a ≠ bankQueryLeft size (z,b) := by
  intro eq
  have hv := congrArg Subtype.val eq
  exact left_ne_boundary z.1 z.2.1 ((finCongr size.symm) z.2.2) (queryBit b) 0 (finTwoEquiv a) hv.symm

theorem bank_query_right_fresh {k t h d : ℕ} (size : t+1 = 128*d^4)
    (a : Fin 2) (z : BankSite k d) (b : Fin 2) :
    lastPin k t h a ≠ bankQueryRight size (z,b) := by
  intro eq
  have hv := congrArg Subtype.val eq
  exact right_ne_padding z.1 z.2.1 ((finCongr size.symm) z.2.2) (queryBit b)
    (finTwoEquiv a) (Fin.last (2*h)) hv.symm

theorem bank_square_cast {k t pad d n : ℕ} {ιL ιR : Type} (size : t+1 = 128*d^4)
    (aL : ιL ↪ LeftSite k t pad) (aR : ιR ↪ RightSite k t pad) (bL : ιL ↪ Fin n) (bR : ιR ↪ Fin n)
    (u : Label aL bL × Label aR bR) (z : QueryIndex k t) :
    squareAt aL aR bL bR (bankQueryLeft size) (bankQueryRight size) (z.1,z.2.1,Fin.cast size z.2.2) u =
      ((u.1.1 (queryLeftOnSide k t pad (z,0)), u.1.1 (queryLeftOnSide k t pad (z,1))),
       (u.2.1 (queryRightOnSide k t pad (z,0)), u.2.1 (queryRightOnSide k t pad (z,1)))) := by
  rfl

private theorem name_of_sides {k t pad n : ℕ} (L : LeftSite k t pad ≃ Fin n) (R : RightSite k t pad ≃ Fin n)
    (e : WholeArc k t pad) (hl : siteLeft e.1 = true) (hr : siteLeft e.2 = false) :
    nameArc L R e = (L ⟨e.1,hl⟩, R ⟨e.2,hr⟩) := by
  simp [nameArc, relabel_left L R _ hl, relabel_right L R _ hr, value]

theorem name_pivot_arc {k t pad n : ℕ} (L : LeftSite k t pad ≃ Fin n) (R : RightSite k t pad ≃ Fin n)
    (i : Fin k) (g : Fin 3) (j : Fin (t+1)) (a b : Bool) :
    nameArc L R (pivotArc i g j a b) =
      (L (queryLeftOnSide k t pad ((i,g,j),finTwoEquiv.symm a)),
       R (queryRightOnSide k t pad ((i,g,j),finTwoEquiv.symm b))) := by
  rw [name_of_sides L R _ (pivot_left_side i g j a) (pivot_right_side i g j b)]
  cases a <;> cases b <;> rfl

theorem named_pivot_owns {k t pad d n : ℕ} {ιL ιR : Type} (size : t+1 = 128*d^4)
    (aL : ιL ↪ LeftSite k t pad) (aR : ιR ↪ RightSite k t pad) (bL : ιL ↪ Fin n) (bR : ιR ↪ Fin n)
    (u : Label aL bL × Label aR bR)
    (J : Finset (Fin k)) (piv : Fin k → Fin 3 → Fin (t+1)) (banks : Finset (Fin 3))
    (amount : Fin k → Fin 3 → Bit) (A : Finset (E n))
    (owned : ∀ i ∈ J, ∀ g ∈ banks,
      squareAt aL aR bL bR (bankQueryLeft size) (bankQueryRight size) (i,g,Fin.cast size (piv i g)) u ∈
        SpanningPathSquare.owned A) :
    (pivotRaw J piv banks amount).image (nameArc u.1.1 u.2.1) ⊆ A := by
  intro e he
  obtain ⟨z,hz,rfl⟩ := mem_image.mp he
  obtain ⟨i,hi,g,hg,a,rfl⟩ := (mem_pivotRaw _ _ _ _ _).mp hz
  have own := owned i hi g hg
  rw [bank_square_cast size aL aR bL bR u (i,g,piv i g), SpanningPathSquare.owned, mem_filter] at own
  obtain ⟨h00,h01,h10,h11⟩ := own.2
  let b := xor a (bit (amount i g))
  change nameArc u.1.1 u.2.1 (pivotArc i g (piv i g) a b) ∈ A
  rw [name_pivot_arc]
  have zero : finTwoEquiv.symm false = (0 : Fin 2) := by decide
  have one : finTwoEquiv.symm true = (1 : Fin 2) := by decide
  cases a <;> cases b <;> simp only [zero,one]
  · exact h00
  · exact h01
  · exact h10
  · exact h11

theorem named_partition {k t pad n : ℕ} (L : LeftSite k t pad ≃ Fin n) (R : RightSite k t pad ≃ Fin n)
    (J : Finset (Fin k)) (piv : Fin k → Fin 3 → Fin (t+1))
    (base w : Fin k → Word t) (banksA banksB : Finset (Fin 3))
    (cover : ∀ g, g ∈ banksA ∨ g ∈ banksB)
    (off : ∀ i g j, i ∉ J ∨ j ≠ piv i g → w i g j = base i g j) :
    namedEdges L R w = (fixedRaw J piv base).image (nameArc L R) ∪
      (pivotRaw J piv banksA (fun i g => w i g (piv i g))).image (nameArc L R) ∪
      (pivotRaw J piv banksB (fun i g => w i g (piv i g))).image (nameArc L R) := by
  rw [namedEdges, raw_partition J piv base w banksA banksB cover off, image_union, image_union]

private theorem nameArc_injOn_sides {k t pad n : ℕ} (L : LeftSite k t pad ≃ Fin n) (R : RightSite k t pad ≃ Fin n) :
    Set.InjOn (nameArc L R) {e | siteLeft e.1 = true ∧ siteLeft e.2 = false} := by
  intro e he f hf eq
  rw [name_of_sides L R e he.1 he.2, name_of_sides L R f hf.1 hf.2] at eq
  exact Prod.ext (congrArg Subtype.val (L.injective (congrArg Prod.fst eq)))
    (congrArg Subtype.val (R.injective (congrArg Prod.snd eq)))

theorem named_fixed_disjoint_pivot {k t pad n : ℕ} (L : LeftSite k t pad ≃ Fin n) (R : RightSite k t pad ≃ Fin n)
    (ht : 0 < t) (J : Finset (Fin k)) (piv : Fin k → Fin 3 → Fin (t+1))
    (base : Fin k → Word t) (banks : Finset (Fin 3)) (amount : Fin k → Fin 3 → Bit) :
    Disjoint ((fixedRaw J piv base).image (nameArc L R)) ((pivotRaw J piv banks amount).image (nameArc L R)) := by
  refine disjoint_left.mpr fun e he hp => ?_
  obtain ⟨r,hr,eq⟩ := mem_image.mp he
  obtain ⟨r',hr',eq'⟩ := mem_image.mp hp
  have fixed_sides : siteLeft r.1 = true ∧ siteLeft r.2 = false := by
    apply raw_sides base
    rw [raw_partition J piv base base univ ∅ (fun _ => Or.inl (mem_univ _)) (fun _ _ _ _ => rfl)]
    exact mem_union_left _ (mem_union_left _ hr)
  have pivot_sides : siteLeft r'.1 = true ∧ siteLeft r'.2 = false := by
    obtain ⟨i,_,g,_,a,rfl⟩ := (mem_pivotRaw _ _ _ _ _).mp hr'
    exact ⟨pivot_left_side _ _ _ _, pivot_right_side _ _ _ _⟩
  have eqRaw := nameArc_injOn_sides L R fixed_sides pivot_sides (eq.trans eq'.symm)
  exact (disjoint_left.mp (fixed_disjoint_pivot ht J piv base banks amount)) hr (eqRaw.symm ▸ hr')

end SpanningPathWhole

end

section

namespace SpanningPathSetup
open Finset SpanningPathWhole SpanningPathFrame SpanningPathBlock SpanningPathGadget SpanningPathSampling
open Classical

abbrev LabelPair (k t h : ℕ) {n : ℕ} (s l u r : Fin n) (hs : s ≠ l) (ht : u ≠ r) :=
  Label (firstPin k t h) (terminals s l hs) × Label (lastPin k t h) (terminals u r ht)

def owners {n : ℕ} (A B : Finset (E n)) (g : Fin 3) := if g=2 then B else A

variable {k t h d m : ℕ} {s l u r : Fin (2*m+1+1)} {hs : s ≠ l} {ht : u ≠ r}
variable (size : t+1 = 128*d^4) (A B : Finset (E (2*m+1+1)))

noncomputable def mask (v : LabelPair k t h s l u r hs ht) :=
  kept (firstPin k t h) (lastPin k t h) (terminals s l hs) (terminals u r ht)
    (bankQueryLeft size) (bankQueryRight size) (owners A B) v

private theorem existsPivot (v : LabelPair k t h s l u r hs ht) (i : Fin k) (hi : i ∈ mask size A B v)
    (g : Fin 3) : ∃ j : Fin (t+1),
      squareAt (firstPin k t h) (lastPin k t h) (terminals s l hs) (terminals u r ht)
        (bankQueryLeft size) (bankQueryRight size) (i,g,Fin.cast size j) v ∈ SpanningPathSquare.owned (owners A B g) := by
  obtain ⟨j,hj⟩ := (mem_kept _ _ _ _ _ _ _ v i).mp hi g
  exact ⟨Fin.cast size.symm j,by simpa only [ownedAt,Fin.cast_cast,Fin.cast_refl,id_eq] using hj⟩

noncomputable def pivot (v : LabelPair k t h s l u r hs ht) (i : Fin k) (g : Fin 3) : Fin (t+1) :=
  if hi : i ∈ mask size A B v then Classical.choose (existsPivot size A B v i hi g) else 0

theorem pivot_owned (v : LabelPair k t h s l u r hs ht) (i : Fin k) (hi : i ∈ mask size A B v)
    (g : Fin 3) :
      squareAt (firstPin k t h) (lastPin k t h) (terminals s l hs) (terminals u r ht)
        (bankQueryLeft size) (bankQueryRight size) (i,g,Fin.cast size (pivot size A B v i g)) v ∈
        SpanningPathSquare.owned (owners A B g) := by
  simp only [pivot,hi,dite_true]
  exact Classical.choose_spec (existsPivot size A B v i hi g)

theorem physical_sizes (hlen : Length k t (2*h+1) = 2*m+1) :
    Nat.card (LeftSite k t (2*h+1)) = 2*m+1+1 ∧ Nat.card (RightSite k t (2*h+1)) = 2*m+1+1 := by
  let x : Fin k → Bool := fun _ => false
  let w : Fin k → Word t := fun _ _ _ => 0
  have hp (i : Fin k) : phaseAt (w i) (t+1) = controls (x i) (x i) := by
    funext j
    simp [phaseAt,SpanningPathStretch.partialParity,w,bit,controls,x]
  exact site_sizes (shape hlen x x w) (shape_sides hlen x x w hp)

theorem label_inhabited (hlen : Length k t (2*h+1) = 2*m+1) :
    Nonempty (LabelPair k t h s l u r hs ht) := by
  classical
  obtain ⟨cL,cR⟩ := physical_sizes hlen
  have L := label_card (firstPin k t h) (terminals s l hs) (by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using cL)
  have R := label_card (lastPin k t h) (terminals u r ht) (by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using cR)
  have hl := Nat.card_pos_iff.mp (L.symm ▸ Nat.factorial_pos _)
  have hr := Nat.card_pos_iff.mp (R.symm ▸ Nat.factorial_pos _)
  exact ⟨(Classical.choice hl.1,Classical.choice hr.1)⟩

end SpanningPathSetup

end

section

namespace UniformMarginal

open Finset
open scoped Classical

noncomputable def count {X : Type*} [Fintype X] (p : X → Prop) : ℕ :=
  (univ.filter p).card

theorem count_eq_card_subtype {X : Type*} [Fintype X] (p : X → Prop) :
    count p = Nat.card {x : X // p x} := by
  classical
  rw [count, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem count_pi {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] (p : ∀ i, X i → Prop) :
    count (fun x : ∀ i, X i => ∀ i, p i (x i)) = ∏ i, count (p i) := by
  classical
  let e : {x : ∀ i, X i // ∀ i, p i (x i)} ≃ (∀ i, {x : X i // p i x}) :=
    { toFun := fun x i => ⟨x.val i, x.property i⟩
      invFun := fun x => ⟨fun i => (x i).val, fun i => (x i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [count_eq_card_subtype, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_pi]
  simp only [count_eq_card_subtype, Nat.card_eq_fintype_card]

private theorem count_sum {X : Type*} [Fintype X] (p : X → Prop) :
    count p = ∑ x, if p x then 1 else 0 := by
  unfold count
  exact (Finset.sum_boole p univ).symm

private theorem count_product {X Y : Type*} [Fintype X] [Fintype Y] (p : X → Y → Prop) :
    count (fun xy : X × Y => p xy.1 xy.2) = ∑ x, count (p x) := by
  classical
  simp only [count_sum, Fintype.sum_prod_type]

private theorem count_composition {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → Y) (p : Y → Prop) :
    count (fun x => p (f x)) = ∑ y ∈ (univ.filter p), count (fun x => f x = y) := by
  classical
  unfold count
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := univ.filter p)
    (fun _ hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)]
  apply sum_congr rfl
  intro y hy
  congr 1
  ext x
  have h := (mem_filter.mp hy).2
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨And.right, fun he => ⟨he ▸ h, he⟩⟩

theorem graph_marginal {L Seed Share Graph : Type*}
    [Fintype L] [Fintype Seed] [Fintype Share] [Fintype Graph]
    [Nonempty L] (chooseShare : L → Seed → Share) (shape : L → Share → Graph)
    (copies : ℕ)
    (share_fibers : ∀ l w, count (fun s => chooseShare l s = w) = copies)
    (label_fibers : ∀ w g, Fintype.card Graph * count (fun l => shape l w = g) = Fintype.card L)
    (g : Graph) :
    Fintype.card Graph * count (fun ls : L × Seed => shape ls.1 (chooseShare ls.1 ls.2) = g) =
      Fintype.card L * Fintype.card Seed := by
  classical
  have per_label (l : L) :
      count (fun s => shape l (chooseShare l s) = g) = count (fun w => shape l w = g) * copies := by
    rw [count_composition (chooseShare l) (fun w => shape l w = g)]
    simp_rw [share_fibers]
    simp [count]
  have seed_count : Fintype.card Seed = Fintype.card Share * copies := by
    let l : L := Classical.choice inferInstance
    have h := count_composition (chooseShare l) (fun _ => True)
    simp only [share_fibers] at h
    simpa [count] using h
  have swap :
      (∑ l, count (fun w => shape l w = g)) = ∑ w, count (fun l => shape l w = g) := by
    simp only [count_sum]
    exact Finset.sum_comm
  calc
    _ = Fintype.card Graph * ((∑ l, count (fun w => shape l w = g)) * copies) := by
      rw [count_product (fun l s => shape l (chooseShare l s) = g), Finset.sum_mul]
      simp_rw [per_label]
    _ = (∑ w : Share, Fintype.card Graph * count (fun l => shape l w = g)) * copies := by
      rw [swap, ← Finset.mul_sum, Nat.mul_assoc]
    _ = _ := by simp [label_fibers, seed_count, Nat.mul_comm, Nat.mul_left_comm]

theorem graph_marginal_equiv {L Seed Share Graph : Type*}
    [Fintype L] [Fintype Seed] [Fintype Share] [Fintype Graph]
    [Nonempty L] (chooseShare : L → Seed → Share) (shape : Share → L ≃ Graph)
    (copies : ℕ) (share_fibers : ∀ l w, count (fun s => chooseShare l s = w) = copies)
    (g : Graph) :
    Fintype.card Graph * count (fun ls : L × Seed => shape (chooseShare ls.1 ls.2) ls.1 = g) =
      Fintype.card L * Fintype.card Seed := by
  apply graph_marginal chooseShare (fun l w => shape w l) copies share_fibers
  intro w d
  have h (l : L) : shape w l = d ↔ l = (shape w).symm d := by
    constructor
    · intro eq
      simpa using congrArg (shape w).symm eq
    · rintro rfl
      exact (shape w).apply_symm_apply d
  have singleton : univ.filter (fun l => shape w l = d) = {(shape w).symm d} := by
    ext; simp [h]
  simpa [count, singleton] using (Fintype.card_congr (shape w)).symm

end UniformMarginal

end

section

namespace EffectiveShares

open SpanningPathShares UniformMarginal

abbrev Bits := Bit × Bit
abbrev RawBanks (n : ℕ) := Fin 3 → Fin n → Bit
abbrev LocalSeed (n : ℕ) := (Bits × Bits) × RawBanks n

abbrev State (n : ℕ) (ctrl : Bits → Fin 3 → Bit) :=
  Σ bits : Bits, (h : Fin 3) → { w : Fin n → Bit // (∑ j, w j) = ctrl bits h }

def select (active : Bool) : (Bits × Bits) ≃ (Bits × Bits) :=
  if active then Equiv.refl _ else Equiv.prodComm _ _

def choose {n : ℕ} (active : Bool) (pivot : Fin 3 → Fin n) (ctrl : Bits → Fin 3 → Bit)
    (s : LocalSeed n) : State n ctrl :=
  let bits := (select active s.1).1
  ⟨bits, fun h => ⟨force (pivot h) (ctrl bits h) (s.2 h), sum_force _ _ _⟩⟩

private theorem choose_eq_iff {n : ℕ} (active : Bool) (pivot : Fin 3 → Fin n)
    (ctrl : Bits → Fin 3 → Bit) (s : LocalSeed n) (w : State n ctrl) :
    choose active pivot ctrl s = w ↔
      (select active s.1).1 = w.1 ∧
        ∀ h, force (pivot h) (ctrl w.1 h) (s.2 h) = (w.2 h).val := by
  constructor
  · intro h
    subst w
    exact ⟨rfl, fun _ => rfl⟩
  · rintro ⟨hbits, hbanks⟩
    obtain ⟨bits, words⟩ := w
    dsimp only at hbits hbanks
    subst bits
    apply congrArg (Sigma.mk _)
    funext h
    exact Subtype.ext (hbanks h)

private def recover {n : ℕ} (active : Bool) (pivot : Fin 3 → Fin n)
    {ctrl : Bits → Fin 3 → Bit} (w : State n ctrl) (key : Bits × (Fin 3 → Bit)) :
    LocalSeed n :=
  ((select active).symm (w.1, key.1), fun h => Function.update (w.2 h).val (pivot h) (key.2 h))

private theorem choose_recover {n : ℕ} (active : Bool) (pivot : Fin 3 → Fin n)
    {ctrl : Bits → Fin 3 → Bit} (w : State n ctrl) (key : Bits × (Fin 3 → Bit)) :
    choose active pivot ctrl (recover active pivot w key) = w := by
  apply (choose_eq_iff _ _ _ _ _).mpr
  refine ⟨by simp [recover], fun h => ?_⟩
  apply (fiber_iff (pivot h) (ctrl w.1 h) (w.2 h).val _ (w.2 h).property).mpr
  intro j hj
  simp [recover, hj]

theorem local_fiber {n : ℕ} (active : Bool) (pivot : Fin 3 → Fin n)
    (ctrl : Bits → Fin 3 → Bit) (w : State n ctrl) :
    count (fun s => choose active pivot ctrl s = w) = 32 := by
  classical
  let e : {s // choose active pivot ctrl s = w} ≃ Bits × (Fin 3 → Bit) :=
    { toFun := fun s => ((select active s.val.1).2, fun h => s.val.2 h (pivot h))
      invFun := fun key => ⟨recover active pivot w key, choose_recover _ _ _ _⟩
      left_inv := fun s => by
        obtain ⟨bits, words⟩ := (choose_eq_iff _ _ _ _ _).mp s.property
        apply Subtype.ext
        apply Prod.ext
        · apply (select active).injective
          exact ((select active).apply_symm_apply _).trans (Prod.ext bits.symm rfl)
        · funext h j
          have off := (fiber_iff _ _ _ _ (w.2 h).property).mp (words h)
          by_cases hj : j = pivot h
          · simp [recover, hj]
          · simpa [recover, hj] using (off j hj).symm
      right_inv := fun key => by
        apply Prod.ext
        · simp [recover]
        · funext h
          simp [recover] }
  rw [count_eq_card_subtype, Nat.card_congr e, Nat.card_eq_fintype_card]
  norm_num [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]

theorem full_fiber {k n : ℕ} (active : Fin k → Bool) (pivot : Fin k → Fin 3 → Fin n)
    (ctrl : Bits → Fin 3 → Bit) (w : Fin k → State n ctrl) :
    count (fun s : Fin k → LocalSeed n => (fun i => choose (active i) (pivot i) ctrl (s i)) = w) =
      32 ^ k := by
  have predicate :
      (fun s : Fin k → LocalSeed n => (fun i => choose (active i) (pivot i) ctrl (s i)) = w) =
      (fun s => ∀ i, choose (active i) (pivot i) ctrl (s i) = w i) := by
    funext s
    exact propext ⟨fun h i => congrFun h i, funext⟩
  calc
    _ = ∏ i : Fin k, count (fun s => choose (active i) (pivot i) ctrl s = w i) :=
      (congrArg count predicate).trans
        (count_pi (X := fun _ : Fin k => LocalSeed n)
          (fun i s => choose (active i) (pivot i) ctrl s = w i))
    _ = _ := by simp_rw [local_fiber]; simp

def mask {k : ℕ} : Finset (Fin k) ≃ (Fin k → Bit) where
  toFun w i := if i ∈ w then 1 else 0
  invFun f := Finset.univ.filter fun i => f i = 1
  left_inv w := by
    ext i
    by_cases h : i ∈ w <;> simp [h]
  right_inv f := by
    funext i
    have h : f i = 0 ∨ f i = 1 := by
      generalize f i = z
      fin_cases z
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases h with h | h <;> simp [h]

abbrev Hidden (L : Type*) (k n : ℕ) := L × (Fin k → Bits × RawBanks n)

def shuffle (L : Type*) (k n : ℕ) :
    Hidden L k n × (Finset (Fin k) × Finset (Fin k)) ≃
      L × (Fin k → LocalSeed n) where
  toFun p := (p.1.1, fun i => (((mask p.2.1 i, mask p.2.2 i), (p.1.2 i).1), (p.1.2 i).2))
  invFun p :=
    ((p.1, fun i => ((p.2 i).1.2, (p.2 i).2)),
      (mask.symm (fun i => (p.2 i).1.1.1), mask.symm (fun i => (p.2 i).1.1.2)))
  left_inv p := by
    rcases p with ⟨⟨l, state⟩, x, y⟩
    apply Prod.ext
    · rfl
    · exact Prod.ext (mask.symm_apply_apply x) (mask.symm_apply_apply y)
  right_inv p := by
    apply Prod.ext
    · rfl
    · funext i
      refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) rfl) rfl
      · exact congrFun (mask.apply_symm_apply (fun j => (p.2 j).1.1.1)) i
      · exact congrFun (mask.apply_symm_apply (fun j => (p.2 j).1.1.2)) i

end EffectiveShares

end

section

namespace SpanningPathSetup
open Finset SpanningPathFrame SpanningPathShares SpanningPathBlock SpanningPathGadget SpanningPathWhole
open Classical
open EffectiveShares (Bits RawBanks LocalSeed State Hidden)

def ctrl (b : Bits) (g : Fin 3) : Bit := if g=2 then b.2 else 1-b.1

theorem ctrl_correct : ∀ (b : Bits), (fun g => bit (ctrl b g)) = controls (!bit b.1) (bit b.2) := by
  decide

abbrev Full (k t : ℕ) := Fin k → State (t+1) ctrl
def xs {k t : ℕ} (f : Full k t) (i : Fin k) := !bit (f i).1.1
def ys {k t : ℕ} (f : Full k t) (i : Fin k) := bit (f i).1.2
def words {k t : ℕ} (f : Full k t) (i : Fin k) : Word t := fun g => ((f i).2 g).1

theorem total_ctrl {k t : ℕ} (f : Full k t) (i : Fin k) :
    phaseAt (words f i) (t+1) = controls (xs f i) (ys f i) := by
  funext g
  change bit (SpanningPathStretch.partialParity ((f i).2 g).1 (t+1)) = _
  rw [SpanningPathStretch.prefix_all,((f i).2 g).2]
  exact congrFun (ctrl_correct (f i).1) g

abbrev Box (k t h : ℕ) {n : ℕ} (s l u r : Fin n) (hs : s ≠ l) (ht : u ≠ r) :=
  Hidden (RawLabels k t h s l u r hs ht) k (t+1)

variable {k t h d m : ℕ} {s l u r : Fin (2*m+1+1)} {hs : s ≠ l} {ht : u ≠ r}
variable (size : t+1=128*d^4) (A B : Finset (E (2*m+1+1)))

noncomputable def effective (a : RawLabels k t h s l u r hs ht) (z : Fin k → LocalSeed (t+1)) : Full k t :=
  fun i => EffectiveShares.choose (decide (i ∈ mask size A B a.2)) (pivot size A B a.2 i) ctrl (z i)

noncomputable def combo (a : Box k t h s l u r hs ht) (X Y : Finset (Fin k)) : Full k t :=
  effective size A B a.1 ((EffectiveShares.shuffle _ k (t+1) (a,X,Y)).2)

noncomputable def pickedBits (a : Box k t h s l u r hs ht) (X Y : Finset (Fin k)) (i : Fin k) : Bits :=
  if i ∈ mask size A B a.1.2 then (EffectiveShares.mask X i,EffectiveShares.mask Y i) else (a.2 i).1

theorem combo_bits (a : Box k t h s l u r hs ht) (X Y : Finset (Fin k)) (i : Fin k) :
    (combo size A B a X Y i).1 = pickedBits size A B a X Y i := by
  by_cases hi : i ∈ mask size A B a.1.2
  all_goals simp [combo,effective,pickedBits,EffectiveShares.choose,EffectiveShares.select,hi,EffectiveShares.shuffle]

theorem combo_word (a : Box k t h s l u r hs ht) (X Y : Finset (Fin k)) (i : Fin k) (g : Fin 3) :
    words (combo size A B a X Y) i g = force (pivot size A B a.1.2 i g)
      (ctrl (pickedBits size A B a X Y i) g) ((a.2 i).2 g) := by
  rw [← combo_bits]
  rfl

theorem off_pivots (a : Box k t h s l u r hs ht) (X Y : Finset (Fin k))
    (i g j) (off : i ∉ mask size A B a.1.2 ∨ j ≠ pivot size A B a.1.2 i g) :
    words (combo size A B a X Y) i g j = words (combo size A B a ∅ ∅) i g j := by
  rw [combo_word,combo_word]
  rcases off with hi | hj
  · simp [pickedBits,hi]
  · rw [off_pivot hj,off_pivot hj]

def banksA : Finset (Fin 3) := {0,1}
def banksB : Finset (Fin 3) := {2}
theorem bank_cover : ∀ g, g ∈ banksA ∨ g ∈ banksB := by decide

noncomputable def leftPivots (a : Box k t h s l u r hs ht) (X : Finset (Fin k)) :=
  pivotRaw (pad := 2*h+1) (mask size A B a.1.2) (pivot size A B a.1.2) banksA
    (fun i g => words (combo size A B a X ∅) i g (pivot size A B a.1.2 i g))
noncomputable def rightPivots (a : Box k t h s l u r hs ht) (Y : Finset (Fin k)) :=
  pivotRaw (pad := 2*h+1) (mask size A B a.1.2) (pivot size A B a.1.2) banksB
    (fun i g => words (combo size A B a ∅ Y) i g (pivot size A B a.1.2 i g))

noncomputable def staticEdges (a : Box k t h s l u r hs ht) :=
  fixedRaw (pad := 2*h+1) (mask size A B a.1.2) (pivot size A B a.1.2) (words (combo size A B a ∅ ∅))

noncomputable def name (a : Box k t h s l u r hs ht) :=
  nameArc a.1.2.1.1 ((endSwap k t h a.1.1).trans a.1.2.2.1)

theorem box_graph (a : Box k t h s l u r hs ht) (X Y : Finset (Fin k)) :
    realized hs ht (words (combo size A B a X Y)) a.1 =
      (staticEdges size A B a).image (name a) ∪ (leftPivots size A B a X).image (name a) ∪
      (rightPivots size A B a Y).image (name a) := by
  let J := mask size A B a.1.2
  let p := pivot size A B a.1.2
  let v := words (combo size A B a X Y)
  let base := words (combo size A B a ∅ ∅)
  have part := named_partition a.1.2.1.1 ((endSwap k t h a.1.1).trans a.1.2.2.1)
    J p base v banksA banksB bank_cover (off_pivots size A B a X Y)
  have leq : pivotRaw (pad := 2*h+1) J p banksA (fun i g => v i g (p i g)) = leftPivots size A B a X := by
    apply pivot_raw_congr
    intro i hi g hg
    have h2 : g ≠ 2 := (by decide : ∀ g ∈ banksA, g ≠ 2) g hg
    change i ∈ mask size A B a.1.2 at hi
    simp only [p,v,combo_word,pickedBits,hi,ite_true,ctrl,h2,ite_false]
  have req : pivotRaw (pad := 2*h+1) J p banksB (fun i g => v i g (p i g)) = rightPivots size A B a Y := by
    apply pivot_raw_congr
    intro i hi g hg
    have h2 : g = 2 := (by decide : ∀ g ∈ banksB, g = 2) g hg
    change i ∈ mask size A B a.1.2 at hi
    simp only [p,v,combo_word,pickedBits,hi,ite_true,ctrl,h2]
  rw [leq,req] at part
  exact part

def frozen (a : Box k t h s l u r hs ht) (i : Fin k) := bit (a.2 i).1.1 && bit (a.2 i).1.2

theorem test_correct (hlen : Length k t (2*h+1) = 2*m+1) (a : Box k t h s l u r hs ht)
    (X Y : Finset (Fin k)) :
    Good s u (realized hs ht (words (combo size A B a X Y)) a.1) ↔
      ((X ∩ Y ∩ mask size A B a.1.2).card + (testFlip a.1.1 (mask size A B a.1.2) (frozen a)).toNat) % 2 = 0 := by
  let f := combo size A B a X Y
  rw [fixed_good hs ht hlen (xs f) (ys f) (words f) (total_ctrl f)]
  apply masked_criterion
  intro i
  simp only [f,xs,ys,combo_bits,Bool.not_not]
  by_cases hi : i ∈ mask size A B a.1.2
  · by_cases hx : i ∈ X <;> by_cases hy : i ∈ Y <;>
      simp [pickedBits,hi,hx,hy,EffectiveShares.mask,bit]
  · simp [pickedBits,hi,frozen]

end SpanningPathSetup

end

section

namespace SpanningPathSetup
open Finset SpanningPathWhole SpanningPathFrame EffectiveShares
open Classical

variable {k t h d m : ℕ} {s l u r : Fin (2*m+1+1)} {hs : s ≠ l} {ht : u ≠ r}
variable (size : t+1=128*d^4) (A B : Finset (E (2*m+1+1))) (hlen : Length k t (2*h+1) = 2*m+1)

include hlen in
theorem uniform_boxes (D : Finset (E (2*m+1+1))) (hD : PairPaths s l u r D) :
    Nat.card {D // PairPaths s l u r D} *
      Nat.card {z : Box k t h s l u r hs ht × (Finset (Fin k) × Finset (Fin k)) //
        realized hs ht (words (combo size A B z.1 z.2.1 z.2.2)) z.1.1 = D} =
      Fintype.card (Box k t h s l u r hs ht)*(2^k)^2 := by
  classical
  let U := RawLabels k t h s l u r hs ht
  let Source := Fin k → LocalSeed (t+1)
  let G := {D // PairPaths s l u r D}
  let _ : Nonempty U := ⟨false,Classical.choice (label_inhabited hlen)⟩
  let pick : U → Source → Full k t := effective size A B
  let shapeF (v : Full k t) : U ≃ G := fixedEquiv hs ht hlen (xs v) (ys v) (words v) (total_ctrl v)
  let dst : G := ⟨D,hD⟩
  have copies (a : U) (v : Full k t) : UniformMarginal.count (fun src => pick a src = v) = 32^k :=
    full_fiber (fun i => decide (i ∈ SpanningPathSetup.mask size A B a.2)) (pivot size A B a.2) ctrl v
  have hu := UniformMarginal.graph_marginal_equiv pick shapeF (32^k) copies dst
  rw [UniformMarginal.count_eq_card_subtype] at hu
  let e := shuffle U k (t+1)
  have he : Nat.card {z : Box k t h s l u r hs ht × (Finset (Fin k) × Finset (Fin k)) //
        realized hs ht (words (combo size A B z.1 z.2.1 z.2.2)) z.1.1 = D} =
      Nat.card {ls : U × Source // shapeF (pick ls.1 ls.2) ls.1 = dst} := by
    apply Nat.card_congr
    exact e.subtypeEquiv fun z => by
      change _ ↔ fixedEquiv hs ht hlen (xs (pick (e z).1 (e z).2)) (ys (pick (e z).1 (e z).2))
        (words (pick (e z).1 (e z).2)) (total_ctrl _) (e z).1 = dst
      rw [Subtype.ext_iff,fixed_graph]
      rfl
  have cs : Fintype.card U * Fintype.card Source = Fintype.card (Box k t h s l u r hs ht)*(2^k)^2 := by
    calc
      _ = Fintype.card (U × Source) := (Fintype.card_prod _ _).symm
      _ = Fintype.card (Box k t h s l u r hs ht × (Finset (Fin k) × Finset (Fin k))) :=
        (Fintype.card_congr e).symm
      _ = _ := by simp only [Fintype.card_prod,Fintype.card_finset,Fintype.card_fin,pow_two]
  rw [he,Nat.card_eq_fintype_card (α := G)]
  exact hu.trans cs

end SpanningPathSetup

end

section

namespace SpanningPathWhole

open Finset SpanningPathBlock SpanningPathShares
open Classical

theorem name_pivot_endSwap {k t h n : ℕ}
    (L : LeftSite k t (2*h+1) ≃ Fin n) (R : RightSite k t (2*h+1) ≃ Fin n)
    (flag : Bool) (i : Fin k) (g : Fin 3) (j : Fin (t+1)) (a b : Bool) :
    nameArc L ((endSwap k t h flag).trans R) (pivotArc i g j a b) =
      nameArc L R (pivotArc i g j a b) := by
  rw [name_pivot_arc, name_pivot_arc]
  let q := queryRightOnSide k t (2*h+1) ((i,g,j),finTwoEquiv.symm b)
  have fresh (p : Fin 2) : q ≠ lastPin k t h p := by
    intro eq
    have hv := congrArg Subtype.val eq
    exact right_ne_padding i g j (queryBit (finTwoEquiv.symm b))
      (finTwoEquiv p) (Fin.last (2*h)) hv
  have fixed : endSwap k t h flag q = q :=
    LabelTransport.terminalSwap_other (lastPin k t h 0) (lastPin k t h 1) q (fresh 0) (fresh 1) flag
  change (_, R (endSwap k t h flag q)) = (_, R q)
  rw [fixed]

theorem pivot_image_endSwap {k t h n : ℕ}
    (L : LeftSite k t (2*h+1) ≃ Fin n) (R : RightSite k t (2*h+1) ≃ Fin n) (flag : Bool)
    (J : Finset (Fin k)) (piv : Fin k → Fin 3 → Fin (t+1)) (banks : Finset (Fin 3))
    (amount : Fin k → Fin 3 → Bit) :
    (pivotRaw J piv banks amount).image (nameArc L ((endSwap k t h flag).trans R)) =
      (pivotRaw J piv banks amount).image (nameArc L R) := by
  apply image_congr
  intro e he
  obtain ⟨i,_,g,_,a,rfl⟩ := (mem_pivotRaw _ _ _ _ _).mp he
  exact name_pivot_endSwap L R flag i g (piv i g) a _

end SpanningPathWhole

end

section

namespace SpanningPathSetup

open Finset SpanningPathFrame SpanningPathWhole

theorem box_ownership {k t h d m : ℕ} {s l u r : Fin (2*m+1+1)} {hs : s ≠ l} {ht : u ≠ r}
    (size : t+1 = 128*d^4) (A B : Finset (E (2*m+1+1))) (positive_t : 0 < t)
    (a : Box k t h s l u r hs ht) (X : Finset (Fin k)) :
    (leftPivots size A B a X).image (name a) ⊆ A ∧
    (rightPivots size A B a X).image (name a) ⊆ B ∧
    Disjoint ((staticEdges size A B a).image (name a))
      ((leftPivots size A B a X).image (name a) ∪ (rightPivots size A B a X).image (name a)) := by
  let L := a.1.2.1.1
  let R := a.1.2.2.1
  let R' := (endSwap k t h a.1.1).trans R
  let J := mask size A B a.1.2
  let p := pivot size A B a.1.2
  let vA := fun i g => words (combo size A B a X ∅) i g (p i g)
  let vB := fun i g => words (combo size A B a ∅ X) i g (p i g)
  let base := words (combo size A B a ∅ ∅)
  refine ⟨?_, ?_, ?_⟩
  · change (pivotRaw J p banksA vA).image (nameArc L R') ⊆ A
    rw [pivot_image_endSwap L R a.1.1 J p banksA vA]
    apply named_pivot_owns size (firstPin k t h) (lastPin k t h)
      (terminals s l hs) (terminals u r ht) a.1.2 J p banksA vA A
    intro i hi g hg
    have not_b := (by decide : ∀ g ∈ banksA, g ≠ 2) g hg
    simpa only [owners, not_b, ite_false] using pivot_owned size A B a.1.2 i hi g
  · change (pivotRaw J p banksB vB).image (nameArc L R') ⊆ B
    rw [pivot_image_endSwap L R a.1.1 J p banksB vB]
    apply named_pivot_owns size (firstPin k t h) (lastPin k t h)
      (terminals s l hs) (terminals u r ht) a.1.2 J p banksB vB B
    intro i hi g hg
    have is_b := (by decide : ∀ g ∈ banksB, g = 2) g hg
    simpa only [owners, is_b, ite_true] using pivot_owned size A B a.1.2 i hi g
  · change Disjoint ((fixedRaw J p base).image (nameArc L R'))
      ((pivotRaw J p banksA vA).image (nameArc L R') ∪ (pivotRaw J p banksB vB).image (nameArc L R'))
    exact disjoint_union_right.mpr ⟨named_fixed_disjoint_pivot L R' positive_t J p base banksA vA,
      named_fixed_disjoint_pivot L R' positive_t J p base banksB vB⟩

end SpanningPathSetup

end

section

namespace SpanningPathWhole

open Finset

theorem moment_prod_left {k : ℕ} {U Seed : Type*} [Fintype U] [Fintype Seed]
    (J : U → Finset (Fin k))
    (moment : 16^k * (∑ u : U, 2^(k-(J u).card)) ≤ 11^k * Fintype.card U * 2^k) :
    16^k * (∑ z : Seed × U, 2^(k-(J z.2).card)) ≤ 11^k * Fintype.card (Seed × U) * 2^k := by
  rw [Fintype.sum_prod_type]
  change 16^k * (∑ _ : Seed, ∑ u : U, 2^(k-(J u).card)) ≤ _
  rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod]
  calc
    _ = Fintype.card Seed * (16^k * (∑ u : U, 2^(k-(J u).card))) := by
      simp [Nat.mul_left_comm]
    _ ≤ Fintype.card Seed * (11^k * Fintype.card U * 2^k) := Nat.mul_le_mul_left _ moment
    _ = _ := by ring

theorem moment_prod_right {k : ℕ} {U Seed : Type*} [Fintype U] [Fintype Seed]
    (J : U → Finset (Fin k))
    (moment : 16^k * (∑ u : U, 2^(k-(J u).card)) ≤ 11^k * Fintype.card U * 2^k) :
    16^k * (∑ z : U × Seed, 2^(k-(J z.1).card)) ≤ 11^k * Fintype.card (U × Seed) * 2^k := by
  have h := moment_prod_left (Seed := Seed) J moment
  rw [Fintype.card_congr (Equiv.prodComm Seed U)] at h
  have hs : (∑ z : Seed × U, 2^(k-(J z.2).card)) = (∑ z : U × Seed, 2^(k-(J z.1).card)) :=
    (Equiv.prodComm Seed U).sum_comp (fun z => 2^(k-(J z.1).card))
  rwa [hs] at h

private theorem filter_card {X : Type*} [Fintype X] (p : X → Prop) [DecidablePred p] :
    (univ.filter p).card = Nat.card {x : X // p x} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem reindex_blocks {k : ℕ} {E : Type*} [DecidableEq E] {Block : Type*} [Fintype Block] [Nonempty Block]
    (A B : Finset E) (F : Finset (Finset E)) (good : Finset E → Prop)
    (J : Block → Finset (Fin k)) (flip : Block → Bool) (H : Block → Finset E)
    (P Q : Block → Finset (Fin k) → Finset E)
    (ownership : ∀ u x, P u x ⊆ A ∧ Q u x ⊆ B ∧ Disjoint (H u) (P u x ∪ Q u x))
    (state : ∀ u x y, (H u ∪ P u x ∪ Q u y) ∈ F ∧
      (good (H u ∪ P u x ∪ Q u y) ↔ ((x ∩ y ∩ J u).card + (flip u).toNat) % 2 = 0))
    (fiber : ∀ D ∈ F, F.card * Nat.card {z : Block × (Finset (Fin k) × Finset (Fin k)) //
      H z.1 ∪ P z.1 z.2.1 ∪ Q z.1 z.2.2 = D} = Fintype.card Block * (2^k)^2)
    (moment : 16^k * (∑ u : Block, 2^(k-(J u).card)) ≤ 11^k * Fintype.card Block * 2^k) :
    letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
    ∃ R : ℕ, 0 < R ∧ ∃ (J : Fin R → Finset (Fin k)) (flip : Fin R → Bool)
      (H : Fin R → Finset E) (P Q : Fin R → Finset (Fin k) → Finset E),
      let graph := fun u x y => H u ∪ P u x ∪ Q u y
      (∀ u x, P u x ⊆ A ∧ Q u x ⊆ B ∧ Disjoint (H u) (P u x ∪ Q u x)) ∧
      (∀ u x y, graph u x y ∈ F ∧
        (good (graph u x y) ↔ ((x ∩ y ∩ J u).card + (flip u).toNat) % 2 = 0)) ∧
      (∀ D ∈ F, F.card * (univ.filter (fun z : Fin R × (Finset (Fin k) × Finset (Fin k)) =>
        graph z.1 z.2.1 z.2.2 = D)).card = R * (2^k)^2) ∧
      16^k * (∑ u : Fin R, 2^(k-(J u).card)) ≤ 11^k * R * 2^k := by
  classical
  let e : Fin (Fintype.card Block) ≃ Block := (Fintype.equivFin Block).symm
  have edge_dec : (fun x y : E => Classical.propDecidable (x = y)) =
      (inferInstance : DecidableEq E) := Subsingleton.elim _ _
  have index_dec : (fun x y : Fin k => Classical.propDecidable (x = y)) =
      (inferInstance : DecidableEq (Fin k)) := Subsingleton.elim _ _
  dsimp only
  rw [edge_dec, index_dec]
  refine ⟨Fintype.card Block, Fintype.card_pos, J ∘ e, flip ∘ e, H ∘ e, P ∘ e, Q ∘ e,
    fun u x => ownership (e u) x, fun u x y => state (e u) x y, ?_, ?_⟩
  · intro D hD
    rw [filter_card]
    change F.card * Nat.card {z : Fin (Fintype.card Block) × (Finset (Fin k) × Finset (Fin k)) //
      H (e z.1) ∪ P (e z.1) z.2.1 ∪ Q (e z.1) z.2.2 = D} = _
    have eq : Nat.card {z : Fin (Fintype.card Block) × (Finset (Fin k) × Finset (Fin k)) //
        H (e z.1) ∪ P (e z.1) z.2.1 ∪ Q (e z.1) z.2.2 = D} =
      Nat.card {z : Block × (Finset (Fin k) × Finset (Fin k)) // H z.1 ∪ P z.1 z.2.1 ∪ Q z.1 z.2.2 = D} :=
      Nat.card_congr ((e.prodCongr (Equiv.refl _)).subtypeEquiv (fun _ => Iff.rfl))
    rw [eq]
    exact fiber D hD
  · have hs : (∑ u : Fin (Fintype.card Block), 2^(k-(J (e u)).card)) =
        ∑ u : Block, 2^(k-(J u).card) := e.sum_comp (fun u : Block => (2 : ℕ)^(k-(J u).card))
    change 16^k * (∑ u : Fin (Fintype.card Block), 2^(k-(J (e u)).card)) ≤ _
    rwa [hs]

end SpanningPathWhole

end

section

namespace SpanningPathSetup
open Finset SpanningPathFrame SpanningPathWhole
open Classical

theorem box_decomposition {k t h d m : ℕ} {s l u r : Fin (2*m+1+1)} {hs : s ≠ l} {ht : u ≠ r}
    (size : t+1=128*d^4) (A B : Finset (E (2*m+1+1))) (hlen : Length k t (2*h+1)=2*m+1)
    (pos : 0<t)
    (moment : 16^k*(∑ v : LabelPair k t h s l u r hs ht, 2^(k-(mask size A B v).card)) ≤
      11^k * Fintype.card (LabelPair k t h s l u r hs ht) * 2^k) :
    letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
    let F := univ.filter (PairPaths s l u r)
    ∃ R : ℕ, 0 < R ∧ ∃ (J : Fin R → Finset (Fin k)) (flip : Fin R → Bool)
      (H : Fin R → Finset (E (2*m+1+1))) (P Q : Fin R → Finset (Fin k) → Finset (E (2*m+1+1))),
      let graph := fun u x y => H u ∪ P u x ∪ Q u y
      (∀ u x, P u x ⊆ A ∧ Q u x ⊆ B ∧ Disjoint (H u) (P u x ∪ Q u x)) ∧
      (∀ a x y, graph a x y ∈ F ∧
        (Good s u (graph a x y) ↔ ((x ∩ y ∩ J a).card + (flip a).toNat) % 2 = 0)) ∧
      (∀ D ∈ F, F.card*(univ.filter (fun z : Fin R × (Finset (Fin k) × Finset (Fin k)) =>
        graph z.1 z.2.1 z.2.2 = D)).card = R*(2^k)^2) ∧
      16^k*(∑ v : Fin R, 2^(k-(J v).card)) ≤ 11^k*R*2^k := by
  intro F
  let _ : Nonempty (LabelPair k t h s l u r hs ht) := label_inhabited hlen
  let U := Box k t h s l u r hs ht
  let J (a : U) := mask size A B a.1.2
  let flip (a : U) := testFlip a.1.1 (J a) (frozen a)
  let H (a : U) := (staticEdges size A B a).image (name a)
  let P (a : U) X := (leftPivots size A B a X).image (name a)
  let Q (a : U) Y := (rightPivots size A B a Y).image (name a)
  have defg (a : U) X Y : H a ∪ P a X ∪ Q a Y = realized hs ht (words (combo size A B a X Y)) a.1 :=
    (box_graph size A B a X Y).symm
  apply reindex_blocks A B F (Good s u) J flip H P Q (box_ownership size A B pos)
  · intro a X Y
    rw [defg]
    refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,test_correct size A B hlen a X Y⟩
    let v := combo size A B a X Y
    rw [← fixed_graph hs ht hlen (xs v) (ys v) (words v) (total_ctrl v)]
    exact Subtype.property _
  · intro D hD
    have hd := (mem_filter.mp hD).2
    have cards : F.card = Nat.card {D // PairPaths s l u r D} := by
      change (univ.filter (PairPaths s l u r)).card = _
      rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    rw [cards]
    simp only [defg]
    exact uniform_boxes size A B hlen D hd
  · exact moment_prod_right (fun a : RawLabels k t h s l u r hs ht => mask size A B a.2)
      (moment_prod_left (Seed := Bool) (mask size A B) moment)

end SpanningPathSetup

end

section

namespace SpanningPathSetup
open Finset SpanningPathWhole SpanningPathFrame SpanningPathBlock SpanningPathGadget SpanningPathSampling
open Classical

private def momentWith {k : ℕ} {U : Type} (I : Fintype U) (J : U → Finset (Fin k)) : Prop :=
  letI := I
  16^k*(∑ v : U, 2^(k-(J v).card)) ≤ 11^k * Fintype.card U * 2^k

private theorem moment_change {k : ℕ} {U : Type} {I I' : Fintype U} (J : U → Finset (Fin k))
    (q : momentWith I J) : momentWith I' J := by
  rwa [Subsingleton.elim I' I]

variable {k t h d m : ℕ} {s l u r : Fin (2*m+1+1)} {hs : s ≠ l} {ht : u ≠ r}
variable (size : t+1 = 128*d^4) (A B : Finset (E (2*m+1+1)))

theorem mask_bound (hlen : Length k t (2*h+1) = 2*m+1) (hd : 0<d)
    (hA : (2*m+1+1)*(2*m+1+1) ≤ d*A.card) (hB : (2*m+1+1)*(2*m+1+1) ≤ d*B.card)
    (hn : 64*d^4 ≤ 2*m+1+1) (budget : 2*d*(4+4*(k*3*(128*d^4))) ≤ 2*m+1+1) :
    16^k*(∑ v : LabelPair k t h s l u r hs ht, 2^(k-(mask size A B v).card)) ≤
      11^k * Fintype.card (LabelPair k t h s l u r hs ht) * 2^k := by
  obtain ⟨cL,cR⟩ := physical_sizes hlen
  have lSize : Fintype.card (LeftSite k t (2*h+1)) = Fintype.card (Fin (2*m+1+1)) := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using cL
  have rSize : Fintype.card (RightSite k t (2*h+1)) = Fintype.card (Fin (2*m+1+1)) := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using cR
  have density (g : Fin 3) : (2*m+1+1)*(2*m+1+1) ≤ d*(owners A B g).card := by
    by_cases hg : g=2 <;> simp [owners,hg,hA,hB]
  have room : 2*d*(Fintype.card (Fin 2)+Fintype.card (Fin 2)+4*Fintype.card (BankSite k d)) ≤ 2*m+1+1 := by
    simpa only [BankSite,Fintype.card_fin,Fintype.card_prod,Nat.mul_assoc] using budget
  have bound := bank_moment (firstPin k t h) (lastPin k t h) (terminals s l hs) (terminals u r ht)
    (bankQueryLeft size) (bankQueryRight size) (bank_query_left_fresh size) (bank_query_right_fresh size)
    lSize rSize (owners A B) density hn (by omega) hd room
  exact moment_change (mask size A B) bound

end SpanningPathSetup

end

end PEqualNP.Outside.L_lib_2956_aux.DecompImpl

namespace PEqualNP.Outside.L_lib_2956_aux

open PEqualNP.Outside.L_lib_2956_aux.DecompImpl.SpanningPathSetup PEqualNP.Outside.L_lib_2956_aux.DecompImpl.SpanningPathFrame PEqualNP.Outside.L_lib_2956_aux.DecompImpl.SpanningPathWhole in
theorem decomposition : (letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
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
  ∀ k d : ℕ, 0 < k → 2 ≤ d → 16384*d^5*k ≤ n →
  ∀ A B : Finset E, Disjoint A B → n*n ≤ d*A.card → n*n ≤ d*B.card →
    let W := Finset (Fin k)
    F.card = 2*((n-2).factorial)^2 ∧ 2*(F.filter good).card = F.card ∧
    ∃ R : ℕ, 0 < R ∧ ∃ (J : Fin R → W) (flip : Fin R → Bool)
      (H : Fin R → Finset E) (P Q : Fin R → W → Finset E),
      let graph := fun u x y => H u ∪ P u x ∪ Q u y
      (∀ u x, P u x ⊆ A ∧ Q u x ⊆ B ∧ Disjoint (H u) (P u x ∪ Q u x)) ∧
      (∀ u x y, graph u x y ∈ F ∧
        (good (graph u x y) ↔ ((x ∩ y ∩ J u).card + (flip u).toNat) % 2 = 0)) ∧
      (∀ D ∈ F, F.card*(Finset.univ.filter (fun z : Fin R × (W × W) =>
        graph z.1 z.2.1 z.2.2 = D)).card = R*(2^k)^2) ∧
      16^k*(∑ u : Fin R, 2^(k-(J u).card)) ≤ 11^k*R*2^k) := by
  intro m len n V E s l u r hs ht F good k d hk hd hn A B _ hA hB W
  have counts := posted_counts m s l u r hs ht
  refine ⟨counts.1,counts.2,?_⟩
  classical
  obtain ⟨t,h,pos,size,hlen,small,room⟩ := dimensions hk hd hn
  let family := Finset.univ.filter (PairPaths s l u r)
  have eq : F = family := by
    ext D
    simp only [F,family,Finset.mem_filter,Finset.mem_univ,true_and, PairPaths,Traverses,
      Prod.forall, Joins, before, after,len]
    rfl
  rw [eq]
  exact box_decomposition size A B hlen pos (mask_bound (hs := hs) (ht := ht) size A B hlen
    (by omega) hA hB small room)

end PEqualNP.Outside.L_lib_2956_aux

namespace PEqualNP.Outside.L_lib_2956_aux
open Finset
abbrev Wd (k : ℕ) := Fin k → Bool
def e (b : Bool) : ℤ := if b then -1 else 1
theorem e_pm (b : Bool) : e b=1 ∨ e b= -1 := by cases b <;> simp [e]
def core {k : ℕ} (x y : Wd k) := ∏ i,e (x i && y i)
lemma core_symm {k} (x y : Wd k) : core x y=core y x := by simp only [core,Bool.and_comm]
lemma coreGram {k} (y z : Wd k) : ∑ x : Wd k,core x y*core x z=if y=z then 2^k else 0 := by
  classical
  have h := (prod_univ_sum (fun _ : Fin k => (univ : Finset Bool)) (fun i b => e (b && y i)*e (b && z i))).symm
  rw [Fintype.piFinset_univ] at h
  simp only [core,←prod_mul_distrib]
  rw [h]
  have bit (i : Fin k) : (∑ b : Bool,e (b && y i)*e (b && z i))=if y i=z i then 2 else 0 := by
    cases hy : y i <;> cases hz : z i <;> simp [e]
  simp only [bit]
  by_cases hit : y=z
  · subst z;simp
  · rw [if_neg hit]
    obtain ⟨i,ne⟩ := Function.ne_iff.mp hit
    exact prod_eq_zero (mem_univ i) (if_neg ne)
def SG {k : ℕ} (a b : Wd k → Bool) (x y : Wd k) := e (a x)*e (b y)*core x y
lemma gramCol {k} (a b : Wd k → Bool) (y z : Wd k) :
    ∑ x : Wd k,SG a b x y*SG a b x z=if y=z then 2^k else 0 := by
  have hh x : SG a b x y*SG a b x z=(e (b y)*e (b z))*(core x y*core x z) := by
    rcases e_pm (a x) with p|p <;> simp only [SG,p] <;> ring
  simp only [hh,←mul_sum,coreGram]
  by_cases p : y=z
  · subst z;rcases e_pm (b y) with v|v <;> simp [v]
  · simp [p]
lemma gramRow {k} (a b : Wd k → Bool) (y z : Wd k) :
    ∑ x : Wd k,SG a b y x*SG a b z x=if y=z then 2^k else 0 := by
  have sym x t : SG a b t x=SG b a x t := by unfold SG;rw [core_symm t x];ring
  simp only [sym,gramCol]
lemma fiber {k} (V : Finset (Wd k)) (w : Wd k) : (∑ w' ∈ V,if w=w' then (2:ℤ)^k else 0) ≤ 2^k := by
  classical
  rw [sum_ite_eq]
  split_ifs <;> first | exact le_rfl | positivity

theorem rectRow {k : ℕ} (aa bb : Wd k → Bool) (U V : Finset (Wd k)) (g : Wd k → ℤ) (hg : ∀ w, g w = 1 ∨ g w = -1) :
    (∑ w ∈ U, ∑ w' ∈ V, g w * SG aa bb w w') ^ 2 ≤ 2 ^ k * (U.card * V.card) := by
  have h1 : ∀ w, ∑ w' ∈ V, g w * SG aa bb w w' = g w * ∑ w' ∈ V, SG aa bb w w' := fun w => by rw [mul_sum]
  simp only [h1]
  have c := sum_mul_sq_le_sq_mul_sq U g (fun w => ∑ w' ∈ V, SG aa bb w w')
  have gs : ∑ w ∈ U, g w ^ 2 = U.card := by
    rw [sum_congr rfl (g := fun _ => (1 : ℤ)) fun w _ => by rcases hg w with h | h <;> simp [h]]; simp
  rw [gs] at c
  have s : ∑ w ∈ U, (∑ w' ∈ V, SG aa bb w w') ^ 2 ≤ V.card * 2 ^ k := by
    calc ∑ w ∈ U, (∑ w' ∈ V, SG aa bb w w') ^ 2 ≤ ∑ w : Wd k, (∑ w' ∈ V, SG aa bb w w') ^ 2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
      _ = ∑ a ∈ V, ∑ b ∈ V, ∑ w : Wd k, SG aa bb w a * SG aa bb w b := by
          simp only [sq, sum_mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun a _ => sum_comm
      _ ≤ ∑ a ∈ V, 2 ^ k := sum_le_sum fun a _ => by
          simp only [gramCol]; exact fiber V a
      _ = _ := by simp
  have hu : (0 : ℤ) ≤ U.card := by positivity
  nlinarith

theorem rectCol {k : ℕ} (aa bb : Wd k → Bool) (U V : Finset (Wd k)) (g : Wd k → ℤ) (hg : ∀ w, g w = 1 ∨ g w = -1) :
    (∑ w ∈ U, ∑ w' ∈ V, g w' * SG aa bb w w') ^ 2 ≤ 2 ^ k * (U.card * V.card) := by
  rw [sum_comm]
  have h1 : ∀ w', ∑ w ∈ U, g w' * SG aa bb w w' = g w' * ∑ w ∈ U, SG aa bb w w' := fun w => by rw [mul_sum]
  simp only [h1]
  have c := sum_mul_sq_le_sq_mul_sq V g (fun w' => ∑ w ∈ U, SG aa bb w w')
  have gs : ∑ w ∈ V, g w ^ 2 = V.card := by
    rw [sum_congr rfl (g := fun _ => (1 : ℤ)) fun w _ => by rcases hg w with h | h <;> simp [h]]; simp
  rw [gs] at c
  have s : ∑ w' ∈ V, (∑ w ∈ U, SG aa bb w w') ^ 2 ≤ U.card * 2 ^ k := by
    calc ∑ w' ∈ V, (∑ w ∈ U, SG aa bb w w') ^ 2 ≤ ∑ w' : Wd k, (∑ w ∈ U, SG aa bb w w') ^ 2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
      _ = ∑ a ∈ U, ∑ b ∈ U, ∑ w : Wd k, SG aa bb a w * SG aa bb b w := by
          simp only [sq, sum_mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun a _ => sum_comm
      _ ≤ ∑ a ∈ U, 2 ^ k := sum_le_sum fun a _ => by
          simp only [gramRow]; exact fiber U a
      _ = _ := by simp
  have hu : (0 : ℤ) ≤ V.card := by positivity
  nlinarith

section Proto
variable {E : Type} [DecidableEq E] {k N : ℕ} (A B H : Finset E) (X Y : Wd k → Finset E)
  (hX : ∀ w, X w ⊆ A) (hY : ∀ w, Y w ⊆ B)
  (op : Fin (N + 1) → E ⊕ (Fin (N + 1) × Fin (N + 1))) (region : Finset (Fin (N + 1))) (width : Fin (N + 1) → ℕ)
  (leaf : Fin (N + 1) → Bool → ℕ) (join : Fin (N + 1) → ℕ → ℕ → ℕ) (v : Finset E → Fin (N + 1) → ℕ)
  (h1 : ∀ j p q, op j = Sum.inr (p, q) → p.val < j.val ∧ q.val < j.val)
  (h2 : ∀ j x, op j = Sum.inl x → (x ∈ A → j ∈ region) ∧ (x ∈ B → j ∉ region))
  (h3 : ∀ D j, v D j < 2 ^ width j ∧ v D j = (op j).elim (fun x => leaf j (decide (x ∈ D))) (fun z => join j (v D z.1) (v D z.2)))
  (Cr : Finset (Fin (N + 1)))
  (hCr : ∀ i, i ∈ Cr ↔ ∃ j p q, op j = Sum.inr (p, q) ∧ (i = p ∨ i = q) ∧ (i ∈ region ↔ j ∉ region))

def DD (w w' : Wd k) : Finset E := H ∪ X w ∪ Y w'
def tra (w w' : Wd k) : Fin (N + 1) → ℕ := fun i => if i ∈ Cr then v (DD H X Y w w') i else 0

include hX hY h1 h2 h3 hCr in
theorem cut_paste (w a : Wd k) (w' a' : Wd k) (h : tra H X Y v Cr w a' = tra H X Y v Cr a w') : ∀ n, ∀ j : Fin (N + 1), j.val < n →
    (j ∈ region → v (DD H X Y w w') j = v (DD H X Y w a') j) ∧ (j ∉ region → v (DD H X Y w w') j = v (DD H X Y a w') j) := by
  have hc : ∀ i ∈ Cr, v (DD H X Y w a') i = v (DD H X Y a w') i := fun i hi => by
    have := congrFun h i
    unfold tra at this
    rwa [if_pos hi, if_pos hi] at this
  intro n
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    intro j hj
    have e1 := (h3 (DD H X Y w w') j).2
    have e2 := (h3 (DD H X Y w a') j).2
    have e3 := (h3 (DD H X Y a w') j).2
    cases hop : op j with
    | inl x =>
      rw [hop] at e1 e2 e3
      simp only [Sum.elim_inl] at e1 e2 e3
      obtain ⟨hA, hB⟩ := h2 j x hop
      constructor
      · intro hj'
        have hxB : x ∉ B := fun hh => hB hh hj'
        rw [e1, e2]
        have : (x ∈ DD H X Y w w') ↔ (x ∈ DD H X Y w a') := by
          unfold DD
          simp only [mem_union]
          have y1 : x ∉ Y w' := fun hh => hxB (hY _ hh)
          have y2 : x ∉ Y a' := fun hh => hxB (hY _ hh)
          tauto
        simp only [this]
      · intro hj'
        have hxA : x ∉ A := fun hh => hj' (hA hh)
        rw [e1, e3]
        have : (x ∈ DD H X Y w w') ↔ (x ∈ DD H X Y a w') := by
          unfold DD
          simp only [mem_union]
          have y1 : x ∉ X w := fun hh => hxA (hX _ hh)
          have y2 : x ∉ X a := fun hh => hxA (hX _ hh)
          tauto
        simp only [this]
    | inr z =>
      obtain ⟨p, q⟩ := z
      rw [hop] at e1 e2 e3
      simp only [Sum.elim_inr] at e1 e2 e3
      obtain ⟨hp, hq⟩ := h1 j p q hop
      have key : ∀ i : Fin (N + 1), (i = p ∨ i = q) → i.val < n → (j ∈ region → v (DD H X Y w w') i = v (DD H X Y w a') i) ∧ (j ∉ region → v (DD H X Y w w') i = v (DD H X Y a w') i) := by
        intro i hi hin
        obtain ⟨i1, i2⟩ := ih i hin
        constructor
        · intro hj'
          by_cases hir : i ∈ region
          · exact i1 hir
          · have : i ∈ Cr := (hCr i).2 ⟨j, p, q, hop, hi, by tauto⟩
            rw [i2 hir, hc i this]
        · intro hj'
          by_cases hir : i ∈ region
          · have : i ∈ Cr := (hCr i).2 ⟨j, p, q, hop, hi, by tauto⟩
            rw [i1 hir, hc i this]
          · exact i2 hir
      have kp := key p (Or.inl rfl) (by omega)
      have kq := key q (Or.inr rfl) (by omega)
      constructor
      · intro hj'; rw [e1, e2, kp.1 hj', kq.1 hj']
      · intro hj'; rw [e1, e3, kp.2 hj', kq.2 hj']

include hX hY h1 h2 h3 hCr in
theorem corr (aa bb : Wd k → Bool) (out : ℕ → Bool) :
    (∑ w : Wd k, ∑ w' : Wd k, e (out (v (DD H X Y w w') (Fin.last N))) * SG aa bb w w') ^ 2 * 2 ^ k ≤
      2 ^ (∑ i ∈ Cr, width i) * (2 ^ (2*k)) ^ 2 := by
  classical
  let Pi : Finset (Fin (N + 1) → ℕ) := Fintype.piFinset fun i => if i ∈ Cr then range (2 ^ width i) else {0}
  have hPi : (Pi.card : ℤ) = 2 ^ (∑ i ∈ Cr, width i) := by
    rw [Fintype.card_piFinset]
    have : ∀ i, (if i ∈ Cr then range (2 ^ width i) else {0}).card = if i ∈ Cr then 2 ^ width i else 1 := fun i => by split_ifs <;> simp
    rw [prod_congr rfl fun i _ => this i, prod_ite_mem, univ_inter, prod_pow_eq_pow_sum]
    push_cast; rfl
  let t := tra H X Y v Cr
  have ht : ∀ w w', t w w' ∈ Pi := fun w w' => Fintype.mem_piFinset.2 fun i => by
    dsimp only [t, tra]
    split_ifs
    · exact mem_range.2 (h3 _ _).1
    · simp
  let U : (Fin (N + 1) → ℕ) → Finset (Wd k) := fun π => univ.filter fun w => ∃ w', t w w' = π
  let V : (Fin (N + 1) → ℕ) → Finset (Wd k) := fun π => univ.filter fun w' => ∃ w, t w w' = π
  have rect : ∀ π w w', w ∈ U π → w' ∈ V π → t w w' = π := by
    intro π w w' hw hw'
    obtain ⟨a', ha'⟩ := (mem_filter.1 hw).2
    obtain ⟨a, ha⟩ := (mem_filter.1 hw').2
    have cp := cut_paste A B H X Y hX hY op region width leaf join v h1 h2 h3 Cr hCr w a w' a' (ha'.trans ha.symm) (N + 1)
    funext i
    have c := cp i i.isLt
    have r1 : t w a' i = π i := by rw [ha']
    have r2 : t a w' i = π i := by rw [ha]
    dsimp only [t, tra] at r1 r2 ⊢
    split_ifs at r1 r2 ⊢ with hi
    · by_cases hr : i ∈ region
      · rw [c.1 hr]; exact r1
      · rw [c.2 hr]; exact r2
    · exact r1
  have mem : ∀ π w w', (w ∈ U π ∧ w' ∈ V π) ↔ t w w' = π := fun π w w' =>
    ⟨fun h => rect π w w' h.1 h.2, fun h => ⟨mem_filter.2 ⟨mem_univ _, w', h⟩, mem_filter.2 ⟨mem_univ _, w, h⟩⟩⟩
  let F : Wd k → Wd k → ℤ := fun w w' => e (out (v (DD H X Y w w') (Fin.last N))) * SG aa bb w w'
  let Zz : (Fin (N + 1) → ℕ) → ℤ := fun π => ∑ w ∈ U π, ∑ w' ∈ V π, F w w'
  have split : ∀ f : Wd k → Wd k → ℤ, ∑ w, ∑ w', f w w' = ∑ π ∈ Pi, ∑ w ∈ U π, ∑ w' ∈ V π, f w w' := by
    intro f
    have e1 : ∀ π, ∑ w ∈ U π, ∑ w' ∈ V π, f w w' = ∑ w, ∑ w', if t w w' = π then f w w' else 0 := by
      intro π
      rw [← sum_subset (subset_univ (U π))]
      · refine sum_congr rfl fun w hw => ?_
        rw [← sum_subset (subset_univ (V π))]
        · exact sum_congr rfl fun w' hw' => by rw [if_pos (rect π w w' hw hw')]
        · intro w' _ hn
          rw [if_neg fun h => hn ((mem π w w').2 h).2]
      · intro w _ hn
        exact sum_eq_zero fun w' _ => by rw [if_neg fun h => hn ((mem π w w').2 h).1]
    rw [sum_congr rfl fun π _ => e1 π, sum_comm (s := Pi)]
    refine sum_congr rfl fun w _ => ?_
    rw [sum_comm (s := Pi)]
    refine sum_congr rfl fun w' _ => ?_
    rw [sum_ite_eq, if_pos (ht w w')]
  have hZ : ∀ π, Zz π ^ 2 ≤ 2 ^ k * ((U π).card * (V π).card) := by
    intro π
    by_cases hl : Fin.last N ∈ region
    · let g : Wd k → ℤ := fun w => if h : ∃ w', t w w' = π then e (out (v (DD H X Y w h.choose) (Fin.last N))) else 1
      have hg : ∀ w, g w = 1 ∨ g w = -1 := fun w => by dsimp only [g]; split_ifs; exacts [e_pm _, Or.inl rfl]
      have : Zz π = ∑ w ∈ U π, ∑ w' ∈ V π, g w * SG aa bb w w' := by
        refine sum_congr rfl fun w hw => sum_congr rfl fun w' hw' => ?_
        have hx := (mem_filter.1 hw).2
        dsimp only [F, g]
        rw [dif_pos hx]
        obtain ⟨a, ha⟩ := (mem_filter.1 hw').2
        have cp := cut_paste A B H X Y hX hY op region width leaf join v h1 h2 h3 Cr hCr w a w' hx.choose (hx.choose_spec.trans ha.symm) (N + 1) (Fin.last N) (Fin.last N).isLt
        rw [cp.1 hl]
      rw [this]; exact rectRow aa bb _ _ g hg
    · let g : Wd k → ℤ := fun w' => if h : ∃ w, t w w' = π then e (out (v (DD H X Y h.choose w') (Fin.last N))) else 1
      have hg : ∀ w, g w = 1 ∨ g w = -1 := fun w => by dsimp only [g]; split_ifs; exacts [e_pm _, Or.inl rfl]
      have : Zz π = ∑ w ∈ U π, ∑ w' ∈ V π, g w' * SG aa bb w w' := by
        refine sum_congr rfl fun w hw => sum_congr rfl fun w' hw' => ?_
        have hx := (mem_filter.1 hw').2
        dsimp only [F, g]
        rw [dif_pos hx]
        obtain ⟨a', ha'⟩ := (mem_filter.1 hw).2
        have cp := cut_paste A B H X Y hX hY op region width leaf join v h1 h2 h3 Cr hCr w hx.choose w' a' (ha'.trans hx.choose_spec.symm) (N + 1) (Fin.last N) (Fin.last N).isLt
        rw [cp.2 hl]
      rw [this]; exact rectCol aa bb _ _ g hg
  have hcs := sum_mul_sq_le_sq_mul_sq Pi (fun _ => (1 : ℤ)) Zz
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
  rw [hPi] at hcs
  have hcount : ∑ π ∈ Pi, ((U π).card * (V π).card : ℤ) = 2 ^ (2*k) := by
    have := split (fun _ _ => 1)
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at this
    rw [← this]
    simp [Wd,pow_mul,← sq]
    rw [←pow_mul,Nat.mul_comm k 2,pow_mul]
    norm_num
  have htot : ∑ w : Wd k, ∑ w' : Wd k, F w w' = ∑ π ∈ Pi, Zz π := split F
  change (∑ w : Wd k, ∑ w' : Wd k, F w w') ^ 2 * 2 ^ k ≤ _
  rw [htot]
  have hs : ∑ π ∈ Pi, Zz π ^ 2 ≤ 2 ^ k * 2 ^ (2*k) := by
    rw [← hcount, mul_sum]; exact sum_le_sum fun π _ => hZ π
  have p1 : (0 : ℤ) ≤ 2 ^ (∑ i ∈ Cr, width i) := by positivity
  have p2 : (0 : ℤ) ≤ 2 ^ k := by positivity
  calc (∑ π ∈ Pi, Zz π) ^ 2 * 2 ^ k ≤ (2 ^ (∑ i ∈ Cr, width i) * ∑ π ∈ Pi, Zz π ^ 2) * 2 ^ k := mul_le_mul_of_nonneg_right hcs p2
    _ ≤ (2 ^ (∑ i ∈ Cr, width i) * (2 ^ k * 2 ^ (2*k))) * 2 ^ k := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs p1) p2
    _ = 2 ^ (∑ i ∈ Cr, width i) * (2 ^ (2*k)) ^ 2 := by ring

end Proto
end PEqualNP.Outside.L_lib_2956_aux

namespace PEqualNP.Outside.L_lib_2956_aux
open Finset
lemma variance {I : Type*} (S : Finset I) (w f : I → ℚ)
    (pos : ∀ i ∈ S,0 ≤ w i) (unit : ∑ i ∈ S,w i=1) :
    (∑ i ∈ S,w i*f i)^2 ≤ ∑ i ∈ S,w i*(f i)^2 := by
  let a := ∑ i ∈ S,w i*f i
  have total : 0 ≤ ∑ i ∈ S,w i*(f i-a)^2 := sum_nonneg fun i hi => mul_nonneg (pos i hi) (sq_nonneg _)
  have id (i) : w i*(f i-a)^2=w i*(f i)^2-2*a*(w i*f i)+a^2*w i := by ring
  simp only [id,sum_add_distrib,sum_sub_distrib,←mul_sum,unit,mul_one] at total
  change a^2 ≤ _
  change 0 ≤ (∑ i ∈ S,w i*(f i)^2)-2*a*a+a^2 at total
  linarith
theorem weightedMoment {I : Type*} (S : Finset I) (w f : I → ℚ) (j : I → ℕ) (c k : ℕ)
    (pos : ∀ i ∈ S,0 ≤ w i) (unit : ∑ i ∈ S,w i=1)
    (conditional : ∀ i ∈ S,(f i)^2*2^(j i) ≤ 2^(c+1))
    (moment : (∑ i ∈ S,w i/(2:ℚ)^(j i))*16^k ≤ 11^k) :
    (∑ i ∈ S,w i*f i)^2*16^k ≤ 2^(c+1)*11^k := by
  have power (i) : 0 < (2:ℚ)^(j i) := by positivity
  have point i (hi : i ∈ S) : w i*(f i)^2 ≤ 2^(c+1)*(w i/2^(j i)) := by
    have a := (le_div_iff₀ (power i)).mpr (conditional i hi)
    calc _ ≤ w i*(2^(c+1)/2^(j i)) := mul_le_mul_of_nonneg_left a (pos i hi)
         _ = _ := by ring
  have v := (variance S w f pos unit).trans (sum_le_sum point)
  rw [←mul_sum] at v
  calc _ ≤ (2^(c+1)*(∑ i ∈ S,w i/2^(j i)))*16^k := mul_le_mul_of_nonneg_right v (by positivity)
       _ = 2^(c+1)*((∑ i ∈ S,w i/2^(j i))*16^k) := mul_assoc _ _ _
       _ ≤ _ := mul_le_mul_of_nonneg_left moment (by positivity)
theorem countMoment {I : Type*} (S : Finset I) (w f : I → ℚ) (j : I → ℕ) (c k hits size : ℕ)
    (pos : ∀ i ∈ S,0 ≤ w i) (unit : ∑ i ∈ S,w i=1)
    (conditional : ∀ i ∈ S,(f i)^2*2^(j i) ≤ 2^(c+1))
    (moment : (∑ i ∈ S,w i/(2:ℚ)^(j i))*16^k ≤ 11^k)
    (marginal : 2*(hits:ℚ)-size=size*(∑ i ∈ S,w i*f i)) :
    16^k*(2*hits-size)^2 ≤ 2^(c+1)*11^k*size^2 := by
  by_cases le : size ≤ 2*hits
  · have vm := weightedMoment S w f j c k pos unit conditional moment
    have compare : (16:ℚ)^k*(((2*hits-size:ℕ):ℚ))^2 ≤ 2^(c+1)*11^k*(size:ℚ)^2 := by
      rw [Nat.cast_sub le,Nat.cast_mul,Nat.cast_ofNat,marginal,mul_pow]
      calc _ = ((∑ i ∈ S,w i*f i)^2*16^k)*(size:ℚ)^2 := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_right vm (sq_nonneg _)
    exact_mod_cast compare
  · rw [Nat.sub_eq_zero_of_le (by omega : 2*hits ≤ size)]
    simp
end PEqualNP.Outside.L_lib_2956_aux

namespace PEqualNP.Outside.L_lib_2956_aux
open Finset
structure Slice (E : Type) where
  dim : ℕ
  common : Finset E
  left : Wd dim → Finset E
  right : Wd dim → Finset E
  leftSign : Wd dim → Bool
  rightSign : Wd dim → Bool
namespace Slice
variable {E : Type} [DecidableEq E]
def graph (s : Slice E) (x y : Wd s.dim) := DD s.common s.left s.right x y
def mean (s : Slice E) (f : Finset E → ℚ) := (∑ x,∑ y,f (s.graph x y))/(2:ℚ)^(2*s.dim)
end Slice
noncomputable def score (p : Prop) (bit : Bool) : ℚ := by
  classical
  exact if bit=true ↔ p then 1 else -1
noncomputable def signTruth (p : Prop) : ℤ := by classical exact if p then -1 else 1
lemma scoreEq (p : Prop) (bit : Bool) : score p bit=((e bit*signTruth p:ℤ):ℚ) := by
  classical
  by_cases hp : p <;> cases bit <;> simp [score,signTruth,e,hp]
lemma scoreSum {E : Type} (F : Finset E) (prop : E → Prop) (test : E → Bool) :
    letI : ∀ p : Prop,Decidable p := Classical.propDecidable
    (∑ z ∈ F,score (prop z) (test z))=2*((F.filter (fun z => test z=true ↔ prop z)).card:ℚ)-F.card := by
  classical
  let pred (z : E) : Prop := test z=true ↔ prop z
  have point z : score (prop z) (test z)=2*(if pred z then 1 else 0)-1 := by
    by_cases hp : pred z <;> simp [score,pred] at hp ⊢ <;> norm_num [hp]
  rw [sum_congr rfl (fun z _ => point z),sum_sub_distrib,←mul_sum]
  have card : (∑ z ∈ F,if pred z then (1:ℚ) else 0)=(F.filter pred).card := by simp
  rw [card]
  simp [pred]
  congr 1
  ext a
  simp
section Correlation
variable {E : Type} [DecidableEq E] {N : ℕ} (A B : Finset E)
  (op : Fin (N+1) → E ⊕ (Fin (N+1) × Fin (N+1))) (region : Finset (Fin (N+1))) (width : Fin (N+1) → ℕ)
  (leaf : Fin (N+1) → Bool → ℕ) (join : Fin (N+1) → ℕ → ℕ → ℕ) (v : Finset E → Fin (N+1) → ℕ)
  (h1 : ∀ j p q,op j=Sum.inr (p,q) → p.val < j.val ∧ q.val < j.val)
  (h2 : ∀ j x,op j=Sum.inl x → (x ∈ A → j ∈ region) ∧ (x ∈ B → j ∉ region))
  (h3 : ∀ D j,v D j < 2^width j ∧ v D j=(op j).elim (fun x => leaf j (decide (x ∈ D))) (fun z => join j (v D z.1) (v D z.2)))
  (Cr : Finset (Fin (N+1))) (hCr : ∀ i,i ∈ Cr ↔ ∃ j p q,op j=Sum.inr (p,q) ∧ (i=p ∨ i=q) ∧ (i ∈ region ↔ j ∉ region))
  (out : ℕ → Bool)
include h1 h2 h3 hCr in
lemma sliceBound (s : Slice E) (good : Finset E → Prop) (sa : ∀ x,s.left x ⊆ A) (sb : ∀ y,s.right y ⊆ B)
    (law : ∀ x y,signTruth (good (s.graph x y))=SG s.leftSign s.rightSign x y) :
    (s.mean (fun D => score (good D) (out (v D (Fin.last N)))))^2*2^s.dim ≤ 2^(∑ i ∈ Cr,width i) := by
  let Z := ∑ x,∑ y,e (out (v (s.graph x y) (Fin.last N)))*SG s.leftSign s.rightSign x y
  have ci : Z^2*2^s.dim ≤ 2^(∑ i ∈ Cr,width i)*((2:ℤ)^(2*s.dim))^2 :=
    corr A B s.common s.left s.right sa sb op region width leaf join v h1 h2 h3 Cr hCr s.leftSign s.rightSign out
  have cq : (Z:ℚ)^2*2^s.dim ≤ 2^(∑ i ∈ Cr,width i)*((2:ℚ)^(2*s.dim))^2 := by exact_mod_cast ci
  have eq : s.mean (fun D => score (good D) (out (v D (Fin.last N))))=(Z:ℚ)/(2:ℚ)^(2*s.dim) := by
    unfold Slice.mean Z
    simp only [scoreEq,law,Int.cast_sum,Int.cast_mul]
  rw [eq,div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact cq
include h1 h2 h3 hCr in
theorem fromSlices {I : Type} (F : Finset (Finset E)) (good : Finset E → Prop) (k : ℕ) (S : Finset I) (w : I → ℚ)
    (s : I → Slice E) (pos : ∀ i ∈ S,0 ≤ w i) (unit : ∑ i ∈ S,w i=1)
    (own : ∀ i ∈ S,(∀ x,(s i).left x ⊆ A) ∧ ∀ y,(s i).right y ⊆ B)
    (law : ∀ i ∈ S,∀ x y,signTruth (good ((s i).graph x y))=SG (s i).leftSign (s i).rightSign x y)
    (moment : (∑ i ∈ S,w i/(2:ℚ)^((s i).dim))*16^k ≤ 11^k)
    (marginal : ∀ f : Finset E → ℚ,(∑ D ∈ F,f D)=(F.card:ℚ)*(∑ i ∈ S,w i*(s i).mean f)) :
    letI : ∀ p : Prop,Decidable p := Classical.propDecidable
    let hits := (F.filter (fun z => out (v z (Fin.last N))=true ↔ good z)).card
    16^k*(2*hits-F.card)^2 ≤ 2^((∑ i ∈ Cr,width i)+1)*11^k*F.card^2 := by
  classical
  dsimp only
  let reward (z : Finset E) := score (good z) (out (v z (Fin.last N)))
  apply countMoment S w (fun i => (s i).mean reward) (fun i => (s i).dim) _ _ _ _ pos unit _ moment
  · rw [←marginal reward]
    exact (scoreSum F good (fun z => out (v z (Fin.last N)))).symm
  · intro i hi
    apply (sliceBound A B op region width leaf join v h1 h2 h3 Cr hCr out (s i) good (own i hi).1 (own i hi).2 (law i hi)).trans
    rw [pow_succ]
    have h : (0:ℚ) ≤ 2^(∑ i ∈ Cr,width i) := by positivity
    linarith
end Correlation
end PEqualNP.Outside.L_lib_2956_aux

namespace PEqualNP.Outside.L_lib_2956_aux
open Finset
namespace Uniform
variable {U E : Type} [Fintype U] [DecidableEq E]
lemma counting (F : Finset E) (g : U → E) (inside : ∀ u,g u ∈ F) (q : ℕ)
    (law : ∀ D ∈ F,F.card*(univ.filter (fun u => g u=D)).card=q) (f : E → ℚ) :
    (F.card:ℚ)*(∑ u,f (g u))=q*(∑ D ∈ F,f D) := by
  classical
  have fiber (D : E) : (∑ u,if g u=D then f D else 0)=((univ.filter (fun u => g u=D)).card:ℚ)*f D := by
    rw [←sum_filter];simp
  have point (u : U) : f (g u)=∑ D ∈ F,if g u=D then f D else 0 := by simp [inside u]
  conv_lhs => rhs;rw [sum_congr rfl (fun u _ => point u),sum_comm]
  simp only [fiber,mul_sum]
  apply sum_congr rfl
  intro D hD
  rw [←mul_assoc]
  have cast := congrArg (fun n : ℕ => (n:ℚ)) (law D hD)
  simp only [Nat.cast_mul] at cast
  rw [cast]
variable {R k : ℕ}
abbrev Word (k : ℕ) := Finset (Fin k)
def scale (k : ℕ) : ℚ := (2^k)^2
def avg (R : ℕ) : ℚ := 1/R
noncomputable def mean {E : Type} (g : Word k → Word k → E) (f : E → ℚ) := (∑ x,∑ y,f (g x y))/scale k
lemma unit (hr : 0 < R) : ∑ _ : Fin R,avg R=1 := by
  have h : (R:ℚ)≠0 := by positivity
  simp [avg,h]
lemma avgPos (R : ℕ) : 0 ≤ avg R := by unfold avg;positivity
lemma marginal {E : Type} [DecidableEq E] (F : Finset E) (g : Fin R → Word k → Word k → E) (hr : 0 < R)
    (inside : ∀ u x y,g u x y ∈ F)
    (law : ∀ D ∈ F,F.card*(univ.filter (fun z : Fin R × (Word k × Word k) => g z.1 z.2.1 z.2.2=D)).card=R*(2^k)^2)
    (f : E → ℚ) : (∑ D ∈ F,f D)=(F.card:ℚ)*(∑ u,avg R*mean (g u) f) := by
  classical
  have h := counting F (fun z : Fin R × (Word k × Word k) => g z.1 z.2.1 z.2.2) (fun z => inside ..) _ law f
  simp only [Fintype.sum_prod_type,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at h
  have rpos : (R:ℚ)≠0 := by positivity
  have spos : scale k≠0 := by unfold scale;positivity
  change (F.card:ℚ)*(∑ u : Fin R,∑ x,∑ y,f (g u x y))=(R*scale k)*(∑ D ∈ F,f D) at h
  simp only [avg,mean,mul_div_assoc',←sum_div,←mul_sum]
  field_simp [rpos,spos]
  linarith
lemma moment (hr : 0 < R) (J : Fin R → Word k)
    (h : 16^k*(∑ u,2^(k-(J u).card)) ≤ 11^k*R*2^k) :
    (∑ u,avg R/(2:ℚ)^((J u).card))*16^k ≤ 11^k := by
  have hc : (16:ℚ)^k*(∑ u,(2:ℚ)^(k-(J u).card)) ≤ 11^k*R*2^k := by exact_mod_cast h
  have rpos : (0:ℚ) < R := by exact_mod_cast hr
  have ppos : (0:ℚ) < 2^k := by positivity
  have id (u : Fin R) : avg R/2^(J u).card=(2:ℚ)^(k-(J u).card)/((R:ℚ)*2^k) := by
    have foot : (J u).card ≤ k := by simpa using (card_le_univ (J u))
    have e : (2:ℚ)^(k-(J u).card)*2^(J u).card=2^k := by rw [←pow_add,Nat.sub_add_cancel foot]
    unfold avg;field_simp;linear_combination -e
  rw [sum_congr rfl (fun u _ => id u),←sum_div,div_mul_eq_mul_div,div_le_iff₀ (mul_pos rpos ppos)]
  linarith
end Uniform
end PEqualNP.Outside.L_lib_2956_aux

namespace PEqualNP.Outside.L_lib_2956_aux
namespace Mask
open Finset
variable {k : ℕ}
def encode (x : Wd k) := Finset.univ.filter (fun i => x i=true)
def decode (s : Finset (Fin k)) (i : Fin k) := decide (i∈s)
def words (k : ℕ) : Wd k ≃ Finset (Fin k) where
  toFun := encode
  invFun := decode
  left_inv x := by funext i;simp [decode,encode]
  right_inv s := by ext i;simp [decode,encode]
def char (J : Finset (Fin k)) (x y : Wd k) : ℤ := ∏ i ∈ J,e (x i && y i)
abbrev agrees (J : Finset (Fin k)) (x y : Wd k) := ∀ i ∈ J,x i=y i
lemma gram (J : Finset (Fin k)) (y z : Wd k) :
    (∑ x : Wd k,char J x y*char J x z)=if agrees J y z then 2^k else 0 := by
  classical
  let m (i : Fin k) (b : Bool) (t : Wd k) := if i∈J then e (b && t i) else 1
  have cp (x t) : char J x t=∏ i,m i (x i) t := by simp [char,m,prod_ite_mem]
  have h := (prod_univ_sum (fun _ : Fin k => (univ : Finset Bool)) (fun i b => m i b y*m i b z)).symm
  rw [Fintype.piFinset_univ] at h
  simp only [cp,←prod_mul_distrib]
  rw [h]
  have bit (i : Fin k) : (∑ b : Bool,m i b y*m i b z)=if i∈J ∧ y i≠z i then 0 else 2 := by
    by_cases hi : i∈J <;> cases hy : y i <;> cases hz : z i <;> simp [m,hi,hy,hz,e]
  simp only [bit]
  by_cases eq : agrees J y z
  · have none (i) : ¬(i∈J ∧ y i≠z i) := fun ⟨hi,ne⟩ => ne (eq i hi)
    simp [none,eq]
  · rw [if_neg eq]
    obtain ⟨i,hi,ne⟩ : ∃ i,i∈J ∧ y i≠z i := by simpa only [agrees,not_forall,exists_prop] using eq
    exact prod_eq_zero (mem_univ i) (if_pos ⟨hi,ne⟩)
lemma gramRow (J : Finset (Fin k)) (y z : Wd k) :
    (∑ x : Wd k,char J y x*char J z x)=if agrees J y z then 2^k else 0 := by
  have sym (a b) : char J a b=char J b a := by simp only [char,Bool.and_comm]
  simpa only [sym y,sym z] using gram J y z
lemma fiberSize (J : Finset (Fin k)) (x : Wd k) :
    (univ.filter (fun y => agrees J x y)).card ≤ 2^(k-J.card) := by
  classical
  let S := univ.filter (fun y => agrees J x y)
  let key (v : S) (t : ↥(Jᶜ)) := v.val t.val
  have inj : Function.Injective key := by
    intro a b eq
    apply Subtype.ext
    funext i
    by_cases hi : i∈J
    · exact ((mem_filter.mp a.property).2 i hi).symm.trans ((mem_filter.mp b.property).2 i hi)
    · exact congrFun eq ⟨i,mem_compl.mpr hi⟩
  have hc := Fintype.card_le_of_injective key inj
  calc _ = S.card := by rfl
       _ ≤ _ := by simpa [Fintype.card_fun,Finset.card_compl] using hc
lemma fiber (J : Finset (Fin k)) (V : Finset (Wd k)) (w : Wd k) :
    (∑ w' ∈ V,if agrees J w w' then (2:ℤ)^k else 0) ≤ 2^(2*k-J.card) := by
  classical
  have hJ : J.card ≤ k := by simpa using (card_le_univ J)
  calc _ ≤ ∑ w' : Wd k,if agrees J w w' then (2:ℤ)^k else 0 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by split_ifs <;> positivity)
       _ = ((univ.filter (fun y => agrees J w y)).card:ℤ)*2^k := by rw [←sum_filter];simp
       _ ≤ (2:ℤ)^(k-J.card)*2^k := mul_le_mul_of_nonneg_right (by exact_mod_cast fiberSize J w) (by positivity)
       _ = _ := by rw [←pow_add,show k-J.card+k=2*k-J.card by omega]
lemma cardParity (J : Finset (Fin k)) (x y : Wd k) :
    char J x y = (-1:ℤ)^((encode x ∩ encode y ∩ J).card) := by
  classical
  let T := encode x ∩ encode y ∩ J
  have bit i (hi : i∈J) : e (x i && y i)=if i∈T then -1 else 1 := by
    cases hx : x i <;> cases hy : y i <;> simp [e,T,encode,hx,hy,hi]
  change (∏ i ∈ J,e (x i && y i))=(-1:ℤ)^T.card
  rw [prod_congr rfl bit,prod_ite_mem,inter_eq_right.mpr (show T ⊆ J from inter_subset_right)]
  simp
end Mask
end PEqualNP.Outside.L_lib_2956_aux

namespace PEqualNP.Outside.L_lib_2956_aux.Mask
open Finset
theorem rectRow {k : ℕ} (J : Finset (Fin k)) (U V : Finset (Wd k)) (g : Wd k → ℤ) (hg : ∀ w, g w = 1 ∨ g w = -1) :
    (∑ w ∈ U, ∑ w' ∈ V, g w * char J w w') ^ 2 ≤ 2 ^ (2*k-J.card) * (U.card * V.card) := by
  have h1 : ∀ w, ∑ w' ∈ V, g w * char J w w' = g w * ∑ w' ∈ V, char J w w' := fun w => by rw [mul_sum]
  simp only [h1]
  have c := sum_mul_sq_le_sq_mul_sq U g (fun w => ∑ w' ∈ V, char J w w')
  have gs : ∑ w ∈ U, g w ^ 2 = U.card := by
    rw [sum_congr rfl (g := fun _ => (1 : ℤ)) fun w _ => by rcases hg w with h | h <;> simp [h]]; simp
  rw [gs] at c
  have s : ∑ w ∈ U, (∑ w' ∈ V, char J w w') ^ 2 ≤ V.card * 2 ^ (2*k-J.card) := by
    calc ∑ w ∈ U, (∑ w' ∈ V, char J w w') ^ 2 ≤ ∑ w : Wd k, (∑ w' ∈ V, char J w w') ^ 2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
      _ = ∑ a ∈ V, ∑ b ∈ V, ∑ w : Wd k, char J w a * char J w b := by
          simp only [sq, sum_mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun a _ => sum_comm
      _ ≤ ∑ a ∈ V, 2 ^ (2*k-J.card) := sum_le_sum fun a _ => by
          simp only [gram]; exact fiber J V a
      _ = _ := by simp
  have hu : (0 : ℤ) ≤ U.card := by positivity
  nlinarith

theorem rectCol {k : ℕ} (J : Finset (Fin k)) (U V : Finset (Wd k)) (g : Wd k → ℤ) (hg : ∀ w, g w = 1 ∨ g w = -1) :
    (∑ w ∈ U, ∑ w' ∈ V, g w' * char J w w') ^ 2 ≤ 2 ^ (2*k-J.card) * (U.card * V.card) := by
  rw [sum_comm]
  have h1 : ∀ w', ∑ w ∈ U, g w' * char J w w' = g w' * ∑ w ∈ U, char J w w' := fun w => by rw [mul_sum]
  simp only [h1]
  have c := sum_mul_sq_le_sq_mul_sq V g (fun w' => ∑ w ∈ U, char J w w')
  have gs : ∑ w ∈ V, g w ^ 2 = V.card := by
    rw [sum_congr rfl (g := fun _ => (1 : ℤ)) fun w _ => by rcases hg w with h | h <;> simp [h]]; simp
  rw [gs] at c
  have s : ∑ w' ∈ V, (∑ w ∈ U, char J w w') ^ 2 ≤ U.card * 2 ^ (2*k-J.card) := by
    calc ∑ w' ∈ V, (∑ w ∈ U, char J w w') ^ 2 ≤ ∑ w' : Wd k, (∑ w ∈ U, char J w w') ^ 2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
      _ = ∑ a ∈ U, ∑ b ∈ U, ∑ w : Wd k, char J a w * char J b w := by
          simp only [sq, sum_mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun a _ => sum_comm
      _ ≤ ∑ a ∈ U, 2 ^ (2*k-J.card) := sum_le_sum fun a _ => by
          simp only [gramRow]; exact fiber J U a
      _ = _ := by simp
  have hu : (0 : ℤ) ≤ V.card := by positivity
  nlinarith

section Proto
variable {E : Type} [DecidableEq E] {k N : ℕ} (A B H : Finset E) (X Y : Wd k → Finset E)
  (hX : ∀ w, X w ⊆ A) (hY : ∀ w, Y w ⊆ B)
  (op : Fin (N + 1) → E ⊕ (Fin (N + 1) × Fin (N + 1))) (region : Finset (Fin (N + 1))) (width : Fin (N + 1) → ℕ)
  (leaf : Fin (N + 1) → Bool → ℕ) (join : Fin (N + 1) → ℕ → ℕ → ℕ) (v : Finset E → Fin (N + 1) → ℕ)
  (h1 : ∀ j p q, op j = Sum.inr (p, q) → p.val < j.val ∧ q.val < j.val)
  (h2 : ∀ j x, op j = Sum.inl x → (x ∈ A → j ∈ region) ∧ (x ∈ B → j ∉ region))
  (h3 : ∀ D j, v D j < 2 ^ width j ∧ v D j = (op j).elim (fun x => leaf j (decide (x ∈ D))) (fun z => join j (v D z.1) (v D z.2)))
  (Cr : Finset (Fin (N + 1)))
  (hCr : ∀ i, i ∈ Cr ↔ ∃ j p q, op j = Sum.inr (p, q) ∧ (i = p ∨ i = q) ∧ (i ∈ region ↔ j ∉ region))

def DD (w w' : Wd k) : Finset E := H ∪ X w ∪ Y w'
def tra (w w' : Wd k) : Fin (N + 1) → ℕ := fun i => if i ∈ Cr then v (DD H X Y w w') i else 0

include hX hY h1 h2 h3 hCr in
theorem cut_paste (w a : Wd k) (w' a' : Wd k) (h : tra H X Y v Cr w a' = tra H X Y v Cr a w') : ∀ n, ∀ j : Fin (N + 1), j.val < n →
    (j ∈ region → v (DD H X Y w w') j = v (DD H X Y w a') j) ∧ (j ∉ region → v (DD H X Y w w') j = v (DD H X Y a w') j) := by
  have hc : ∀ i ∈ Cr, v (DD H X Y w a') i = v (DD H X Y a w') i := fun i hi => by
    have := congrFun h i
    unfold tra at this
    rwa [if_pos hi, if_pos hi] at this
  intro n
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    intro j hj
    have e1 := (h3 (DD H X Y w w') j).2
    have e2 := (h3 (DD H X Y w a') j).2
    have e3 := (h3 (DD H X Y a w') j).2
    cases hop : op j with
    | inl x =>
      rw [hop] at e1 e2 e3
      simp only [Sum.elim_inl] at e1 e2 e3
      obtain ⟨hA, hB⟩ := h2 j x hop
      constructor
      · intro hj'
        have hxB : x ∉ B := fun hh => hB hh hj'
        rw [e1, e2]
        have : (x ∈ DD H X Y w w') ↔ (x ∈ DD H X Y w a') := by
          unfold DD
          simp only [mem_union]
          have y1 : x ∉ Y w' := fun hh => hxB (hY _ hh)
          have y2 : x ∉ Y a' := fun hh => hxB (hY _ hh)
          tauto
        simp only [this]
      · intro hj'
        have hxA : x ∉ A := fun hh => hj' (hA hh)
        rw [e1, e3]
        have : (x ∈ DD H X Y w w') ↔ (x ∈ DD H X Y a w') := by
          unfold DD
          simp only [mem_union]
          have y1 : x ∉ X w := fun hh => hxA (hX _ hh)
          have y2 : x ∉ X a := fun hh => hxA (hX _ hh)
          tauto
        simp only [this]
    | inr z =>
      obtain ⟨p, q⟩ := z
      rw [hop] at e1 e2 e3
      simp only [Sum.elim_inr] at e1 e2 e3
      obtain ⟨hp, hq⟩ := h1 j p q hop
      have key : ∀ i : Fin (N + 1), (i = p ∨ i = q) → i.val < n → (j ∈ region → v (DD H X Y w w') i = v (DD H X Y w a') i) ∧ (j ∉ region → v (DD H X Y w w') i = v (DD H X Y a w') i) := by
        intro i hi hin
        obtain ⟨i1, i2⟩ := ih i hin
        constructor
        · intro hj'
          by_cases hir : i ∈ region
          · exact i1 hir
          · have : i ∈ Cr := (hCr i).2 ⟨j, p, q, hop, hi, by tauto⟩
            rw [i2 hir, hc i this]
        · intro hj'
          by_cases hir : i ∈ region
          · have : i ∈ Cr := (hCr i).2 ⟨j, p, q, hop, hi, by tauto⟩
            rw [i1 hir, hc i this]
          · exact i2 hir
      have kp := key p (Or.inl rfl) (by omega)
      have kq := key q (Or.inr rfl) (by omega)
      constructor
      · intro hj'; rw [e1, e2, kp.1 hj', kq.1 hj']
      · intro hj'; rw [e1, e3, kp.2 hj', kq.2 hj']

include hX hY h1 h2 h3 hCr in
theorem corr (J : Finset (Fin k)) (out : ℕ → Bool) :
    (∑ w : Wd k, ∑ w' : Wd k, e (out (v (DD H X Y w w') (Fin.last N))) * char J w w') ^ 2 * 2 ^ J.card ≤
      2 ^ (∑ i ∈ Cr, width i) * (2 ^ (2*k)) ^ 2 := by
  classical
  let Pi : Finset (Fin (N + 1) → ℕ) := Fintype.piFinset fun i => if i ∈ Cr then range (2 ^ width i) else {0}
  have hPi : (Pi.card : ℤ) = 2 ^ (∑ i ∈ Cr, width i) := by
    rw [Fintype.card_piFinset]
    have : ∀ i, (if i ∈ Cr then range (2 ^ width i) else {0}).card = if i ∈ Cr then 2 ^ width i else 1 := fun i => by split_ifs <;> simp
    rw [prod_congr rfl fun i _ => this i, prod_ite_mem, univ_inter, prod_pow_eq_pow_sum]
    push_cast; rfl
  let t := tra H X Y v Cr
  have ht : ∀ w w', t w w' ∈ Pi := fun w w' => Fintype.mem_piFinset.2 fun i => by
    dsimp only [t, tra]
    split_ifs
    · exact mem_range.2 (h3 _ _).1
    · simp
  let U : (Fin (N + 1) → ℕ) → Finset (Wd k) := fun π => univ.filter fun w => ∃ w', t w w' = π
  let V : (Fin (N + 1) → ℕ) → Finset (Wd k) := fun π => univ.filter fun w' => ∃ w, t w w' = π
  have rect : ∀ π w w', w ∈ U π → w' ∈ V π → t w w' = π := by
    intro π w w' hw hw'
    obtain ⟨a', ha'⟩ := (mem_filter.1 hw).2
    obtain ⟨a, ha⟩ := (mem_filter.1 hw').2
    have cp := cut_paste A B H X Y hX hY op region width leaf join v h1 h2 h3 Cr hCr w a w' a' (ha'.trans ha.symm) (N + 1)
    funext i
    have c := cp i i.isLt
    have r1 : t w a' i = π i := by rw [ha']
    have r2 : t a w' i = π i := by rw [ha]
    dsimp only [t, tra] at r1 r2 ⊢
    split_ifs at r1 r2 ⊢ with hi
    · by_cases hr : i ∈ region
      · rw [c.1 hr]; exact r1
      · rw [c.2 hr]; exact r2
    · exact r1
  have mem : ∀ π w w', (w ∈ U π ∧ w' ∈ V π) ↔ t w w' = π := fun π w w' =>
    ⟨fun h => rect π w w' h.1 h.2, fun h => ⟨mem_filter.2 ⟨mem_univ _, w', h⟩, mem_filter.2 ⟨mem_univ _, w, h⟩⟩⟩
  let F : Wd k → Wd k → ℤ := fun w w' => e (out (v (DD H X Y w w') (Fin.last N))) * char J w w'
  let Zz : (Fin (N + 1) → ℕ) → ℤ := fun π => ∑ w ∈ U π, ∑ w' ∈ V π, F w w'
  have split : ∀ f : Wd k → Wd k → ℤ, ∑ w, ∑ w', f w w' = ∑ π ∈ Pi, ∑ w ∈ U π, ∑ w' ∈ V π, f w w' := by
    intro f
    have e1 : ∀ π, ∑ w ∈ U π, ∑ w' ∈ V π, f w w' = ∑ w, ∑ w', if t w w' = π then f w w' else 0 := by
      intro π
      rw [← sum_subset (subset_univ (U π))]
      · refine sum_congr rfl fun w hw => ?_
        rw [← sum_subset (subset_univ (V π))]
        · exact sum_congr rfl fun w' hw' => by rw [if_pos (rect π w w' hw hw')]
        · intro w' _ hn
          rw [if_neg fun h => hn ((mem π w w').2 h).2]
      · intro w _ hn
        exact sum_eq_zero fun w' _ => by rw [if_neg fun h => hn ((mem π w w').2 h).1]
    rw [sum_congr rfl fun π _ => e1 π, sum_comm (s := Pi)]
    refine sum_congr rfl fun w _ => ?_
    rw [sum_comm (s := Pi)]
    refine sum_congr rfl fun w' _ => ?_
    rw [sum_ite_eq, if_pos (ht w w')]
  have hZ : ∀ π, Zz π ^ 2 ≤ 2 ^ (2*k-J.card) * ((U π).card * (V π).card) := by
    intro π
    by_cases hl : Fin.last N ∈ region
    · let g : Wd k → ℤ := fun w => if h : ∃ w', t w w' = π then e (out (v (DD H X Y w h.choose) (Fin.last N))) else 1
      have hg : ∀ w, g w = 1 ∨ g w = -1 := fun w => by dsimp only [g]; split_ifs; exacts [e_pm _, Or.inl rfl]
      have : Zz π = ∑ w ∈ U π, ∑ w' ∈ V π, g w * char J w w' := by
        refine sum_congr rfl fun w hw => sum_congr rfl fun w' hw' => ?_
        have hx := (mem_filter.1 hw).2
        dsimp only [F, g]
        rw [dif_pos hx]
        obtain ⟨a, ha⟩ := (mem_filter.1 hw').2
        have cp := cut_paste A B H X Y hX hY op region width leaf join v h1 h2 h3 Cr hCr w a w' hx.choose (hx.choose_spec.trans ha.symm) (N + 1) (Fin.last N) (Fin.last N).isLt
        rw [cp.1 hl]
      rw [this]; exact rectRow J _ _ g hg
    · let g : Wd k → ℤ := fun w' => if h : ∃ w, t w w' = π then e (out (v (DD H X Y h.choose w') (Fin.last N))) else 1
      have hg : ∀ w, g w = 1 ∨ g w = -1 := fun w => by dsimp only [g]; split_ifs; exacts [e_pm _, Or.inl rfl]
      have : Zz π = ∑ w ∈ U π, ∑ w' ∈ V π, g w' * char J w w' := by
        refine sum_congr rfl fun w hw => sum_congr rfl fun w' hw' => ?_
        have hx := (mem_filter.1 hw').2
        dsimp only [F, g]
        rw [dif_pos hx]
        obtain ⟨a', ha'⟩ := (mem_filter.1 hw).2
        have cp := cut_paste A B H X Y hX hY op region width leaf join v h1 h2 h3 Cr hCr w hx.choose w' a' (ha'.trans hx.choose_spec.symm) (N + 1) (Fin.last N) (Fin.last N).isLt
        rw [cp.2 hl]
      rw [this]; exact rectCol J _ _ g hg
  have hcs := sum_mul_sq_le_sq_mul_sq Pi (fun _ => (1 : ℤ)) Zz
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
  rw [hPi] at hcs
  have hcount : ∑ π ∈ Pi, ((U π).card * (V π).card : ℤ) = 2 ^ (2*k) := by
    have := split (fun _ _ => 1)
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at this
    rw [← this]
    simp [Wd,pow_mul,← sq]
    rw [←pow_mul,Nat.mul_comm k 2,pow_mul]
    norm_num
  have htot : ∑ w : Wd k, ∑ w' : Wd k, F w w' = ∑ π ∈ Pi, Zz π := split F
  change (∑ w : Wd k, ∑ w' : Wd k, F w w') ^ 2 * 2 ^ J.card ≤ _
  rw [htot]
  have hs : ∑ π ∈ Pi, Zz π ^ 2 ≤ 2 ^ (2*k-J.card) * 2 ^ (2*k) := by
    rw [← hcount, mul_sum]; exact sum_le_sum fun π _ => hZ π
  have p1 : (0 : ℤ) ≤ 2 ^ (∑ i ∈ Cr, width i) := by positivity
  have p2 : (0 : ℤ) ≤ 2 ^ J.card := by positivity
  calc (∑ π ∈ Pi, Zz π) ^ 2 * 2 ^ J.card ≤ (2 ^ (∑ i ∈ Cr, width i) * ∑ π ∈ Pi, Zz π ^ 2) * 2 ^ J.card := mul_le_mul_of_nonneg_right hcs p2
    _ ≤ (2 ^ (∑ i ∈ Cr, width i) * (2 ^ (2*k-J.card) * 2 ^ (2*k))) * 2 ^ J.card := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs p1) p2
    _ = 2 ^ (∑ i ∈ Cr, width i) * (2 ^ (2*k)) ^ 2 := by
      have cap : J.card ≤ k := by simpa using (card_le_univ J)
      have ex : (2:ℤ)^(2*k-J.card)*2^J.card=2^(2*k) := by rw [←pow_add];congr 1;omega
      linear_combination 2^(∑ i ∈ Cr,width i)*2^(2*k)*ex

end Proto
end PEqualNP.Outside.L_lib_2956_aux.Mask

namespace PEqualNP.Outside.L_lib_2956_aux
open Finset Uniform
namespace Package
variable {E : Type} [DecidableEq E] {k N : ℕ}
lemma phase (J : Word k) (flip : Bool) (x y : Wd k) (p : Prop)
    (ok : p ↔ ((Mask.encode x ∩ Mask.encode y ∩ J).card+flip.toNat) % 2=0) :
    signTruth p=(-e flip)*Mask.char J x y := by
  classical
  rw [Mask.cardParity,neg_one_pow_eq_pow_mod_two]
  let n := (Mask.encode x ∩ Mask.encode y ∩ J).card
  change signTruth p= -e flip*(-1:ℤ)^(n % 2)
  have h : n % 2=0 ∨ n % 2=1 := by omega
  change p ↔ (n+flip.toNat) % 2=0 at ok
  cases flip with
  | false =>
    simp only [Bool.toNat_false,Nat.add_zero] at ok
    rcases h with z|o
    · have hp := ok.mpr z
      norm_num [signTruth,hp,e,z]
    · have hp : ¬p := fun hp => by have t := ok.mp hp;omega
      norm_num [signTruth,hp,e,o]
  | true =>
    simp only [Bool.toNat_true] at ok
    rcases h with z|o
    · have hp : ¬p := fun hp => by have t := ok.mp hp;omega
      norm_num [signTruth,hp,e,z]
    · have hp := ok.mpr (by omega)
      norm_num [signTruth,hp,e,o]
section Compute
variable (A B : Finset E) (op : Fin (N+1) → E ⊕ (Fin (N+1) × Fin (N+1))) (region : Finset (Fin (N+1))) (width : Fin (N+1) → ℕ)
  (leaf : Fin (N+1) → Bool → ℕ) (join : Fin (N+1) → ℕ → ℕ → ℕ) (v : Finset E → Fin (N+1) → ℕ)
  (h1 : ∀ j p q,op j=Sum.inr (p,q) → p.val < j.val ∧ q.val < j.val)
  (h2 : ∀ j x,op j=Sum.inl x → (x ∈ A → j ∈ region) ∧ (x ∈ B → j ∉ region))
  (h3 : ∀ D j,v D j < 2^width j ∧ v D j=(op j).elim (fun x => leaf j (decide (x ∈ D))) (fun z => join j (v D z.1) (v D z.2)))
  (Cr : Finset (Fin (N+1))) (hCr : ∀ i,i ∈ Cr ↔ ∃ j p q,op j=Sum.inr (p,q) ∧ (i=p ∨ i=q) ∧ (i ∈ region ↔ j ∉ region))
  (out : ℕ → Bool) (good : Finset E → Prop)
include h1 h2 h3 hCr in
lemma fixed (J : Word k) (flip : Bool) (H : Finset E) (X Y : Word k → Finset E)
    (own : ∀ x,X x ⊆ A ∧ Y x ⊆ B) (law : ∀ x y,good (H ∪ X x ∪ Y y) ↔ ((x ∩ y ∩ J).card+flip.toNat) % 2=0) :
    (mean (fun x y => H ∪ X x ∪ Y y) (fun D => score (good D) (out (v D (Fin.last N)))))^2*2^J.card ≤ 2^((∑ i ∈ Cr,width i)+1) := by
  let XX (x : Wd k) := X (Mask.encode x)
  let YY (x : Wd k) := Y (Mask.encode x)
  let graph (x y : Wd k) := H ∪ XX x ∪ YY y
  let quality (x y : Word k) := score (good (H ∪ X x ∪ Y y)) (out (v (H ∪ X x ∪ Y y) (Fin.last N)))
  let Z := ∑ x : Wd k,∑ y : Wd k,e (out (v (graph x y) (Fin.last N)))*Mask.char J x y
  have ci : Z^2*2^J.card ≤ 2^(∑ i ∈ Cr,width i)*((2:ℤ)^(2*k))^2 :=
    Mask.corr A B H XX YY (fun x => (own _).1) (fun y => (own _).2) op region width leaf join v h1 h2 h3 Cr hCr J out
  have cq : (Z:ℚ)^2*2^J.card ≤ 2^(∑ i ∈ Cr,width i)*((2:ℚ)^(2*k))^2 := by exact_mod_cast ci
  have flipSq : ((-e flip:ℤ):ℚ)^2=1 := by cases flip <;> norm_num [e]
  have localEq (x y : Wd k) : quality (Mask.encode x) (Mask.encode y)=((-e flip:ℤ):ℚ)*((e (out (v (graph x y) (Fin.last N)))*Mask.char J x y:ℤ):ℚ) := by
    change score (good (graph x y)) _=_
    rw [scoreEq,phase J flip x y _ (law _ _)]
    push_cast;ring
  have all : (∑ x,∑ y,quality x y)=((-e flip:ℤ):ℚ)*(Z:ℚ) := by
    rw [←(Mask.words k).sum_comp (fun x => ∑ y,quality x y)]
    simp only [←(Mask.words k).sum_comp (quality _)]
    change (∑ x : Wd k,∑ y : Wd k,quality (Mask.encode x) (Mask.encode y))=_
    simp only [localEq,Z,Int.cast_sum,mul_sum]
  have denominator : scale k=(2:ℚ)^(2*k) := by unfold scale;rw [Nat.mul_comm 2 k,pow_mul]
  change ((∑ x,∑ y,quality x y)/scale k)^2*2^J.card ≤ _
  rw [all,div_pow,mul_pow,flipSq,one_mul,denominator,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply cq.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [pow_succ]
  have hh : (0:ℚ) ≤ 2^(∑ i ∈ Cr,width i) := by positivity
  linarith
include h1 h2 h3 hCr in
theorem realize {R : ℕ} (hr : 0 < R) (F : Finset (Finset E)) (J : Fin R → Word k) (flip : Fin R → Bool)
    (H : Fin R → Finset E) (X Y : Fin R → Word k → Finset E)
    (own : ∀ u x,X u x ⊆ A ∧ Y u x ⊆ B)
    (law : ∀ u x y,H u ∪ X u x ∪ Y u y ∈ F ∧ (good (H u ∪ X u x ∪ Y u y) ↔ ((x ∩ y ∩ J u).card+(flip u).toNat) % 2=0))
    (balance : ∀ D ∈ F,F.card*(univ.filter (fun z : Fin R × (Word k × Word k) => H z.1 ∪ X z.1 z.2.1 ∪ Y z.1 z.2.2=D)).card=R*(2^k)^2)
    (powBound : 16^k*(∑ u,2^(k-(J u).card)) ≤ 11^k*R*2^k) :
    letI : ∀ Z : Prop,Decidable Z := Classical.propDecidable
    let h := (F.filter (fun D => out (v D (Fin.last N))=true ↔ good D)).card
    16^k*(2*h-F.card)^2 ≤ 2^((∑ i ∈ Cr,width i)+1)*11^k*F.card^2 := by
  classical
  let graph (u : Fin R) (x y : Word k) := H u ∪ X u x ∪ Y u y
  let reward (D : Finset E) := score (good D) (out (v D (Fin.last N)))
  apply countMoment univ (fun _ => avg R) (fun u => mean (graph u) reward) (fun u => (J u).card) _ _ _ _
    (fun _ _ => avgPos R) (unit hr) _ (moment hr J powBound)
  · rw [←marginal F graph hr (fun u x y => (law u x y).1) balance reward]
    exact (scoreSum F good (fun D => out (v D (Fin.last N)))).symm
  · intro u _
    exact fixed A B op region width leaf join v h1 h2 h3 Cr hCr out good (J u) (flip u) (H u) (X u) (Y u)
      (own u) (fun x y => (law u x y).2)
end Compute
end Package
end PEqualNP.Outside.L_lib_2956_aux

namespace PEqualNP.Outside.L_lib_2956_aux
abbrev Decomposition : Prop := (letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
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
  ∀ k d : ℕ, 0 < k → 2 ≤ d → 16384*d^5*k ≤ n →
  ∀ A B : Finset E, Disjoint A B → n*n ≤ d*A.card → n*n ≤ d*B.card →
    let W := Finset (Fin k)
    F.card = 2*((n-2).factorial)^2 ∧ 2*(F.filter good).card = F.card ∧
    ∃ R : ℕ, 0 < R ∧ ∃ (J : Fin R → W) (flip : Fin R → Bool)
      (H : Fin R → Finset E) (P Q : Fin R → W → Finset E),
      let graph := fun u x y => H u ∪ P u x ∪ Q u y
      (∀ u x, P u x ⊆ A ∧ Q u x ⊆ B ∧ Disjoint (H u) (P u x ∪ Q u x)) ∧
      (∀ u x y, graph u x y ∈ F ∧
        (good (graph u x y) ↔ ((x ∩ y ∩ J u).card + (flip u).toNat) % 2 = 0)) ∧
      (∀ D ∈ F, F.card*(Finset.univ.filter (fun z : Fin R × (W × W) =>
        graph z.1 z.2.1 z.2.2 = D)).card = R*(2^k)^2) ∧
      16^k*(∑ u : Fin R, 2^(k-(J u).card)) ≤ 11^k*R*2^k)
set_option maxHeartbeats 1600000 in
theorem fromDecomposition (restriction : Decomposition) : (letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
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
  ∀ k d : ℕ, 0 < k → 2 ≤ d → 16384*d^5*k ≤ n →
  ∀ A B : Finset E, Disjoint A B → n*n ≤ d*A.card → n*n ≤ d*B.card →
    ∀ N : ℕ, let G := Fin (N+1)
    ∀ (op : G → E ⊕ (G × G)) (region : Finset G) (width : G → ℕ)
      (leaf : G → Bool → ℕ) (join : G → ℕ → ℕ → ℕ) (out : ℕ → Bool)
      (v : Finset E → G → ℕ),
      (∀ j p q, op j = Sum.inr (p,q) → p.val < j.val ∧ q.val < j.val) →
      (∀ j e, op j = Sum.inl e → (e ∈ A → j ∈ region) ∧ (e ∈ B → j ∉ region)) →
      (∀ D j, v D j < 2^(width j) ∧ v D j = (op j).elim
        (fun e => leaf j (decide (e ∈ D))) (fun z => join j (v D z.1) (v D z.2))) →
      let cost := ∑ i ∈ Finset.univ.filter (fun i : G => ∃ j p q,
        op j = Sum.inr (p,q) ∧ (i=p ∨ i=q) ∧ (i ∈ region ↔ j ∉ region)), width i
      let h := (F.filter (fun D => out (v D (Fin.last N)) = true ↔ good D)).card
      16^k*(2*h-F.card)^2 ≤ 2^(cost+1)*11^k*F.card^2) := by
  intro m len n V E s l t r sl tr F good k d hk hd large A B dis sa sb N G op region width leaf join out v h1 h2 h3 cost h
  classical
  obtain ⟨_,_,R,hr,J,flip,H,X,Y,own,law,bal,moment⟩ := restriction m s l t r sl tr k d hk hd large A B dis sa sb
  let cross := Finset.univ.filter (fun i : G => ∃ j p q,op j=Sum.inr (p,q) ∧ (i=p ∨ i=q) ∧ (i∈region ↔ j∉region))
  letI : DecidableEq E := fun a b => Classical.propDecidable (a=b)
  have spec (i) : i∈cross ↔ ∃ j p q,op j=Sum.inr (p,q) ∧ (i=p ∨ i=q) ∧ (i∈region ↔ j∉region) := by simp [cross]
  have eqCost : cost=∑ i ∈ cross,width i := by
    unfold cost cross
    congr 1
    ext i
    simp
  rw [eqCost]
  apply Package.realize A B op region width leaf join v h1 h2 _ cross spec out good hr F J flip H X Y
    (fun u x => ⟨(own u x).1,(own u x).2.1⟩)
    (fun u x y => by
      convert law u x y using 1 <;> congr! 12 <;> apply Subsingleton.elim)
    (fun D hd => by
      have result := bal D hd
      convert result using 1 <;> congr! 10 <;> apply Subsingleton.elim) moment
  intro D j
  refine ⟨(h3 D j).1,?_⟩
  have val := (h3 D j).2
  cases hj : op j with
  | inl e => by_cases he : e ∈ D <;> simpa [hj,he] using val
  | inr pair => simpa [hj] using val
end PEqualNP.Outside.L_lib_2956_aux

theorem PEqualNP.Outside.L_lib_2956 : (letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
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
  ∀ k d : ℕ, 0 < k → 2 ≤ d → 16384*d^5*k ≤ n →
  ∀ A B : Finset E, Disjoint A B → n*n ≤ d*A.card → n*n ≤ d*B.card →
    ∀ N : ℕ, let G := Fin (N+1)
    ∀ (op : G → E ⊕ (G × G)) (region : Finset G) (width : G → ℕ)
      (leaf : G → Bool → ℕ) (join : G → ℕ → ℕ → ℕ) (out : ℕ → Bool)
      (v : Finset E → G → ℕ),
      (∀ j p q, op j = Sum.inr (p,q) → p.val < j.val ∧ q.val < j.val) →
      (∀ j e, op j = Sum.inl e → (e ∈ A → j ∈ region) ∧ (e ∈ B → j ∉ region)) →
      (∀ D j, v D j < 2^(width j) ∧ v D j = (op j).elim
        (fun e => leaf j (decide (e ∈ D))) (fun z => join j (v D z.1) (v D z.2))) →
      let cost := ∑ i ∈ Finset.univ.filter (fun i : G => ∃ j p q,
        op j = Sum.inr (p,q) ∧ (i=p ∨ i=q) ∧ (i ∈ region ↔ j ∉ region)), width i
      let h := (F.filter (fun D => out (v D (Fin.last N)) = true ↔ good D)).card
      16^k*(2*h-F.card)^2 ≤ 2^(cost+1)*11^k*F.card^2) := by
  exact PEqualNP.Outside.L_lib_2956_aux.fromDecomposition PEqualNP.Outside.L_lib_2956_aux.decomposition
