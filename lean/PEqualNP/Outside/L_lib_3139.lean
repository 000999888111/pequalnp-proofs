import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3139_aux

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

abbrev Label {ι α β : Type} (a : ι ↪ α) (b : ι ↪ β) := {f : α ≃ β // ∀ i, f (a i) = b i}

abbrev Row (m : ℕ) := Fin 2 × Fin (m+1)

def startRow (m : ℕ) : Fin 2 ↪ Row m := ⟨fun j => (j,0), fun _ _ h => congrArg Prod.fst h⟩
def endRow (m : ℕ) : Fin 2 ↪ Row m := ⟨fun j => (j,Fin.last m), fun _ _ h => congrArg Prod.fst h⟩

def terminals {n : ℕ} (s l : Fin n) (h : s ≠ l) : Fin 2 ↪ Fin n :=
  ⟨fun j => if j = 0 then s else l, by
    intro a b he
    fin_cases a <;> fin_cases b <;> simp_all⟩

abbrev Labels {m : ℕ} (s l t r : Fin (2*m+1+1)) (hsl : s ≠ l) (htr : t ≠ r) :=
  Bool × Label (startRow m) (terminals s l hsl) × Label (endRow m) (terminals t r htr)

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

theorem graph_walk_injective {m : ℕ} {s l t r : Fin (2*m+1+1)}
    (hsl : s ≠ l) (htr : t ≠ r) :
    Function.Injective (fun w : Labels s l t r hsl htr => graph (walk w)) := by
  intro w w' hg
  change graph (walk w) = graph (walk w') at hg
  obtain ⟨hc,hf⟩ := graph_spec _ (walk_sides w)
  have hf' := (graph_spec _ (walk_sides w')).2
  rw [← hg] at hf'
  exact walk_injective (traversal_unique _ _ _ hc hf hf'
    (fun j => by rw [walk_start,walk_start])).symm

def Good {n : ℕ} (s t : Fin n) (D : Finset (E n)) : Prop :=
  ∃ (c p : Fin 3) (left right : Fin n → Fin 3), c ≠ p ∧ left s ≠ p ∧ right t ≠ p ∧
    (∀ i, left i ≠ c ∧ right i ≠ c) ∧ ∀ e ∈ D, left e.1 ≠ right e.2

private theorem alternate : ∀ c p a b : Fin 3, c ≠ p → a ≠ c → b ≠ c → a ≠ b →
    (b = p ↔ a ≠ p) := by decide

theorem bad_walk {m : ℕ} {s l t r : Fin (2*m+1+1)} {hsl : s ≠ l} {htr : t ≠ r}
    (w : Labels s l t r hsl htr) (h : w.1 = false) : ¬ Good s t (graph (walk w)) := by
  let f := walk w
  have hs : f (0,0) = Sum.inl s := walk_start w 0
  have hf := (graph_spec f (walk_sides w)).2
  rintro ⟨c,p,L,R,cp,hL,hR,hn,he⟩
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

def residueBank {m q : ℕ} (hq : 0 < q) (R : Row m ≃ Fin (2*m+1+1))
    (e : E (2*m+1+1)) : Fin q :=
  ⟨(R.symm e.2).2.val % q, Nat.mod_lt _ hq⟩

theorem residueBank_balance {m q : ℕ} (hq : 0 < q) (room : q ≤ m+1)
    (R : Row m ≃ Fin (2*m+1+1)) (b : Fin q) :
    let n := 2*m+1+1
    n*n ≤ 2*q*(univ.filter (fun e : E n => residueBank hq R e = b)).card := by
  classical
  intro n
  let h := (m+1)/q
  let fiber := (univ : Finset (E n)).filter fun e => residueBank hq R e = b
  let time (j : Fin h) : Fin (m+1) := ⟨j.val*q + b.val, by
    have hmul : (j.val+1)*q ≤ h*q := Nat.mul_le_mul_right q (Nat.succ_le_iff.mpr j.isLt)
    calc
      j.val*q + b.val < j.val*q + q := Nat.add_lt_add_left b.isLt _
      _ = (j.val+1)*q := by ring
      _ ≤ h*q := hmul
      _ ≤ m+1 := Nat.div_mul_le_self _ _⟩
  have time_inj : Function.Injective time := by
    intro i j he
    have eq := Nat.add_right_cancel (congrArg Fin.val he)
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hq eq)
  let encode (x : Fin n × (Fin 2 × Fin h)) : ↥fiber :=
    ⟨(x.1, R (x.2.1,time x.2.2)), by
      refine mem_filter.mpr ⟨mem_univ _, Fin.ext ?_⟩
      change (R.symm (R (x.2.1,time x.2.2))).2.val % q = b.val
      rw [R.symm_apply_apply]
      simp [time, Nat.add_mod, Nat.mod_eq_of_lt b.isLt]⟩
  have injective : Function.Injective encode := by
    intro x y e
    have he := congrArg Subtype.val e
    have labels := R.injective (congrArg Prod.snd he)
    exact Prod.ext (congrArg (fun w : E n => w.1) he)
      (Prod.ext (congrArg (fun w : Row m => w.1) labels) (time_inj (congrArg Prod.snd labels)))
  have hcard : n*(2*h) ≤ fiber.card := by
    simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] using
      Fintype.card_le_of_injective encode injective
  have hpos : 1 ≤ h := by
    apply (Nat.le_div_iff_mul_le hq).mpr
    simpa using room
  have division : (m+1) % q + q*h = m+1 := Nat.mod_add_div _ _
  have large : m+1 ≤ 2*q*h := by
    have hq_le : q ≤ q*h := by simpa using Nat.mul_le_mul_left q hpos
    nlinarith only [division, hq_le, (Nat.mod_lt (m+1) hq).le]
  have enough : n ≤ (2*q)*(2*h) := by
    calc
      n = 2*(m+1) := by dsimp [n]; ring
      _ ≤ 2*(2*q*h) := Nat.mul_le_mul_left 2 large
      _ = _ := by ring
  calc
    n*n ≤ n*((2*q)*(2*h)) := Nat.mul_le_mul_left n enough
    _ = (2*q)*(n*(2*h)) := by ring
    _ ≤ 2*q*fiber.card := Nat.mul_le_mul_left _ hcard

theorem rowCard (m : ℕ) :
    Fintype.card (Row m) = Fintype.card (Fin (2*m+1+1)) := by
  simp [Row, Fintype.card_prod]
  omega

noncomputable def pinnedLabel {ι α β : Type} [Finite ι] [Fintype α] [Fintype β]
    (a : ι ↪ α) (b : ι ↪ β) (hc : Fintype.card α = Fintype.card β) : Label a b := by
  classical
  let e := Fintype.equivOfCardEq hc
  have extend := Equiv.Perm.exists_extending_pair (fun i => e (a i)) b
    (e.injective.comp a.injective) b.injective
  exact ⟨e.trans (Classical.choose extend), Classical.choose_spec extend⟩

abbrev Symbol := Fin 4 → Bool

def rowBit {m q : ℕ} (hq : 0 < q) (x : Fin q → Symbol) (a : Fin (m+1)) : Bool :=
  if h : a.val / q < 4 ∧ a.val < m then
    x ⟨a.val % q, Nat.mod_lt _ hq⟩ ⟨a.val / q, h.1⟩
  else false

def switchRows {m q : ℕ} (hq : 0 < q) (x : Fin q → Symbol) : Equiv.Perm (Row m) where
  toFun z := (turn (rowBit hq x z.2) z.1,z.2)
  invFun z := (turn (rowBit hq x z.2) z.1,z.2)
  left_inv z := Prod.ext (turn_twice _ z.1) rfl
  right_inv z := Prod.ext (turn_twice _ z.1) rfl

def rightLabel {m q : ℕ} {t r : Fin (2*m+1+1)} {htr : t ≠ r}
    (hq : 0 < q) (R : Label (endRow m) (terminals t r htr)) (x : Fin q → Symbol) :
    Label (endRow m) (terminals t r htr) :=
  ⟨(switchRows hq x).trans R.1, fun j => by
    change R.1 (turn (rowBit hq x (Fin.last m)) j,Fin.last m) = _
    have hb : rowBit hq x (Fin.last m) = false := by simp [rowBit]
    rw [hb]
    exact R.2 j⟩

def bankLabels {m q : ℕ} {s l t r : Fin (2*m+1+1)} {hsl : s ≠ l} {htr : t ≠ r}
    (hq : 0 < q) (L : Label (startRow m) (terminals s l hsl))
    (R : Label (endRow m) (terminals t r htr)) (x : Fin q → Symbol) :
    Labels s l t r hsl htr :=
  (false,L,rightLabel hq R x)

def bankGraph {m q : ℕ} {s l t r : Fin (2*m+1+1)} {hsl : s ≠ l} {htr : t ≠ r}
    (hq : 0 < q) (L : Label (startRow m) (terminals s l hsl))
    (R : Label (endRow m) (terminals t r htr)) (x : Fin q → Symbol) :=
  graph (walk (bankLabels hq L R x))

private theorem digitTime_lt {q : ℕ} (b : Fin q) (k : Fin 4) :
    k.val*q + b.val < 4*q :=
  calc
    k.val*q + b.val < (k.val+1)*q := by rw [Nat.add_mul]; omega
    _ ≤ 4*q := Nat.mul_le_mul_right q (by omega)

def digitTime {m q : ℕ} (hm : 4*q ≤ m) (b : Fin q) (k : Fin 4) : Fin (m+1) :=
  ⟨k.val*q + b.val, by have := digitTime_lt b k; omega⟩

private theorem read_digit {m q : ℕ} (hq : 0 < q) (hm : 4*q ≤ m)
    (x : Fin q → Symbol) (b : Fin q) (k : Fin 4) :
    rowBit hq x (digitTime hm b k) = x b k := by
  let a := digitTime hm b k
  have hd : a.val / q = k.val := by
    change (k.val*q + b.val) / q = k.val
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt b.isLt, Nat.zero_add]
  have hr : a.val % q = b.val := by
    change (k.val*q + b.val) % q = b.val
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.isLt]
  have ha : a.val / q < 4 ∧ a.val < m :=
    ⟨by rw [hd]; exact k.isLt, lt_of_lt_of_le (digitTime_lt b k) hm⟩
  change rowBit hq x a = _
  rw [rowBit, dite_eq_left ha]
  exact congrArg₂ x (Fin.ext hr) (Fin.ext hd)

private theorem bankGraph_inj {m q : ℕ} {s l t r : Fin (2*m+1+1)}
    {hsl : s ≠ l} {htr : t ≠ r}
    (hq : 0 < q) (hm : 4*q ≤ m) (L : Label (startRow m) (terminals s l hsl))
    (R : Label (endRow m) (terminals t r htr)) :
    Function.Injective (bankGraph hq L R) := by
  intro x y he
  have hl := graph_walk_injective hsl htr he
  funext b k
  let a := digitTime hm b k
  have er := congrArg (fun w : Labels s l t r hsl htr => w.2.2.1 (0,a)) hl
  change R.1 (turn (rowBit hq x a) 0,a) = R.1 (turn (rowBit hq y a) 0,a) at er
  have ht := turn_inj (congrArg Prod.fst (R.1.injective er))
  change rowBit hq x (digitTime hm b k) = rowBit hq y (digitTime hm b k) at ht
  simpa only [read_digit] using ht

private def stepTime {m : ℕ} (z : Step (2*m+1)) : Fin (m+1) :=
  ⟨z.2.val / 2, by have := z.2.isLt; omega⟩

private theorem bankGraph_step {m q : ℕ} {s l t r : Fin (2*m+1+1)}
    {hsl : s ≠ l} {htr : t ≠ r}
    (hq : 0 < q) (L : Label (startRow m) (terminals s l hsl))
    (R : Label (endRow m) (terminals t r htr)) (x : Fin q → Symbol)
    (z : Step (2*m+1)) :
    stepEdge (walk (bankLabels hq L R x)) z =
      (L.1 (z.1,⟨(z.2.val+1)/2,by have := z.2.isLt; omega⟩),
       R.1 (turn (rowBit hq x (stepTime z)) z.1,stepTime z)) := by
  let a := stepTime z
  let b : Fin (m+1) := ⟨(z.2.val+1)/2,by have := z.2.isLt; omega⟩
  let w := bankLabels hq L R x
  have wl : walk w (splitPos m (.inl (z.1,b))) = .inl (L.1 (z.1,b)) :=
    walk_left w _
  have wr : walk w (splitPos m (.inr (z.1,a))) =
      .inr (R.1 (turn (rowBit hq x a) z.1,a)) :=
    walk_right w _ _
  change stepEdge (walk w) z = _
  by_cases he : z.2.val % 2 = 0
  · have h1 : before z = splitPos m (.inl (z.1,b)) := by
      refine Prod.ext rfl (Fin.ext ?_)
      change z.2.val = 2*((z.2.val+1)/2)
      omega
    have h2 : after z = splitPos m (.inr (z.1,a)) := by
      refine Prod.ext rfl (Fin.ext ?_)
      change z.2.val+1 = 2*(z.2.val/2)+1
      omega
    simp [stepEdge,h1,h2,wl,wr,value,a,b]
  · have h1 : before z = splitPos m (.inr (z.1,a)) := by
      refine Prod.ext rfl (Fin.ext ?_)
      change z.2.val = 2*(z.2.val/2)+1
      omega
    have h2 : after z = splitPos m (.inl (z.1,b)) := by
      refine Prod.ext rfl (Fin.ext ?_)
      change z.2.val+1 = 2*((z.2.val+1)/2)
      omega
    simp [stepEdge,h1,h2,wl,wr,value,a,b]

private theorem bank_of_step {m q : ℕ} {s l t r : Fin (2*m+1+1)}
    {hsl : s ≠ l} {htr : t ≠ r}
    (hq : 0 < q) (L : Label (startRow m) (terminals s l hsl))
    (R : Label (endRow m) (terminals t r htr)) (x : Fin q → Symbol)
    (z : Step (2*m+1)) :
    residueBank hq R.1 (stepEdge (walk (bankLabels hq L R x)) z) =
      ⟨(stepTime z).val % q, Nat.mod_lt _ hq⟩ := by
  rw [bankGraph_step]
  apply Fin.ext
  simp [residueBank]

private theorem rowBit_congr {m q : ℕ} (hq : 0 < q) (x y : Fin q → Symbol) (a : Fin (m+1))
    (h : x ⟨a.val % q, Nat.mod_lt _ hq⟩ = y ⟨a.val % q, Nat.mod_lt _ hq⟩) :
    rowBit hq x a = rowBit hq y a := by
  unfold rowBit
  split
  · rw [h]
  · rfl

private theorem bank_mask_congr {m q : ℕ} {s l t r : Fin (2*m+1+1)}
    {hsl : s ≠ l} {htr : t ≠ r}
    (hq : 0 < q) (L : Label (startRow m) (terminals s l hsl))
    (R : Label (endRow m) (terminals t r htr)) (b : Fin q)
    (x y : Fin q → Symbol) (hb : x b = y b) :
    (bankGraph hq L R x).filter (fun e => residueBank hq R.1 e = b) =
      (bankGraph hq L R y).filter (fun e => residueBank hq R.1 e = b) := by
  have transfer (x y : Fin q → Symbol) (hb : x b = y b) :
      (bankGraph hq L R x).filter (fun e => residueBank hq R.1 e = b) ⊆
        (bankGraph hq L R y).filter (fun e => residueBank hq R.1 e = b) := by
    intro e he
    obtain ⟨hm,hbank⟩ := mem_filter.mp he
    obtain ⟨z,_,rfl⟩ := mem_image.mp hm
    have hi := (bank_of_step hq L R x z).symm.trans hbank
    have hs := rowBit_congr hq x y (stepTime z) (by rw [hi]; exact hb)
    have hedge : stepEdge (walk (bankLabels hq L R x)) z =
        stepEdge (walk (bankLabels hq L R y)) z := by
      rw [bankGraph_step,bankGraph_step,hs]
    apply mem_filter.mpr
    refine ⟨?_,hbank⟩
    rw [hedge]
    exact mem_image_of_mem _ (mem_univ z)
  exact Subset.antisymm (transfer x y hb) (transfer y x hb.symm)

def bankFamily {m q : ℕ} {s l t r : Fin (2*m+1+1)} {hsl : s ≠ l} {htr : t ≠ r}
    (hq : 0 < q) (L : Label (startRow m) (terminals s l hsl))
    (R : Label (endRow m) (terminals t r htr)) : Finset (Finset (E (2*m+1+1))) :=
  univ.image (bankGraph hq L R)

theorem bankFamily_paths {m q : ℕ} {s l t r : Fin (2*m+1+1)}
    {hsl : s ≠ l} {htr : t ≠ r}
    (hq : 0 < q) (L : Label (startRow m) (terminals s l hsl))
    (R : Label (endRow m) (terminals t r htr)) {D : Finset (E (2*m+1+1))}
    (hD : D ∈ bankFamily hq L R) : PairPaths s l t r D := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp hD
  exact graph_pair (bankLabels hq L R x)

theorem bankFamily_bad {m q : ℕ} {s l t r : Fin (2*m+1+1)}
    {hsl : s ≠ l} {htr : t ≠ r}
    (hq : 0 < q) (L : Label (startRow m) (terminals s l hsl))
    (R : Label (endRow m) (terminals t r htr)) {D : Finset (E (2*m+1+1))}
    (hD : D ∈ bankFamily hq L R) : ¬ Good s t D := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp hD
  exact bad_walk (bankLabels hq L R x) rfl

theorem bankFamily_card {m q : ℕ} {s l t r : Fin (2*m+1+1)}
    {hsl : s ≠ l} {htr : t ≠ r}
    (hq : 0 < q) (hm : 4*q ≤ m) (L : Label (startRow m) (terminals s l hsl))
    (R : Label (endRow m) (terminals t r htr)) : (bankFamily hq L R).card = 16^q := by
  rw [bankFamily,card_image_of_injective _ (bankGraph_inj hq hm L R),card_univ]
  norm_num [Fintype.card_fun,Symbol]

private def singleSymbol {q : ℕ} (b : Fin q) (w : Symbol) (k : Fin q) : Symbol :=
  if k = b then w else fun _ => false

theorem bankFamily_mask_card {m q : ℕ} {s l t r : Fin (2*m+1+1)}
    {hsl : s ≠ l} {htr : t ≠ r}
    (hq : 0 < q) (hm : 4*q ≤ m) (L : Label (startRow m) (terminals s l hsl))
    (R : Label (endRow m) (terminals t r htr)) (b : Fin q) :
    ((bankFamily hq L R).image (fun D => D.filter (fun e => residueBank hq R.1 e = b))).card = 16 := by
  let mask (c : Fin q) (D : Finset (E (2*m+1+1))) :=
    D.filter (fun e => residueBank hq R.1 e = c)
  let localImage (w : Symbol) := mask b (bankGraph hq L R (singleSymbol b w))
  have he : (bankFamily hq L R).image (mask b) = univ.image localImage := by
    ext D
    constructor
    · intro hD
      obtain ⟨D',hD',rfl⟩ := mem_image.mp hD
      obtain ⟨x,_,rfl⟩ := mem_image.mp hD'
      refine mem_image.mpr ⟨x b,mem_univ _,?_⟩
      exact bank_mask_congr hq L R b _ _ (by simp [singleSymbol])
    · intro hD
      obtain ⟨w,_,rfl⟩ := mem_image.mp hD
      exact mem_image.mpr ⟨_,mem_image_of_mem _ (mem_univ (singleSymbol b w)),rfl⟩
  have hi : Function.Injective localImage := by
    intro w w' hw
    let x := singleSymbol b w
    let y := singleSymbol b w'
    have hall (c : Fin q) : mask c (bankGraph hq L R x) = mask c (bankGraph hq L R y) := by
      by_cases hc : c = b
      · subst c
        exact hw
      · exact bank_mask_congr hq L R c _ _ (by simp [x,y,singleSymbol,hc])
    have hg : bankGraph hq L R x = bankGraph hq L R y := by
      ext e
      have h := congrArg (fun D : Finset (E (2*m+1+1)) => e ∈ D) (hall (residueBank hq R.1 e))
      simpa [mask,mem_filter] using Iff.of_eq h
    have hs := congrFun (bankGraph_inj hq hm L R hg) b
    simpa [x,y,singleSymbol] using hs
  change ((bankFamily hq L R).image (mask b)).card = 16
  rw [he,card_image_of_injective _ hi,card_univ]
  norm_num [Symbol,Fintype.card_fun]

end PEqualNP.Outside.L_lib_3139_aux

open Finset PEqualNP.Outside.L_lib_3139_aux

theorem PEqualNP.Outside.L_lib_3139 : (letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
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
  ∀ q : ℕ, 64 ≤ q → 48*q+8 ≤ n →
    let B := Fin q
    ∃ (bank : E → B) (H : Finset (Finset E)),
      (∀ name, n*n ≤ 2*q*(Finset.univ.filter (fun z : E => bank z = name)).card) ∧
      H ⊆ F ∧ H.card = 16^q ∧
      let localMask := fun (name : B) (D : Finset E) => D.filter (fun z => bank z = name)
      (∀ name, (H.image (localMask name)).card = 16) ∧
      let circuit := fun (nodes d : ℕ) (C : Finset E → ℕ) =>
        let Q := Fin nodes
        ∃ (op : Q → B ⊕ (Bool × (Q × Q))) (out : Q)
          (scope ctx : Q → Finset B)
          (leaf : Q → Finset E → Bool) (value : Q → Finset E → ℕ),
          (∀ i b, op i = Sum.inl b → scope i = {b}) ∧
          (∀ i add j k, op i = Sum.inr (add,(j,k)) →
            j.val < i.val ∧ k.val < i.val ∧ scope i = scope j ∪ scope k ∧
            (if add then ctx i ⊆ ctx j ∧ ctx i ⊆ ctx k else
              if (scope k).card ≤ (scope j).card then ctx i ∪ scope k ⊆ ctx j
              else ctx i ∪ scope j ⊆ ctx k)) ∧
          (∀ i, (scope i ∩ ctx i).card ≤ d) ∧
          (∀ i, ∀ x ∈ H, value i x = (op i).elim
            (fun b => if leaf i (localMask b x) then 1 else 0)
            (fun z => if z.1 then value z.2.1 x + value z.2.2 x
              else value z.2.1 x * value z.2.2 x)) ∧
          ∀ x ∈ H, C x = value out x
      circuit (26*q+2) q (fun D => if good D then 1 else 0) ∧
      ∀ nodes d seeds : ℕ, 0 < seeds → ∀ C : Fin seeds → Finset E → ℕ,
        (∀ u, circuit nodes d (C u)) →
        let Q0 := 2*nodes+1
        let total : ℝ := ((seeds*H.card : ℕ) : ℝ)
        let tp : ℝ := ((∑ u : Fin seeds, (H.filter (fun D => good D ∧ 0 < C u D)).card : ℕ) : ℝ)/total
        let fp : ℝ := ((∑ u : Fin seeds, ∑ D ∈ H,
          if good D then 0 else min Q0 (C u D) : ℕ) : ℝ)/total
        (2:ℝ)^(q/32+1) * (max 0 (tp-fp))^2 ≤
          ((Q0 * 16^d : ℕ) : ℝ) * (tp+fp)) := by
  classical
  intro m
  dsimp only
  intro s l t r hsl htr q hq hn
  have qpos : 0 < q := by omega
  have room : q ≤ m+1 := by omega
  have digitRoom : 4*q ≤ m := by omega
  let L := pinnedLabel (startRow m) (terminals s l hsl) (rowCard m)
  let R := pinnedLabel (endRow m) (terminals t r htr) (rowCard m)
  let H := bankFamily qpos L R
  have bad (D) (hD : D ∈ H) : ¬ Good s t D := bankFamily_bad qpos L R hD
  refine ⟨residueBank qpos R.1,H,?_,?_,bankFamily_card qpos digitRoom L R,?_,?_,?_⟩
  · intro b
    convert residueBank_balance qpos room R.1 b using 4
  · intro D hD
    obtain ⟨hc,f,h0,h1,ht,hf⟩ := bankFamily_paths qpos L R hD
    exact (@mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr
      ⟨mem_univ _,hc,f,h0,h1,ht,fun j i => hf (j,i)⟩
  · intro b
    convert bankFamily_mask_card qpos digitRoom L R b using 3
    funext D
    exact @filter_congr_decidable _ D _ _ _
  · let b : Fin q := ⟨0,qpos⟩
    refine ⟨fun _ => Sum.inl b,⟨0,by omega⟩,fun _ => {b},fun _ => ∅,fun _ _ => false,
      fun _ _ => 0,?_,?_,?_,?_,?_⟩
    · intro i b' h
      have eq := Sum.inl.inj h
      rw [eq]
    · intro i add j k h
      cases h
    · simp
    · simp
    · intro D hD
      exact ite_eq_right (bad D hD)
  · intro nodes d seeds hseeds C _
    let goodD := Good s t
    let positives (u : Fin seeds) :=
      @filter _ (fun D => goodD D ∧ 0 < C u D) (fun _ => Classical.propDecidable _) H
    have ht (u : Fin seeds) : (positives u).card = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro D hD
      have hd := (@mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hD
      exact bad D hd.1 hd.2.1
    have htp : (∑ u : Fin seeds, (positives u).card) = 0 :=
      sum_eq_zero fun u _ => ht u
    let cap := 2*nodes+1
    let total : ℝ := ((seeds*H.card : ℕ) : ℝ)
    let fp : ℝ := ((∑ u : Fin seeds, ∑ D ∈ H,
      if goodD D then 0 else min cap (C u D) : ℕ) : ℝ)/total
    have hfp : 0 ≤ fp := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    change (2:ℝ)^(q/32+1) * (max 0 (((∑ u : Fin seeds, (positives u).card : ℕ) : ℝ)/total-fp))^2 ≤
      ((cap * 16^d : ℕ) : ℝ) * (((∑ u : Fin seeds, (positives u).card : ℕ) : ℝ)/total+fp)
    rw [htp]
    simp only [Nat.cast_zero,zero_div,zero_sub,max_eq_left (neg_nonpos.mpr hfp),zero_pow
      (by decide : (2:ℕ) ≠ 0),mul_zero,zero_add]
    exact mul_nonneg (Nat.cast_nonneg _) hfp
