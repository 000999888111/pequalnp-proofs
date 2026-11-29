import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2993_aux

open BigOperators

abbrev V (L : Nat) := Fin (L+1)
abbrev Pos (L : Nat) := Fin 2 × Fin (L+1)
abbrev Gap (L : Nat) := Fin 2 × Fin L
abbrev Site (L : Nat) := V L ⊕ V L
abbrev Edge (L : Nat) := V L × V L
abbrev C := Fin 3

def kind {L : Nat} : Site L → Nat := Sum.elim (fun _ => 0) (fun _ => 1)

def label {L : Nat} : Site L → V L := Sum.elim id id

def link {L : Nat} (a b : Site L) (e : Edge L) : Prop :=
  (a = .inl e.1 ∧ b = .inr e.2) ∨ (a = .inr e.2 ∧ b = .inl e.1)

theorem link_edges {L : Nat} {a b : Site L} {e d : Edge L}
    (h : link a b e) (j : link a b d) : e = d := by
  rcases e with ⟨u,v⟩
  rcases d with ⟨x,y⟩
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simpa [link, Prod.mk.injEq, and_comm] using j

theorem link_ends {L : Nat} {a b p q : Site L} {e : Edge L}
    (h : link a b e) (j : link p q e) : (a = p ∧ b = q) ∨ (a = q ∧ b = p) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases j with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp

def parity {L : Nat} (f : Pos L → Site L) : Prop :=
  ∀ j i, kind (f (j,i)) = i.val % 2

def eAt {L : Nat} (f : Pos L → Site L) (a : Gap L) : Edge L :=
  let x := label (f (a.1,a.2.castSucc))
  let y := label (f (a.1,a.2.succ))
  if a.2.val % 2 = 0 then (x,y) else (y,x)

def edges {L : Nat} (f : Pos L → Site L) : Finset (Edge L) :=
  Finset.univ.image (eAt f)

theorem own_link {L : Nat} {f : Pos L → Site L} (h : parity f) (j : Fin 2) (i : Fin L) :
    link (f (j,i.castSucc)) (f (j,i.succ)) (eAt f (j,i)) := by
  have hc := h j i.castSucc
  have hs := h j i.succ
  change kind (f (j,i.castSucc)) = i.val % 2 at hc
  change kind (f (j,i.succ)) = (i.val+1) % 2 at hs
  cases a : f (j,i.castSucc) <;> cases b : f (j,i.succ) <;>
    simp only [a, b, kind, Sum.elim_inl, Sum.elim_inr] at hc hs <;>
    simp [eAt, link, label, a, b, ← hc] <;> omega

theorem edge_inj {L : Nat} {f : Pos L → Site L} (hf : Function.Injective f) (hp : parity f) :
    Function.Injective (eAt f) := by
  rintro ⟨j,i⟩ ⟨k,a⟩ eq
  rcases link_ends (own_link hp j i) (eq ▸ own_link hp k a) with h | h
  · have one := Prod.mk.inj (hf h.1)
    have eq : i = a := Fin.ext (congrArg (fun z : Fin (L+1) => z.val) one.2)
    exact Prod.ext one.1 eq
  · have one := congrArg (fun z : Pos L => z.2.val) (hf h.1)
    have two := congrArg (fun z : Pos L => z.2.val) (hf h.2)
    change i.val = a.val+1 at one
    change i.val+1 = a.val at two
    omega

theorem path_card {L : Nat} {f : Pos L → Site L} (hf : Function.Injective f) (hp : parity f) :
    (edges f).card = 2*L := by
  simp [edges, Finset.card_image_of_injective _ (edge_inj hf hp), Fintype.card_prod]

def terminals {L : Nat} (s l t r : V L) (f : Pos L → Site L) : Prop :=
  f (0,0) = .inl s ∧ f (1,0) = .inl l ∧
    ((f (0,Fin.last L) = .inr t ∧ f (1,Fin.last L) = .inr r) ∨
      (f (0,Fin.last L) = .inr r ∧ f (1,Fin.last L) = .inr t))

noncomputable def family {L : Nat} (s l t r : V L) : Finset (Finset (Edge L)) := by
  classical
  exact Finset.univ.filter (fun D : Finset (Edge L) =>
    D.card = 2*L ∧ ∃ f : Pos L ≃ Site L, terminals s l t r f ∧
      ∀ (j : Fin 2) (i : Fin L), ∃ e ∈ D, link (f (j,i.castSucc)) (f (j,i.succ)) e)

theorem start_kind {L : Nat} {s l t r : V L} {f : Pos L → Site L}
    (h : terminals s l t r f) (j : Fin 2) : kind (f (j,0)) = 0 := by
  fin_cases j
  · exact congrArg kind h.1
  · exact congrArg kind h.2.1

theorem parity_of_fit {L : Nat} {s l t r : V L} {f : Pos L → Site L}
    (h : terminals s l t r f) {D : Finset (Edge L)}
    (paths : ∀ (j : Fin 2) (i : Fin L), ∃ e ∈ D, link (f (j,i.castSucc)) (f (j,i.succ)) e) :
    parity f := by
  intro j i
  induction i using Fin.induction with
  | zero => exact start_kind h j
  | succ i ih =>
    obtain ⟨e, _, hh⟩ := paths j i
    change kind (f (j,i.castSucc)) = i.val % 2 at ih
    change kind (f (j,i.succ)) = (i.val+1) % 2
    rcases hh with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> rw [ha] at ih <;> rw [hb] <;>
      simp only [kind, Sum.elim_inl, Sum.elim_inr] at * <;> omega

theorem family_route {L : Nat} {s l t r : V L} {D : Finset (Edge L)}
    (h : D ∈ family s l t r) :
    ∃ f : Pos L ≃ Site L, terminals s l t r f ∧ parity f ∧ D = edges f := by
  classical
  obtain ⟨hcard, f, ends, paths⟩ := (Finset.mem_filter.mp h).2
  have p := parity_of_fit ends paths
  have sub : edges f ⊆ D := by
    intro e he
    obtain ⟨⟨j,i⟩, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨d, hd, linkd⟩ := paths j i
    exact (link_edges (own_link p j i) linkd).symm ▸ hd
  exact ⟨f, ends, p, (Finset.eq_of_subset_of_card_le sub (by rw [hcard, path_card f.injective p])).symm⟩

theorem route_family {L : Nat} {s l t r : V L} {f : Pos L ≃ Site L}
    (h : terminals s l t r f) (p : parity f) : edges f ∈ family s l t r := by
  classical
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, path_card f.injective p, f, h, fun j i => ?_⟩
  exact ⟨eAt f (j,i), Finset.mem_image.mpr ⟨(j,i), Finset.mem_univ _, rfl⟩, own_link p j i⟩

theorem neighbor {L : Nat} {f : Pos L ≃ Site L} (p : parity f)
    {j : Fin 2} {i : Fin (L+1)} {v : Site L} {e : Edge L}
    (he : e ∈ edges f) (h : link (f (j,i)) v e) :
    ∃ k : Fin L, (i = k.castSucc ∧ v = f (j,k.succ)) ∨
      (i = k.succ ∧ v = f (j,k.castSucc)) := by
  obtain ⟨⟨j', k⟩, _, rfl⟩ := Finset.mem_image.mp he
  rcases link_ends h (own_link p j' k) with hh | hh
  · have ep := Prod.mk.inj (f.injective hh.1)
    exact ⟨k, Or.inl ⟨ep.2, by simpa [ep.1] using hh.2⟩⟩
  · have ep := Prod.mk.inj (f.injective hh.1)
    exact ⟨k, Or.inr ⟨ep.2, by simpa [ep.1] using hh.2⟩⟩

theorem route_unique {L : Nat} {s l t r : V L} {f g : Pos L ≃ Site L}
    (hf : terminals s l t r f) (hg : terminals s l t r g) (pf : parity f) (pg : parity g)
    (eq : edges f = edges g) : f = g := by
  apply Equiv.ext
  rintro ⟨j,i⟩
  have all : ∀ k : Nat, ∀ b : k ≤ L, f (j,⟨k,by omega⟩) = g (j,⟨k,by omega⟩) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      cases k with
      | zero =>
        fin_cases j
        · exact hf.1.trans hg.1.symm
        · exact hf.2.1.trans hg.2.1.symm
      | succ k =>
        let u : Fin L := ⟨k, by omega⟩
        have current : f (j,u.castSucc) = g (j,u.castSucc) := ih k (by omega) (by omega)
        have hmem : eAt g (j,u) ∈ edges f := by
          rw [eq]
          exact Finset.mem_image.mpr ⟨(j,u), Finset.mem_univ _, rfl⟩
        have hlink := own_link pg j u
        rw [← current] at hlink
        obtain ⟨a, ha | ha⟩ := neighbor pf hmem hlink
        · have ea : a = u := Fin.ext (congrArg Fin.val ha.1).symm
          exact (ea ▸ ha.2).symm
        · have v : a.val+1 = k := (congrArg Fin.val ha.1).symm
          have prev : f (j,a.castSucc) = g (j,a.castSucc) := ih a.val (by omega) (by omega)
          have ec : u.succ = a.castSucc := (Prod.mk.inj (g.injective (ha.2.trans prev))).2
          have ec' : k+1 = a.val := congrArg Fin.val ec
          omega
  exact all i.val (by have := i.isLt; omega)

theorem two_left {L : Nat} {f : Pos L → Site L} (p : parity f) {j : Fin 2} {i : Fin (L+1)}
    (even : i.val % 2 = 0) : f (j,i) = .inl (label (f (j,i))) := by
  have h := p j i
  rw [even] at h
  cases eq : f (j,i) <;> simp [eq, kind, label] at *

theorem two_right {L : Nat} {f : Pos L → Site L} (p : parity f) {j : Fin 2} {i : Fin (L+1)}
    (odd : i.val % 2 = 1) : f (j,i) = .inr (label (f (j,i))) := by
  have h := p j i
  rw [odd] at h
  cases eq : f (j,i) <;> simp [eq, kind, label] at *

def slot {L : Nat} (odd : L % 2 = 1) (p : Pos L) : V L :=
  ⟨2*(p.2.val / 2) + p.1.val, by have := p.2.isLt; have := p.1.isLt; omega⟩

def layout {L : Nat} (odd : L % 2 = 1) (p : Pos L) : Site L :=
  if p.2.val % 2 = 0 then .inl (slot odd p) else .inr (slot odd p)

theorem layout_parity {L : Nat} (odd : L % 2 = 1) : parity (layout odd) := by
  intro j i
  by_cases he : i.val % 2 = 0
  · simp [layout, he, kind]
  · have ho : i.val % 2 = 1 := by omega
    simp [layout, kind, ho]

theorem layout_inj {L : Nat} (odd : L % 2 = 1) : Function.Injective (layout odd) := by
  intro p q eq
  have par : p.2.val % 2 = q.2.val % 2 := by
    rw [← layout_parity odd p.1 p.2, ← layout_parity odd q.1 q.2]
    exact congrArg kind eq
  have labs (p : Pos L) : label (layout odd p) = slot odd p := by
    unfold layout
    split <;> rfl
  have h := congrArg label eq
  rw [labs, labs] at h
  have hv := congrArg Fin.val h
  change 2*(p.2.val/2) + p.1.val = 2*(q.2.val/2) + q.1.val at hv
  have p1 := p.1.isLt
  have q1 := q.1.isLt
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem perm_two {A : Type} [DecidableEq A] {a b s l : A}
    (ab : a ≠ b) (sl : s ≠ l) : ∃ p : Equiv.Perm A, p a = s ∧ p b = l := by
  let e := Equiv.swap a s
  have ea : e a = s := Equiv.swap_apply_left a s
  have eb : e b ≠ s := fun h => ab (e.injective (ea.trans h.symm))
  refine ⟨e.trans (Equiv.swap (e b) l), ?_, ?_⟩
  · change Equiv.swap (e b) l (e a) = s
    rw [ea, Equiv.swap_apply_of_ne_of_ne eb.symm sl]
  · exact Equiv.swap_apply_left (e b) l

theorem layout_pinned {L : Nat} (odd : L % 2 = 1) {s l t r : V L}
    (sl : s ≠ l) (tr : t ≠ r) :
    ∃ f : Pos L ≃ Site L, parity f ∧ f (0,0) = .inl s ∧ f (1,0) = .inl l ∧
      f (0,Fin.last L) = .inr t ∧ f (1,Fin.last L) = .inr r := by
  have hij := layout_inj odd
  have s01 : slot odd (0,0) ≠ slot odd (1,0) := by
    intro eq
    have h := congrArg Fin.val eq
    simp [slot] at h
  have t01 : slot odd (0,Fin.last L) ≠ slot odd (1,Fin.last L) := by
    intro eq
    have h := congrArg Fin.val eq
    simp [slot, Fin.last] at h
  obtain ⟨a, a0, a1⟩ := perm_two s01 sl
  obtain ⟨b, b0, b1⟩ := perm_two t01 tr
  have onto : Function.Surjective (layout odd) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hij, by
      simp [Fintype.card_prod, Fintype.card_sum, Nat.two_mul]⟩ |>.2
  let f := (Equiv.ofBijective _ ⟨hij, onto⟩).trans (Equiv.sumCongr a b)
  have fc (p : Pos L) : f p = (Equiv.sumCongr a b) (layout odd p) := rfl
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · intro j i
    rw [fc]
    have h := layout_parity odd j i
    cases e : layout odd (j,i) <;> simpa [e, kind] using h
  · simp [fc, layout, a0]
  · simp [fc, layout, a1]
  · simp [fc, layout, odd, b0]
  · simp [fc, layout, odd, b1]

def good {L : Nat} (s t : V L) (D : Finset (Edge L)) : Prop :=
  ∃ (c p : C) (left right : V L → C), c ≠ p ∧ left s ≠ p ∧ right t ≠ p ∧
    (∀ i, left i ≠ c ∧ right i ≠ c) ∧ ∀ e ∈ D, left e.1 ≠ right e.2

theorem pin_same : ∀ a b c p : C, c ≠ p →
    a ≠ c → b ≠ c → a ≠ p → b ≠ p → a = b := by decide +kernel

theorem alternate : ∀ a b c d : C,
    a ≠ c → b ≠ c → d ≠ c → a ≠ b → (b = d ↔ a ≠ d) := by decide +kernel

theorem reject_path {L : Nat} (odd : L % 2 = 1) {s t : V L} {D : Finset (Edge L)}
    {f : Pos L → Site L} (p : parity f)
    (a : f (0,0) = .inl s) (b : f (0,Fin.last L) = .inr t)
    (sub : ∀ i : Fin L, eAt f (0,i) ∈ D) : ¬ good s t D := by
  rintro ⟨c, pc, le, ri, ne, ls, rt, used, proper⟩
  let col : Site L → C := Sum.elim le ri
  have avoids (z : Site L) : col z ≠ c := by cases z with
    | inl v => exact (used v).1
    | inr v => exact (used v).2
  have d0 : col (f (0,0)) = le s := by rw [a]; rfl
  have dL : col (f (0,Fin.last L)) = ri t := by rw [b]; rfl
  have equal : col (f (0,Fin.last L)) = col (f (0,0)) := by
    rw [d0, dL]
    exact pin_same _ _ _ _ ne (used t).2 (used s).1 rt ls
  have ind (i : Fin (L+1)) : col (f (0,i)) = col (f (0,0)) ↔ i.val % 2 = 0 := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      have h := proper _ (sub i)
      have step : col (f (0,i.castSucc)) ≠ col (f (0,i.succ)) := by
        rcases own_link p 0 i with ⟨ha,hb⟩ | ⟨ha,hb⟩
        · rw [ha,hb]; exact h
        · rw [ha,hb]; exact h.symm
      have obs := alternate _ _ _ _ (avoids _) (avoids _) (avoids (f (0,0))) step
      refine obs.trans ((not_congr ih).trans ?_)
      change (¬i.val % 2 = 0) ↔ (i.val+1) % 2 = 0
      omega
  have h := (ind (Fin.last L)).mp equal
  change L % 2 = 0 at h
  omega

def flip : Equiv.Perm (Fin 2) := Equiv.swap 0 1

theorem flip0 : flip 0 = 1 := by decide +kernel
theorem flip1 : flip 1 = 0 := by decide +kernel
theorem flip_twice : ∀ j, flip (flip j) = j := by decide +kernel

def paint (j : Fin 2) : C := if j = 0 then 0 else 1

theorem paint_spec : ∀ j, paint j ≠ 2 ∧ paint j ≠ paint (flip j) := by decide +kernel

theorem accept_path {L : Nat} {s t : V L} {f : Pos L ≃ Site L} (p : parity f)
    (ls : f (0,0) = .inl s) (rt : f (1,Fin.last L) = .inr t) : good s t (edges f) := by
  let left (i : V L) := paint (f.symm (.inl i)).1
  let right (i : V L) := paint (flip (f.symm (.inr i)).1)
  refine ⟨2,1,left,right,by decide,?_,?_,fun i => ⟨(paint_spec _).1,(paint_spec _).1⟩,?_⟩
  · change paint (f.symm (.inl s)).1 ≠ 1
    rw [← ls]
    simp [paint]
  · change paint (flip (f.symm (.inr t)).1) ≠ 1
    rw [← rt]
    simp [paint, flip1]
  · intro e he
    obtain ⟨⟨j,i⟩, _, rfl⟩ := Finset.mem_image.mp he
    have h := paint_spec j
    rcases own_link p j i with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · dsimp [left,right]
      simpa only [← ha, ← hb, Equiv.symm_apply_apply] using h.2
    · dsimp [left,right]
      simpa only [← ha, ← hb, Equiv.symm_apply_apply] using h.2

def switch {L : Nat} (i : Fin L) : Pos L ≃ Pos L where
  toFun p := (if p.2.val ≤ i.val then p.1 else flip p.1, p.2)
  invFun p := (if p.2.val ≤ i.val then p.1 else flip p.1, p.2)
  left_inv p := by by_cases h : p.2.val ≤ i.val <;> simp [h, flip_twice]
  right_inv p := by by_cases h : p.2.val ≤ i.val <;> simp [h, flip_twice]

def flipped {L : Nat} (f : Pos L ≃ Site L) (i : Fin L) := (switch i).trans f

theorem parity_flip {L : Nat} {f : Pos L ≃ Site L} (p : parity f) (i : Fin L) :
    parity (flipped f i) := by
  intro j k
  exact p (if k.val ≤ i.val then j else flip j) k

theorem terminals_flip {L : Nat} {s l t r : V L} {f : Pos L ≃ Site L}
    (h : terminals s l t r f) (i : Fin L) : terminals s l t r (flipped f i) := by
  have lt : ¬ L ≤ i.val := by have := i.isLt; omega
  refine ⟨by simpa [flipped, switch] using h.1, by simpa [flipped, switch] using h.2.1, ?_⟩
  rcases h.2.2 with h | h
  · right
    simpa [flipped, switch, Fin.last, lt, flip0, flip1, and_comm] using h
  · left
    simpa [flipped, switch, Fin.last, lt, flip0, flip1, and_comm] using h

theorem flipped_twice {L : Nat} (f : Pos L ≃ Site L) (i : Fin L) : flipped (flipped f i) i = f := by
  apply Equiv.ext
  rintro ⟨j,k⟩
  by_cases h : k.val ≤ i.val <;> simp [flipped, switch, h, flip_twice]

theorem flip_edge {L : Nat} (f : Pos L ≃ Site L) (a i : Fin L) (j : Fin 2) (ne : i ≠ a) :
    eAt (flipped f a) (j,i) = eAt f ((if i.val ≤ a.val then j else flip j),i) := by
  have h : i.val ≠ a.val := fun e => ne (Fin.ext e)
  by_cases le : i.val ≤ a.val
  · have lle : i.val+1 ≤ a.val := by omega
    simp [eAt, flipped, switch, le, lle]
  · have lle : ¬ i.val+1 ≤ a.val := by omega
    simp [eAt, flipped, switch, le, lle]

def gapOf {L : Nat} (f : Pos L ≃ Site L) (e : Edge L) : Nat :=
  min (f.symm (.inl e.1)).2.val (f.symm (.inr e.2)).2.val

theorem gap_edge {L : Nat} {f : Pos L ≃ Site L} (p : parity f) (j : Fin 2) (i : Fin L) :
    gapOf f (eAt f (j,i)) = i.val := by
  unfold gapOf
  rcases own_link p j i with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
    rw [← ha, ← hb, Equiv.symm_apply_apply, Equiv.symm_apply_apply] <;> simp

theorem flip_gap {L : Nat} (f : Pos L ≃ Site L) (a : Fin L) :
    gapOf (flipped f a) = gapOf f := rfl

def holes {L : Nat} (f : Pos L ≃ Site L) (K : Finset (Edge L)) :=
  Finset.range L \ K.image (gapOf f)

theorem holes_nonempty {L : Nat} (f : Pos L ≃ Site L) (K : Finset (Edge L)) (small : K.card < L) :
    (holes f K).Nonempty := by
  classical
  by_contra none
  have sub : Finset.range L ⊆ K.image (gapOf f) := by
    intro i hi
    by_contra nh
    exact none ⟨i, Finset.mem_sdiff.mpr ⟨hi, nh⟩⟩
  have h := (Finset.card_le_card sub).trans Finset.card_image_le
  simp only [Finset.card_range] at h
  omega

def pivot {L : Nat} (f : Pos L ≃ Site L) (K : Finset (Edge L)) (small : K.card < L) : Fin L :=
  ⟨(holes f K).min' (holes_nonempty f K small),
    Finset.mem_range.mp (Finset.mem_sdiff.mp (Finset.min'_mem _ _)).1⟩

theorem pivot_flip {L : Nat} {K : Finset (Edge L)} {small : K.card < L}
    (f : Pos L ≃ Site L) (i : Fin L) : pivot (flipped f i) K small = pivot f K small := rfl

theorem pivot_missing {L : Nat} (f : Pos L ≃ Site L) {K : Finset (Edge L)}
    (small : K.card < L) {e : Edge L} (he : e ∈ K) : gapOf f e ≠ (pivot f K small).val :=
  fun eq => (Finset.mem_sdiff.mp (Finset.min'_mem (holes f K) (holes_nonempty f K small))).2
    (Finset.mem_image.mpr ⟨e, he, eq⟩)

theorem retain {L : Nat} {f : Pos L ≃ Site L} (p : parity f) {K : Finset (Edge L)}
    (small : K.card < L) (sub : K ⊆ edges f) : K ⊆ edges (flipped f (pivot f K small)) := by
  intro e he
  obtain ⟨⟨j,i⟩, _, eq⟩ := Finset.mem_image.mp (sub he)
  let a := pivot f K small
  have ne : i ≠ a := by
    intro h
    apply pivot_missing f small he
    rw [← eq, gap_edge p, h]
  let k := if i.val ≤ a.val then j else flip j
  refine Finset.mem_image.mpr ⟨(k,i), Finset.mem_univ _, ?_⟩
  rw [flip_edge f a i k ne]
  dsimp only [k]
  by_cases h : i.val ≤ a.val <;> simp [h, flip_twice, eq]

theorem flip_truth {L : Nat} (odd : L % 2 = 1) {s l t r : V L} {f : Pos L ≃ Site L}
    (h : terminals s l t r f) (p : parity f) (i : Fin L) :
    good s t (edges (flipped f i)) ↔ ¬ good s t (edges f) := by
  have no : ¬ L ≤ i.val := by have := i.isLt; omega
  have left : flipped f i (0,0) = .inl s := (terminals_flip h i).1
  have end0 : flipped f i (0,Fin.last L) = f (1,Fin.last L) := by
    simp [flipped, switch, Fin.last, no, flip0]
  have end1 : flipped f i (1,Fin.last L) = f (0,Fin.last L) := by
    simp [flipped, switch, Fin.last, no, flip1]
  rcases h.2.2 with ep | ep
  · have y := accept_path (parity_flip p i) left (end1.trans ep.1)
    have n := reject_path odd p h.1 ep.1 (fun j => Finset.mem_image.mpr ⟨(0,j), Finset.mem_univ _, rfl⟩)
    exact ⟨fun _ => n, fun _ => y⟩
  · have y := accept_path p h.1 ep.2
    have n := reject_path odd (parity_flip p i) left (end0.trans ep.2)
      (fun j => Finset.mem_image.mpr ⟨(0,j), Finset.mem_univ _, rfl⟩)
    exact ⟨fun h => (n h).elim, fun h => (h y).elim⟩

noncomputable def completions {L : Nat} (s l t r : V L) (K : Finset (Edge L)) :=
  (family s l t r).filter (fun D => K ⊆ D)

theorem mem_completions {L : Nat} {s l t r : V L} {K D : Finset (Edge L)} :
    D ∈ completions s l t r K ↔ D ∈ family s l t r ∧ K ⊆ D := Finset.mem_filter

theorem balanced {L : Nat} (odd : L % 2 = 1) (s l t r : V L) (K : Finset (Edge L))
    (small : K.card < L) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    2*((completions s l t r K).filter (good s t)).card = (completions s l t r K).card := by
  classical
  let S := completions s l t r K
  let f (D : S) : Pos L ≃ Site L := (family_route (mem_completions.mp D.property).1).choose
  have hf (D : S) : terminals s l t r (f D) ∧ parity (f D) ∧ D.val = edges (f D) :=
    (family_route (mem_completions.mp D.property).1).choose_spec
  let g (D : S) := flipped (f D) (pivot (f D) K small)
  let sw (D : S) : S := ⟨edges (g D), mem_completions.mpr
    ⟨route_family (terminals_flip (hf D).1 _) (parity_flip (hf D).2.1 _),
      retain (hf D).2.1 small ((hf D).2.2 ▸ (mem_completions.mp D.property).2)⟩⟩
  have fg (D : S) : f (sw D) = g D :=
    route_unique (hf (sw D)).1 (terminals_flip (hf D).1 _) (hf (sw D)).2.1
      (parity_flip (hf D).2.1 _) (hf (sw D)).2.2.symm
  have twice (D : S) : sw (sw D) = D := by
    apply Subtype.ext
    change edges (flipped (f (sw D)) (pivot (f (sw D)) K small)) = D.val
    rw [fg D]
    change edges (flipped (flipped (f D) (pivot (f D) K small)) (pivot (f D) K small)) = D.val
    rw [flipped_twice, (hf D).2.2]
  have swaps (D : S) : good s t (sw D).val ↔ ¬ good s t D.val := by
    change good s t (edges (g D)) ↔ _
    rw [(hf D).2.2]
    exact flip_truth odd (hf D).1 (hf D).2.1 _
  let Y := S.filter (good s t)
  let N := S.filter (fun D => ¬ good s t D)
  let e : (Y : Type) ≃ (N : Type) :=
    { toFun := fun D =>
        let d : S := ⟨D.val, (Finset.mem_filter.mp D.property).1⟩
        ⟨(sw d).val, Finset.mem_filter.mpr ⟨(sw d).property,
          fun no => (swaps d).mp no (Finset.mem_filter.mp D.property).2⟩⟩
      invFun := fun D =>
        let d : S := ⟨D.val, (Finset.mem_filter.mp D.property).1⟩
        ⟨(sw d).val, Finset.mem_filter.mpr ⟨(sw d).property,
          (swaps d).mpr (Finset.mem_filter.mp D.property).2⟩⟩
      left_inv := fun D => Subtype.ext
        (congrArg (fun d : S => d.val) (twice ⟨D.val, (Finset.mem_filter.mp D.property).1⟩))
      right_inv := fun D => Subtype.ext
        (congrArg (fun d : S => d.val) (twice ⟨D.val, (Finset.mem_filter.mp D.property).1⟩)) }
  have same : Y.card = N.card := by simpa only [Fintype.card_coe] using Fintype.card_congr e
  have union : Y ∪ N = S := by
    ext D
    by_cases h : good s t D <;> simp [Y, N, h]
  have disj : Disjoint Y N := Finset.disjoint_left.mpr fun _ hy hn =>
    (Finset.mem_filter.mp hn).2 (Finset.mem_filter.mp hy).2
  have sum := Finset.card_union_of_disjoint disj
  rw [union] at sum
  change 2*Y.card = S.card
  omega

def incident {L : Nat} (z : Site L) (e : Edge L) : Prop := z = .inl e.1 ∨ z = .inr e.2

instance {L : Nat} (z : Site L) (e : Edge L) : Decidable (incident z e) :=
  inferInstanceAs (Decidable (z = .inl e.1 ∨ z = .inr e.2))

theorem incident_iff {L : Nat} {f : Pos L ≃ Site L} (p : parity f)
    (j j' : Fin 2) (k : Fin (L+1)) (i : Fin L) :
    incident (f (j,k)) (eAt f (j',i)) ↔ j = j' ∧ (k = i.castSucc ∨ k = i.succ) := by
  rcases own_link p j' i with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
    simp only [incident, ← ha, ← hb, Equiv.apply_eq_iff_eq, Prod.mk.injEq] <;> tauto

def unpinned {L : Nat} (s l t r : V L) (z : Site L) : Prop :=
  z ≠ .inl s ∧ z ≠ .inl l ∧ z ≠ .inr t ∧ z ≠ .inr r

theorem interiors {L : Nat} {s l t r : V L} {f : Pos L ≃ Site L}
    (h : terminals s l t r f) (j : Fin 2) {k : Fin (L+1)} (a : 0 < k.val) (b : k.val < L) :
    unpinned s l t r (f (j,k)) := by
  have ne (j' : Fin 2) (i : Fin (L+1)) (hi : i.val = 0 ∨ i.val = L) : f (j,k) ≠ f (j',i) := by
    intro eq
    have x := congrArg (fun p : Pos L => p.2.val) (f.injective eq)
    change k.val = i.val at x
    omega
  refine ⟨fun e => ne 0 0 (Or.inl rfl) (e.trans h.1.symm),
    fun e => ne 1 0 (Or.inl rfl) (e.trans h.2.1.symm), ?_⟩
  rcases h.2.2 with h | h
  · exact ⟨fun e => ne 0 _ (Or.inr rfl) (e.trans h.1.symm), fun e => ne 1 _ (Or.inr rfl) (e.trans h.2.symm)⟩
  · exact ⟨fun e => ne 1 _ (Or.inr rfl) (e.trans h.2.symm), fun e => ne 0 _ (Or.inr rfl) (e.trans h.1.symm)⟩

def prior {L : Nat} (i : Fin L) : Fin L := ⟨i.val-1, by have := i.isLt; omega⟩

theorem leaf {L : Nat} {s l t r : V L} {f : Pos L ≃ Site L}
    (term : terminals s l t r f) (p : parity f) {K : Finset (Edge L)}
    (Kn : K.Nonempty) (sm : K.card < L) (sub : K ⊆ edges f) :
    ∃ e ∈ K, ∃ z : Site L, unpinned s l t r z ∧ incident z e ∧
      ∀ d ∈ K, incident z d → d = e := by
  classical
  obtain ⟨e, he⟩ := Kn
  obtain ⟨⟨j,i⟩, _, rfl⟩ := Finset.mem_image.mp (sub he)
  let A : Finset (Fin L) := Finset.univ.filter (fun i => eAt f (j,i) ∈ K)
  have an : A.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
  let a := A.min' an
  have ap : eAt f (j,a) ∈ K := (Finset.mem_filter.mp (Finset.min'_mem A an)).2
  have amin (k : Fin L) (hk : eAt f (j,k) ∈ K) : a ≤ k :=
    Finset.min'_le A _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
  have missing : ∃ k : Fin L, eAt f (j,k) ∉ K := by
    by_contra no
    push Not at no
    have us : (Finset.univ.image (fun k : Fin L => eAt f (j,k))) ⊆ K := by
      intro e e'
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp e'
      exact no k
    have le := Finset.card_le_card us
    have inj : Function.Injective (fun k : Fin L => eAt f (j,k)) := by
      intro a b eq
      exact (Prod.mk.inj (edge_inj f.injective p eq)).2
    rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin] at le
    omega
  have switchpoint : ∃ k : Fin L, 0 < k.val ∧
      ((eAt f (j,prior k) ∈ K ∧ eAt f (j,k) ∉ K) ∨
       (eAt f (j,prior k) ∉ K ∧ eAt f (j,k) ∈ K)) := by
    by_cases ha : a.val = 0
    · let B : Finset (Fin L) := Finset.univ.filter (fun i => eAt f (j,i) ∉ K)
      have bn : B.Nonempty := by
        obtain ⟨k,hk⟩ := missing
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
      let k := B.min' bn
      have hk : eAt f (j,k) ∉ K := (Finset.mem_filter.mp (Finset.min'_mem B bn)).2
      have kp : 0 < k.val := by
        by_contra no
        have eq : k = a := Fin.ext (by omega)
        exact hk (eq ▸ ap)
      refine ⟨k, kp, Or.inl ⟨?_, hk⟩⟩
      by_contra earlier
      have ne := Finset.min'_le B (prior k) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, earlier⟩)
      change k.val ≤ k.val-1 at ne
      omega
    · refine ⟨a, by omega, Or.inr ⟨?_, ap⟩⟩
      intro prev
      have h := amin (prior a) prev
      change a.val ≤ a.val-1 at h
      omega
  obtain ⟨k, kz, kspec⟩ := switchpoint
  let z := f (j,k.castSucc)
  have where' (d : Edge L) (hd : d ∈ K) (hz : incident z d) :
      d = eAt f (j,prior k) ∨ d = eAt f (j,k) := by
    obtain ⟨⟨j',u⟩, _, rfl⟩ := Finset.mem_image.mp (sub hd)
    obtain ⟨je, a | b⟩ := (incident_iff p j j' _ u).mp hz
    · right
      have hk : k = u := Fin.ext (congrArg (fun x : Fin (L+1) => x.val) a)
      rw [je, hk]
    · left
      have hv : k.val = u.val+1 := congrArg (fun x : Fin (L+1) => x.val) b
      have eq : prior k = u := Fin.ext (by change k.val-1 = u.val; omega)
      rw [je, eq]
  have hi := interiors term j kz k.isLt (k := k.castSucc)
  rcases kspec with ⟨hp, hn⟩ | ⟨hn, hp⟩
  · refine ⟨_, hp, z, hi, ?_, ?_⟩
    · apply (incident_iff p j j k.castSucc (prior k)).mpr
      exact ⟨rfl, Or.inr (Fin.ext (by change k.val = (k.val-1)+1; omega))⟩
    · intro d hd h
      rcases where' d hd h with he | he
      · exact he
      · exact (hn (he ▸ hd)).elim
  · refine ⟨_, hp, z, hi, (incident_iff p j j k.castSucc k).mpr ⟨rfl, Or.inl rfl⟩, ?_⟩
    intro d hd h
    rcases where' d hd h with he | he
    · exact (hn (he ▸ hd)).elim
    · exact he

theorem incident_bound {L : Nat} {s l t r : V L} {D : Finset (Edge L)}
    (hD : D ∈ family s l t r) (z : Site L) : (D.filter (incident z)).card ≤ 2 := by
  obtain ⟨f, _, p, rfl⟩ := family_route hD
  obtain ⟨⟨j,k⟩, rfl⟩ := f.surjective z
  refine le_trans (Finset.card_le_card_of_injOn (f := gapOf f)
    (t := {k.val,k.val-1}) ?_ ?_) ((Finset.card_insert_le _ _).trans (by simp))
  · intro e he
    obtain ⟨hd, hz⟩ := Finset.mem_filter.mp he
    obtain ⟨⟨j',i⟩, _, rfl⟩ := Finset.mem_image.mp hd
    rw [gap_edge p]
    obtain ⟨_, hi | hi⟩ := (incident_iff p j j' _ i).mp hz
    · exact Finset.mem_insert.mpr (Or.inl (congrArg Fin.val hi).symm)
    · have h : k.val = i.val+1 := congrArg Fin.val hi
      simp [show i.val = k.val-1 by omega]
  · intro e he d hd eq
    obtain ⟨he, hez⟩ := Finset.mem_filter.mp he
    obtain ⟨hd, hdz⟩ := Finset.mem_filter.mp hd
    obtain ⟨⟨a,i⟩, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨⟨b,v⟩, _, rfl⟩ := Finset.mem_image.mp hd
    rw [gap_edge p, gap_edge p] at eq
    rw [← (incident_iff p j a _ i).mp hez |>.1, ← (incident_iff p j b _ v).mp hdz |>.1,
      show i = v from Fin.ext eq]

def endpt {L : Nat} (b : Bool) (x : V L) : Site L :=
  if b then .inl x else .inr x

def coord {L : Nat} (b : Bool) (e : Edge L) : V L := if b then e.1 else e.2

def wire {L : Nat} (b : Bool) (x y : V L) : Edge L := if b then (x,y) else (y,x)

theorem wire_coords {L : Nat} (b : Bool) (e : Edge L) : wire b (coord b e) (coord (!b) e) = e := by
  cases b <;> cases e <;> rfl

theorem incident_coord {L : Nat} (b : Bool) (x : V L) (e : Edge L) :
    incident (endpt b x) e ↔ coord b e = x := by
  cases b <;> simp [incident, endpt, coord, eq_comm]

def moveEdge {L : Nat} (b : Bool) (p : Equiv.Perm (V L)) (e : Edge L) : Edge L :=
  wire b (p (coord b e)) (coord (!b) e)

def moveSite {L : Nat} (b : Bool) (p : Equiv.Perm (V L)) : Equiv.Perm (Site L) :=
  if b then Equiv.sumCongr p (Equiv.refl _) else Equiv.sumCongr (Equiv.refl _) p

theorem moveEdge_inj {L : Nat} (b : Bool) (p : Equiv.Perm (V L)) :
    Function.Injective (moveEdge b p) := by
  rintro ⟨a,c⟩ ⟨d,e⟩ h
  cases b <;> simp [moveEdge, coord, wire] at h <;> simp [h.1, h.2]

theorem moveKind {L : Nat} (b : Bool) (p : Equiv.Perm (V L)) (u : Site L) :
    kind (moveSite b p u) = kind u := by cases b <;> cases u <;> rfl

theorem moveLink {L : Nat} (b : Bool) (p : Equiv.Perm (V L)) {u v : Site L} {e : Edge L}
    (h : link u v e) : link (moveSite b p u) (moveSite b p v) (moveEdge b p e) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> cases b <;> simp [link, moveSite, moveEdge, wire, coord]

theorem moveFamily {L : Nat} {s l t r : V L} {D : Finset (Edge L)} (h : D ∈ family s l t r)
    (b : Bool) (p : Equiv.Perm (V L))
    (fixed : if b then p s = s ∧ p l = l else p t = t ∧ p r = r) :
    D.image (moveEdge b p) ∈ family s l t r := by
  obtain ⟨f, ht, hp, rfl⟩ := family_route h
  let g := f.trans (moveSite b p)
  have hg (x : Pos L) : g x = moveSite b p (f x) := rfl
  have par : parity g := by intro j i; rw [hg, moveKind, hp]
  have term : terminals s l t r g := by
    rcases ht with ⟨a,c,ends⟩
    rcases ends with ⟨d,e⟩ | ⟨d,e⟩ <;> cases b <;>
      simp [terminals, hg, a,c,d,e, moveSite] at fixed ⊢ <;> tauto
  have eq : (edges f).image (moveEdge b p) = edges g := by
    unfold edges
    rw [Finset.image_image]
    congr 1
    funext a
    rcases a with ⟨j,i⟩
    apply link_edges (a := g (j,i.castSucc)) (b := g (j,i.succ)) _ (own_link par j i)
    simpa only [Function.comp_apply, hg] using moveLink b p (own_link hp j i)
  rw [eq]
  exact route_family term par

theorem moveWire {L : Nat} (b : Bool) (p : Equiv.Perm (V L)) (a u : V L) :
    moveEdge b p (wire b a u) = wire b (p a) u := by cases b <;> rfl

theorem moveEdge_fixed {L : Nat} (b : Bool) (p : Equiv.Perm (V L)) (e : Edge L)
    (h : p (coord b e) = coord b e) : moveEdge b p e = e := by
  rw [moveEdge, h, wire_coords]

theorem transposition {L : Nat} (b : Bool) (v x : V L) (D : Finset (Edge L)) :
    ((D.image (moveEdge b (Equiv.swap v x))).image (moveEdge b (Equiv.swap v x))) = D := by
  rw [Finset.image_image]
  have eq : (moveEdge b (Equiv.swap v x)) ∘ (moveEdge b (Equiv.swap v x)) = id := by
    funext e
    rcases e with ⟨a,d⟩
    cases b <;> simp [moveEdge, wire, coord]
  simp [eq]

theorem partner_count {L : Nat} {s l t r : V L} {D : Finset (Edge L)} (hd : D ∈ family s l t r)
    (b : Bool) (u : V L) :
    (Finset.univ.filter (fun x => wire b x u ∈ D)).card ≤ 2 := by
  refine (Finset.card_le_card_of_injOn (f := fun x => wire b x u)
    (t := D.filter (incident (endpt (!b) u))) ?_ ?_).trans (incident_bound hd _)
  · intro x hx
    refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, ?_⟩
    apply (incident_coord (!b) u _).mpr
    cases b <;> rfl
  · intro x _ y _ eq
    have h := congrArg (coord b) eq
    cases b <;> exact h

def ports {L : Nat} (b : Bool) (s l t r : V L) : Finset (V L) :=
  if b then {s,l} else {t,r}

theorem ports_card {L : Nat} (b : Bool) (s l t r : V L) : (ports b s l t r).card ≤ 2 := by
  cases b <;> exact (Finset.card_insert_le _ _).trans (by simp)

theorem fixed_ports {L : Nat} {s l t r v x : V L} (b : Bool)
    (hv : v ∉ ports b s l t r) (hx : x ∉ ports b s l t r) :
    if b then (Equiv.swap v x) s = s ∧ (Equiv.swap v x) l = l
      else (Equiv.swap v x) t = t ∧ (Equiv.swap v x) r = r := by
  have fixed (u : V L) (hu : u ∈ ports b s l t r) : (Equiv.swap v x) u = u :=
    Equiv.swap_apply_of_ne_of_ne (fun eq => hv (eq ▸ hu)) (fun eq => hx (eq ▸ hu))
  cases b
  · exact ⟨fixed t (by simp [ports]), fixed r (by simp [ports])⟩
  · exact ⟨fixed s (by simp [ports]), fixed l (by simp [ports])⟩

theorem unpin_mem {L : Nat} {s l t r : V L} (b : Bool) (v : V L)
    (hv : unpinned s l t r (endpt b v)) : v ∉ ports b s l t r := by
  cases b
  · intro j
    rcases (by simpa [ports] using j : v=t ∨ v=r) with h | h
    · exact hv.2.2.1 (by rw [h]; rfl)
    · exact hv.2.2.2 (by rw [h]; rfl)
  · intro j
    rcases (by simpa [ports] using j : v=s ∨ v=l) with h | h
    · exact hv.1 (by rw [h]; rfl)
    · exact hv.2.1 (by rw [h]; rfl)

theorem count_move {L : Nat} (s l t r : V L) {K : Finset (Edge L)}
    {e : Edge L} (he : e ∈ K) (b : Bool) (v : V L)
    (unpin : unpinned s l t r (endpt b v))
    (inc : incident (endpt b v) e)
    (unique : ∀ d ∈ K, incident (endpt b v) d → d = e)
    (large : 8 ≤ L+1) (few : 4*K.card ≤ L+1) :
    (L+1)*(completions s l t r K).card ≤ 4*(completions s l t r (K.erase e)).card := by
  classical
  let K' := K.erase e
  let U := ports b s l t r ∪ K'.image (coord b)
  let T := Finset.univ \ U
  let S := completions s l t r K
  let R := completions s l t r K'
  let u := coord (!b) e
  have left : coord b e = v := (incident_coord b v e).mp inc
  have ew : e = wire b v u := by rw [← left]; exact (wire_coords b e).symm
  have vport : v ∉ ports b s l t r := unpin_mem b v unpin
  have vcoord : v ∉ K'.image (coord b) := by
    rintro h
    obtain ⟨d,hd,eq⟩ := Finset.mem_image.mp h
    have hd' := Finset.mem_erase.mp hd
    exact hd'.1 (unique d hd'.2 ((incident_coord b v d).mpr eq))
  have raw : U.card ≤ 2 + K'.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add (ports_card b s l t r) Finset.card_image_le)
  have tc : T.card = (L+1)-U.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin]
  have kc : K'.card + 1 = K.card := by
    rw [Finset.card_erase_of_mem he]
    have h : 0 < K.card := Finset.card_pos.mpr ⟨e,he⟩
    omega
  have enough : L+1 ≤ 2*T.card := by
    have hu : U.card ≤ L+1 := by
      simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_card (Finset.subset_univ U)
    omega
  let choices (D : Finset (Edge L)) : Finset (V L) :=
    Finset.univ.filter (fun x => wire b x u ∈ D)
  let Map (p : Finset (Edge L) × V L) : Σ _ : Finset (Edge L), V L :=
    ⟨p.1.image (moveEdge b (Equiv.swap v p.2)),p.2⟩
  have ok (p : Finset (Edge L) × V L) (hp : p ∈ S.product T) :
      Map p ∈ R.sigma choices := by
    rcases p with ⟨D,x⟩
    obtain ⟨ds, xt⟩ := Finset.mem_product.mp hp
    obtain ⟨hu, ks⟩ := mem_completions.mp ds
    have nx := (Finset.mem_sdiff.mp xt).2
    have xp : x ∉ ports b s l t r := fun j => nx (Finset.mem_union_left _ j)
    have xc : x ∉ K'.image (coord b) := fun j => nx (Finset.mem_union_right _ j)
    let p : Equiv.Perm (V L) := Equiv.swap v x
    have hf := moveFamily hu b p (fixed_ports b vport xp)
    apply Finset.mem_sigma.mpr
    refine ⟨mem_completions.mpr ⟨hf, ?_⟩, ?_⟩
    · intro d hd
      have hc : coord b d ∈ K'.image (coord b) := Finset.mem_image.mpr ⟨d,hd,rfl⟩
      have eq : p (coord b d) = coord b d :=
        Equiv.swap_apply_of_ne_of_ne (fun h => vcoord (h ▸ hc)) (fun h => xc (h ▸ hc))
      exact Finset.mem_image.mpr ⟨d, ks ((Finset.mem_erase.mp hd).2), moveEdge_fixed b p d eq⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨e, ks he, ?_⟩⟩
      rw [ew, moveWire, Equiv.swap_apply_left]
  have inj : Function.Injective Map := by
    rintro ⟨D,x⟩ ⟨E,y⟩ eq
    have xy := congrArg (fun z : Σ _ : Finset (Edge L), V L => z.2) eq
    change x = y at xy
    subst y
    have de := congrArg (fun z : Σ _ : Finset (Edge L), V L => z.1) eq
    change D.image (moveEdge b (Equiv.swap v x)) = E.image (moveEdge b (Equiv.swap v x)) at de
    have h := congrArg (Finset.image (moveEdge b (Equiv.swap v x))) de
    rw [transposition, transposition] at h
    rw [h]
  have lower : S.card*T.card ≤ (R.sigma choices).card := by
    rw [← Finset.card_product]
    exact Finset.card_le_card_of_injOn (f := Map) ok inj.injOn
  have upper : (R.sigma choices).card ≤ R.card*2 := by
    rw [Finset.card_sigma]
    calc
      _ ≤ ∑ _D ∈ R, (2:Nat) := Finset.sum_le_sum (fun D h =>
        partner_count (mem_completions.mp h).1 b u)
      _ = _ := by simp
  have h := Nat.mul_le_mul_right S.card enough
  calc
    (L+1)*S.card ≤ (2*T.card)*S.card := h
    _ = 2*(S.card*T.card) := by ac_rfl
    _ ≤ 2*(R.card*2) := Nat.mul_le_mul_left 2 (lower.trans upper)
    _ = 4*R.card := by omega

theorem estimate {L : Nat} (s l t r : V L) (large : 8 ≤ L+1) :
    ∀ K : Finset (Edge L), K.card < L → 4*K.card ≤ L+1 →
      (L+1)^K.card * (completions s l t r K).card ≤ 4^K.card * (family s l t r).card := by
  intro K
  induction hr : K.card using Nat.strong_induction_on generalizing K with
  | ind _ ih =>
    intro small few
    rw [← hr] at small few ⊢
    by_cases zero : K.card = 0
    · have ek : K = ∅ := Finset.card_eq_zero.mp zero
      subst K
      simp [completions]
    by_cases hn : (completions s l t r K).Nonempty
    · obtain ⟨D,hd⟩ := hn
      obtain ⟨hF, hK⟩ := mem_completions.mp hd
      obtain ⟨f, hter, hpar, rfl⟩ := family_route hF
      obtain ⟨e,he,z,hz,inc,un⟩ := leaf hter hpar (Finset.card_pos.mp (by omega)) small hK
      have bd : (L+1)*(completions s l t r K).card ≤ 4*(completions s l t r (K.erase e)).card := by
        cases z with
        | inl v => exact count_move s l t r he true v hz inc un large few
        | inr v => exact count_move s l t r he false v hz inc un large few
      let a := (K.erase e).card
      have aeq : a+1 = K.card := by
        dsimp [a]
        rw [Finset.card_erase_of_mem he]
        omega
      have prev := ih a (by omega) (K.erase e) rfl (by omega) (by omega)
      rw [← aeq, pow_succ, pow_succ]
      calc
        _ = (L+1)^a * ((L+1)*(completions s l t r K).card) := by ac_rfl
        _ ≤ (L+1)^a * (4*(completions s l t r (K.erase e)).card) := Nat.mul_le_mul_left _ bd
        _ = 4*((L+1)^a * (completions s l t r (K.erase e)).card) := by ac_rfl
        _ ≤ 4*(4^a * (family s l t r).card) := Nat.mul_le_mul_left _ prev
        _ = _ := by ac_rfl
    · have z : completions s l t r K = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
      simp [z]

theorem cutoff {L : Nat} (odd : L % 2 = 1) {s l t r : V L} {f : Pos L ≃ Site L}
    (p : parity f) (s0 : f (0,0) = .inl s) (s1 : f (1,0) = .inl l)
    (t0 : f (0,Fin.last L) = .inr t) (t1 : f (1,Fin.last L) = .inr r) :
    ∃ K : Finset (Edge L), K.card = L ∧ (∃ D ∈ family s l t r, K ⊆ D) ∧
      ∀ D ∈ family s l t r, K ⊆ D → ¬ good s t D := by
  let k := Finset.univ.image (fun i : Fin L => eAt f (0,i))
  have elem (i : Fin L) : eAt f (0,i) ∈ k :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have sub : k ⊆ edges f := by
    intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_image.mpr ⟨(0,i), Finset.mem_univ _, rfl⟩
  have inj : Function.Injective (fun i : Fin L => eAt f (0,i)) := by
    intro i j eq
    exact (Prod.mk.inj (edge_inj f.injective p eq)).2
  refine ⟨k, ?_, ⟨edges f, route_family ⟨s0,s1,Or.inl ⟨t0,t1⟩⟩ p, sub⟩, fun D _ hd => ?_⟩
  · rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]
  · exact reject_path odd p s0 t0 (fun i => hd (elem i))

end PEqualNP.Outside.L_lib_2993_aux

open PEqualNP.Outside.L_lib_2993_aux in
theorem PEqualNP.Outside.L_lib_2993 : letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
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
  0 < F.card ∧
  (∀ K : Finset E, K.card < len →
    let ext := F.filter (fun D => K ⊆ D)
    2*(ext.filter good).card = ext.card ∧
      (8 ≤ n → 4*K.card ≤ n → n^K.card * ext.card ≤ 4^K.card * F.card)) ∧
  ∃ K : Finset E, K.card = len ∧ (∃ D ∈ F, K ⊆ D) ∧
    ∀ D ∈ F, K ⊆ D → ¬ good D := by
  intro m len n VV E s l t r sl tr F ok
  have F_eq : F = family s l t r := by
    classical
    ext D
    constructor
    · intro hD
      obtain ⟨dc,f,a,b,c,d⟩ :=
        ((@Finset.mem_filter (Finset E) _ (fun _ => Classical.propDecidable _) _ D).mp hD).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,dc,f,⟨a,b,c⟩,d⟩
    · intro hD
      obtain ⟨dc,f,⟨a,b,c⟩,d⟩ := (Finset.mem_filter.mp hD).2
      exact (@Finset.mem_filter (Finset E) _ (fun _ => Classical.propDecidable _) _ D).mpr
        ⟨Finset.mem_univ _,dc,f,a,b,c,d⟩
  rw [F_eq]
  have odd : len % 2 = 1 := by dsimp [len]; omega
  obtain ⟨f, p, a,b,c,d⟩ := layout_pinned odd sl tr
  have mem : edges f ∈ family s l t r := route_family ⟨a,b,Or.inl ⟨c,d⟩⟩ p
  refine ⟨Finset.card_pos.mpr ⟨_, mem⟩, ?_, cutoff odd p a b c d⟩
  intro K small ext
  have ext_eq : ext = completions s l t r K := by
    ext D
    simp only [ext, completions, Finset.mem_filter]
  rw [ext_eq]
  exact ⟨balanced odd s l t r K small, fun large => estimate s l t r large K small⟩
