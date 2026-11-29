import PEqualNP.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Dist

/- The path representation, flip, and extension estimates in Paths are adapted from the project proof L_lib_2993 (Apache-2.0). -/

namespace PEqualNP.Outside.L_lib_2994_aux

namespace Paths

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

end Paths

namespace QueryDiscoveries

open scoped Classical

variable {E : Type} [DecidableEq E] {q : ℕ}

def fresh (ask : Fin q → (Fin q → Bool) → E) (a : Fin q → Bool) (i : Fin q) : Prop :=
  a i = true ∧ ∀ j < i, ask j a ≠ ask i a

/-- T consists of the first several discoveries; the rest of the run is unconstrained. -/
def discoveryPrefix (ask : Fin q → (Fin q → Bool) → E) (a : Fin q → Bool) (T : Finset (Fin q)) : Prop :=
  ∀ i ∈ T, ∀ j ≤ i, fresh ask a j ↔ j ∈ T

omit [DecidableEq E] in
theorem prefix_exists (ask : Fin q → (Fin q → Bool) → E) (a : Fin q → Bool) (h : ℕ)
    (many : h ≤ (Finset.univ.filter (fresh ask a)).card) :
    ∃ T : Finset (Fin q), T.card = h ∧ discoveryPrefix ask a T := by
  classical
  let S := Finset.univ.filter (fresh ask a)
  let e := S.orderIsoOfFin rfl
  let T := S.filter (fun i => ∃ hi : i ∈ S, ((e.symm ⟨i,hi⟩ : Fin S.card) : ℕ) < h)
  have inT {i : Fin q} (hi : i ∈ S) : i ∈ T ↔ ((e.symm ⟨i,hi⟩ : Fin S.card) : ℕ) < h := by
    simp [T, hi]
  let f : Fin h ↪ Fin q := ⟨fun i => (e ⟨i.val, lt_of_lt_of_le i.isLt many⟩).val, by
    intro i j eq
    have x := e.injective (Subtype.ext eq)
    exact Fin.ext (congrArg (Fin.val (n := S.card)) x)⟩
  have image : T = Finset.univ.map f := by
    ext i
    constructor
    · intro hi
      have hs := (Finset.mem_filter.mp hi).1
      let k := e.symm ⟨i,hs⟩
      refine Finset.mem_map.mpr ⟨⟨k.val,(inT hs).mp hi⟩, Finset.mem_univ _, ?_⟩
      exact congrArg Subtype.val (e.apply_symm_apply ⟨i,hs⟩)
    · intro hi
      obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hi
      let k' : Fin S.card := ⟨k.val, lt_of_lt_of_le k.isLt many⟩
      apply (inT (e k').property).2
      change ((e.symm (e k')) : ℕ) < h
      simp [k']
  refine ⟨T, by simp [image], ?_⟩
  intro i hi j le
  have hiS := (Finset.mem_filter.mp hi).1
  constructor
  · intro hj
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    apply (inT hjS).2
    have ord : e.symm ⟨j,hjS⟩ ≤ e.symm ⟨i,hiS⟩ := e.symm.monotone le
    exact lt_of_le_of_lt ord ((inT hiS).mp hi)
  · intro hj
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2

theorem agree_before {ask : Fin q → (Fin q → Bool) → E}
    (causal : ∀ i a b, (∀ j : Fin q, j < i → a j = b j) → ask i a = ask i b)
    {a b : Fin q → Bool} {D D' : Finset E}
    (ha : ∀ i, a i = true ↔ ask i a ∈ D) (hb : ∀ i, b i = true ↔ ask i b ∈ D')
    {T : Finset (Fin q)} (pa : discoveryPrefix ask a T) (pb : discoveryPrefix ask b T)
    {k : Fin q} (hk : k ∈ T) (i : Fin q) (hi : i ≤ k) : a i = b i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have past : ∀ j : Fin q, j < i → a j = b j := fun j hj => ih j hj (le_trans hj.le hi)
    have same := causal i a b past
    have earlier : ∀ j : Fin q, j < i → ask j a = ask j b :=
      fun j hj => causal j a b fun l hl => past l (hl.trans hj)
    by_cases old : ∃ j < i, ask j a = ask i a
    · obtain ⟨j,hj,h⟩ := old
      have h' : ask j b = ask i b := by rw [← earlier j hj, ← same, h]
      apply Bool.eq_iff_iff.mpr
      rw [ha i, ← h, ← ha j, past j hj, hb j, h', ← hb i]
    · have newA : ∀ j < i, ask j a ≠ ask i a := fun j hj h => old ⟨j,hj,h⟩
      have newB : ∀ j < i, ask j b ≠ ask i b := by
        intro j hj h
        exact newA j hj ((earlier j hj).trans (h.trans same.symm))
      have e := (pa k hk i hi).trans (pb k hk i hi).symm
      exact Bool.eq_iff_iff.mpr ⟨fun ha => (e.mp ⟨ha,newA⟩).1,
        fun hb => (e.mpr ⟨hb,newB⟩).1⟩

theorem prefix_bound (F : Finset (Finset E)) (ask : Fin q → (Fin q → Bool) → E)
    (tr : Finset E → Fin q → Bool)
    (causal : ∀ i a b, (∀ j : Fin q, j < i → a j = b j) → ask i a = ask i b)
    (honest : ∀ D i, tr D i = true ↔ ask i (tr D) ∈ D)
    (T : Finset (Fin q)) (h n c : ℕ) (size : T.card = h)
    (bound : ∀ K : Finset E, K.card = h → n * (F.filter (K ⊆ ·)).card ≤ c) :
    n * (F.filter (fun D => discoveryPrefix ask (tr D) T)).card ≤ c := by
  classical
  let A := F.filter (fun D => discoveryPrefix ask (tr D) T)
  change n * A.card ≤ c
  by_cases nonempty : A.Nonempty
  · obtain ⟨D₀,hd₀⟩ := nonempty
    have p₀ := (Finset.mem_filter.mp hd₀).2
    let addr := fun i => ask i (tr D₀)
    let K := T.image addr
    have inj : Set.InjOn addr (↑T) := by
      intro i hi j hj eq
      by_contra neq
      rcases lt_or_gt_of_ne neq with lt | gt
      · exact ((p₀ j hj j le_rfl).2 hj).2 i lt eq
      · exact ((p₀ i hi i le_rfl).2 hi).2 j gt eq.symm
    have hK : K.card = h := (Finset.card_image_iff.mpr inj).trans size
    apply le_trans (Nat.mul_le_mul_left n (Finset.card_le_card (t := F.filter (K ⊆ ·)) ?_))
      (bound K hK)
    intro D hd
    obtain ⟨mem,p⟩ := Finset.mem_filter.mp hd
    refine Finset.mem_filter.mpr ⟨mem, ?_⟩
    intro e he
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    have same : addr i = ask i (tr D) := causal i _ _ fun j hj =>
      agree_before causal (honest D₀) (honest D) p₀ p hi j hj.le
    rw [same]
    exact (honest D i).mp (((p i hi i le_rfl).2 hi).1)
  · simp [Finset.not_nonempty_iff_eq_empty.mp nonempty]

theorem heavy_bound (F : Finset (Finset E)) (ask : Fin q → (Fin q → Bool) → E)
    (tr : Finset E → Fin q → Bool)
    (causal : ∀ i a b, (∀ j : Fin q, j < i → a j = b j) → ask i a = ask i b)
    (honest : ∀ D i, tr D i = true ↔ ask i (tr D) ∈ D)
    (h n c : ℕ) (bound : ∀ K : Finset E, K.card = h → n * (F.filter (K ⊆ ·)).card ≤ c) :
    n * (F.filter (fun D => h ≤ (Finset.univ.filter (fresh ask (tr D))).card)).card ≤
      q.choose h * c := by
  classical
  let tags := (Finset.univ : Finset (Fin q)).powersetCard h
  let A := fun T => F.filter (fun D => discoveryPrefix ask (tr D) T)
  have sub : F.filter (fun D => h ≤ (Finset.univ.filter (fresh ask (tr D))).card) ⊆
      tags.biUnion A := by
    intro D hd
    obtain ⟨mem,many⟩ := Finset.mem_filter.mp hd
    obtain ⟨T,size,tagged⟩ := prefix_exists ask (tr D) h many
    exact Finset.mem_biUnion.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,size⟩,
      Finset.mem_filter.mpr ⟨mem,tagged⟩⟩
  calc
    _ ≤ n * (tags.biUnion A).card := Nat.mul_le_mul_left _ (Finset.card_le_card sub)
    _ ≤ n * ∑ T ∈ tags, (A T).card := Nat.mul_le_mul_left _ Finset.card_biUnion_le
    _ = ∑ T ∈ tags, n * (A T).card := Finset.mul_sum ..
    _ ≤ ∑ _T ∈ tags, c := Finset.sum_le_sum fun T ht =>
      prefix_bound F ask tr causal honest T h n c (Finset.mem_powersetCard.mp ht).2 bound
    _ = _ := by simp [tags]

end QueryDiscoveries

namespace AdaptiveCube

open Finset
open scoped BigOperators Classical
noncomputable section

variable {L q : ℕ}
abbrev Tr (q : ℕ) := Fin q → Bool
abbrev X (L : ℕ) := Fin L → Bool
abbrev Probe (L : ℕ) := Bool ⊕ (Fin L × Bool)

def reply (x : X L) : Probe L → Bool
  | .inl b => b
  | .inr (k,b) => x k ^^ b

variable (ask : Fin q → Tr q → Probe L) (tr : X L → Tr q)

def fresh (v : Tr q) (i : Fin q) (k : Fin L) : Prop :=
  ∀ j : Fin q, j < i → ∀ b : Bool, ask j v ≠ Sum.inr (k,b)

def firstYes (v : Tr q) : Finset (Fin L) :=
  Finset.univ.filter (fun k => ∃ i b, ask i v = Sum.inr (k,b) ∧ fresh ask v i k ∧ v i = true)

theorem firstYes_iff (v : Tr q) (i : Fin q) (k : Fin L) (b : Bool)
    (atI : ask i v = Sum.inr (k,b)) (fst : fresh ask v i k) :
    k ∈ firstYes ask v ↔ v i = true := by
  classical
  simp only [firstYes, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j,c,atJ,firstJ,hj⟩
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact False.elim (firstJ i hij b atI)
    · exact hj
    · exact False.elim (fst j hji c atJ)
  · exact fun h => ⟨i,b,atI,fst,h⟩

theorem transcript_of_firstYes
    (causal : ∀ i a b, (∀ j : Fin q, j < i → a j = b j) → ask i a = ask i b)
    (honest : ∀ x i, tr x i = reply x (ask i (tr x)))
    {x y : X L} (same : firstYes ask (tr x) = firstYes ask (tr y)) : tr x = tr y := by
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have shared := causal i (tr x) (tr y) ih
    cases atX : ask i (tr x) with
    | inl c => simpa [honest x i, honest y i, atX, ← shared, reply]
    | inr kb =>
      obtain ⟨k,b⟩ := kb
      have atY := shared.symm.trans atX
      by_cases old : ∃ j : Fin q, j < i ∧ ∃ c, ask j (tr x) = Sum.inr (k,c)
      · obtain ⟨j, hji, c, prevX⟩ := old
        have prev := causal j (tr x) (tr y) (fun a ha => ih a (lt_trans ha hji))
        have eq := ih j hji
        rw [honest x j, honest y j, ← prev, prevX, reply, reply] at eq
        have bit := Bool.xor_left_inj.mp eq
        rw [honest x i, honest y i, atX, atY, reply, reply, bit]
      · have fx : fresh ask (tr x) i k := fun j hj c bad => old ⟨j,hj,c,bad⟩
        have fy : fresh ask (tr y) i k := by
          intro j hj c bad
          have prev := causal j (tr x) (tr y) (fun a ha => ih a (lt_trans ha hj))
          exact fx j hj c (prev.trans bad)
        exact Bool.eq_iff_iff.mpr <| (firstYes_iff ask (tr x) i k b atX fx).symm.trans
          ((show k ∈ firstYes ask (tr x) ↔ k ∈ firstYes ask (tr y) by rw [same]).trans
           (firstYes_iff ask (tr y) i k b atY fy))

def touchedAll (v : Tr q) : Prop := ∀ k : Fin L, ∃ i b, ask i v = Sum.inr (k,b)

theorem injectiveOnTouched
    (causal : ∀ i a b, (∀ j : Fin q, j < i → a j = b j) → ask i a = ask i b)
    (honest : ∀ x i, tr x i = reply x (ask i (tr x)))
    {x y : X L} (all : touchedAll ask (tr x))
    (same : firstYes ask (tr x) = firstYes ask (tr y)) : x = y := by
  have eq := transcript_of_firstYes ask tr causal honest same
  funext k
  obtain ⟨i,b,atX⟩ := all k
  have e := congrFun eq i
  rw [honest x i, honest y i, ← eq, atX, reply, reply] at e
  exact Bool.xor_left_inj.mp e

theorem smallSets_card (h : ℕ) :
    ((Finset.univ : Finset (Finset (Fin L))).filter (fun S => S.card < h)).card =
      ∑ i ∈ Finset.range h, L.choose i := by
  classical
  have split := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Finset (Fin L))) (Finset.range h) Finset.card
  simp only [Finset.mem_range] at split
  rw [← split]
  apply Finset.sum_congr rfl
  intro i hi
  have eq : (Finset.univ : Finset (Finset (Fin L))).filter (fun S => S.card = i) =
      (Finset.univ : Finset (Fin L)).powersetCard i := by ext; simp
  rw [eq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

theorem smallSuccesses_card (h : ℕ)
    (causal : ∀ i a b, (∀ j : Fin q, j < i → a j = b j) → ask i a = ask i b)
    (honest : ∀ x i, tr x i = reply x (ask i (tr x))) :
    ((Finset.univ : Finset (X L)).filter (fun x => touchedAll ask (tr x) ∧ (firstYes ask (tr x)).card < h)).card ≤
    ∑ i ∈ Finset.range h, L.choose i := by
  classical
  rw [← smallSets_card]
  apply Finset.card_le_card_of_injOn (fun x => firstYes ask (tr x))
  · intro x hx
    simpa using (Finset.mem_filter.mp hx).2.2
  · intro x hx y hy eq
    exact injectiveOnTouched ask tr causal honest (Finset.mem_filter.mp hx).2.1 eq

def toggle (x : X L) (k : Fin L) : X L := Function.update x k (!(x k))

theorem toggle_twice (x : X L) (k : Fin L) : toggle (toggle x k) k = x := by
  funext a
  by_cases same : a = k
  · subst a; simp [toggle]
  · simp [toggle, Function.update_of_ne same]

theorem untouchedTranscript
    (causal : ∀ i a b, (∀ j : Fin q, j < i → a j = b j) → ask i a = ask i b)
    (honest : ∀ x i, tr x i = reply x (ask i (tr x)))
    (x : X L) (k : Fin L) (miss : ∀ i b, ask i (tr x) ≠ Sum.inr (k,b)) :
    tr (toggle x k) = tr x := by
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have same := causal i (tr (toggle x k)) (tr x) ih
    rw [honest (toggle x k) i, honest x i, same]
    cases h : ask i (tr x) with
    | inl c => rfl
    | inr a =>
      obtain ⟨j,b⟩ := a
      have ne : j ≠ k := by rintro rfl; exact miss i b h
      simp [reply, toggle, Function.update_of_ne ne]

theorem untouchedBalanced
    (causal : ∀ i a b, (∀ j : Fin q, j < i → a j = b j) → ask i a = ask i b)
    (honest : ∀ x i, tr x i = reply x (ask i (tr x)))
    (good : X L → Prop) (flipGood : ∀ x k, good (toggle x k) ↔ ¬ good x)
    (v : Tr q) (notAll : ¬ touchedAll ask v) :
    let A := Finset.univ.filter (fun x : X L => tr x = v)
    2 * (A.filter good).card = A.card := by
  classical
  unfold touchedAll at notAll
  push_neg at notAll
  obtain ⟨k,missing⟩ := notAll
  intro A
  have keep (x : X L) (hx : x ∈ A) : toggle x k ∈ A := by
    have tv : tr x = v := (Finset.mem_filter.mp hx).2
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, (untouchedTranscript ask tr causal honest x k (by simpa [tv] using missing)).trans tv⟩
  have eq : (A.filter good).card = (A.filter (fun x => ¬ good x)).card := by
    apply Finset.card_bij' (fun x _ => toggle x k) (fun x _ => toggle x k)
    · intro x hx
      obtain ⟨mem,g⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨keep x mem, fun bad => ((flipGood x k).mp bad) g⟩
    · intro x hx
      obtain ⟨mem,ng⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨keep x mem, (flipGood x k).mpr ng⟩
    · intro x _; exact toggle_twice x k
    · intro x _; exact toggle_twice x k
  have all := Finset.card_filter_add_card_filter_not (s := A) good
  omega

theorem fibreSum {α β : Type} [Fintype β] [DecidableEq β] (A : Finset α) (tr : α → β) :
    ∑ v : β, (A.filter (fun x => tr x = v)).card = A.card := by
  simpa using Finset.sum_card_fiberwise_eq_card_filter A Finset.univ tr

theorem markedBounds {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (history : α → β) (good : α → Prop) (out : β → Bool) (marked : β → Prop)
    (bal : ∀ v, ¬marked v → let A := Finset.univ.filter (fun x => history x = v)
      2*(A.filter good).card = A.card) :
    let H := (Finset.univ.filter (fun x => out (history x) = true ↔ good x)).card
    let M := (Finset.univ.filter (fun x => marked (history x))).card
    2*H ≤ Fintype.card α + M ∧ Fintype.card α ≤ 2*H + M := by
  classical
  let H := Finset.univ.filter (fun x => out (history x) = true ↔ good x)
  let M := Finset.univ.filter (fun x => marked (history x))
  let part (A : Finset α) (v : β) := (A.filter (fun x => history x = v)).card
  have count (A : Finset α) : ∑ v, part A v = A.card := fibreSum A history
  have each (v : β) : 2*part H v ≤ part Finset.univ v + part M v ∧
      part Finset.univ v ≤ 2*part H v + part M v := by
    let A := Finset.univ.filter (fun x => history x = v)
    have hWin : part H v = (A.filter (fun x => out v = true ↔ good x)).card := by
      apply congrArg Finset.card
      ext x
      simp only [part,H,A,Finset.mem_filter,Finset.mem_univ,true_and]
      by_cases same : history x = v <;> simp [same]
    have hMark : part M v = if marked v then A.card else 0 := by
      dsimp [part,M]
      by_cases yes : marked v
      · rw [if_pos yes]
        congr 1
        ext x
        by_cases eq : history x = v <;> simp [A,eq,yes]
      · simp only [if_neg yes, Finset.card_eq_zero]
        ext x
        by_cases eq : history x = v <;> simp [A,eq,yes]
    change 2*part H v ≤ A.card + part M v ∧ A.card ≤ 2*part H v + part M v
    rw [hWin,hMark]
    by_cases yes : marked v
    · rw [if_pos yes]
      have := Finset.card_filter_le A (fun x => out v = true ↔ good x)
      omega
    · rw [if_neg yes]
      have hg : 2*(A.filter good).card = A.card := bal v yes
      cases e : out v with
      | true => simpa [e,hg]
      | false =>
        simp only [Bool.false_eq_true,false_iff,Nat.add_zero]
        have := Finset.card_filter_add_card_filter_not (s := A) good
        omega
  have b1 := Finset.sum_le_sum (s := Finset.univ) (fun v _ => (each v).1)
  have b2 := Finset.sum_le_sum (s := Finset.univ) (fun v _ => (each v).2)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, count, Finset.card_univ] at b1 b2
  exact ⟨b1,b2⟩

theorem frameBounds (h : ℕ)
    (causal : ∀ i a b, (∀ j : Fin q, j < i → a j = b j) → ask i a = ask i b)
    (honest : ∀ x i, tr x i = reply x (ask i (tr x)))
    (good : X L → Prop) (flipGood : ∀ x k, good (toggle x k) ↔ ¬ good x)
    (out : Tr q → Bool) (heavy : X L → Prop)
    (small : ∀ x, ¬heavy x → (firstYes ask (tr x)).card < h) :
    let H := (Finset.univ.filter (fun x => out (tr x) = true ↔ good x)).card
    let B := (Finset.univ.filter heavy).card + ∑ i ∈ Finset.range h, L.choose i
    2*H ≤ 2^L + B ∧ 2^L ≤ 2*H + B := by
  classical
  let M := Finset.univ.filter (fun x => touchedAll ask (tr x))
  have eq := Finset.card_filter_add_card_filter_not (s := M) heavy
  have hi : (M.filter heavy).card ≤ (Finset.univ.filter heavy).card := by
    apply Finset.card_le_card
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2⟩
  have lo : (M.filter (fun x => ¬heavy x)).card ≤ ∑ i ∈ Finset.range h, L.choose i := by
    apply le_trans _ (smallSuccesses_card ask tr h causal honest)
    apply Finset.card_le_card
    intro x hx
    obtain ⟨mem,notHeavy⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp mem).2,small x notHeavy⟩
  have bound : M.card ≤ (Finset.univ.filter heavy).card + ∑ i ∈ Finset.range h, L.choose i := by omega
  have both := markedBounds tr good out (touchedAll ask) (untouchedBalanced ask tr causal honest good flipGood)
  have n : Fintype.card (X L) = 2^L := by simp [X]
  rw [n] at both
  exact ⟨both.1.trans (Nat.add_le_add_left bound _),both.2.trans (Nat.add_le_add_left bound _)⟩

theorem countPermuted {α : Type} [Fintype α] (order : X L → Equiv.Perm α) (p : α → Prop) :
    (∑ a : α, (Finset.univ.filter (fun x : X L => p (order x a))).card) =
      2^L * (Finset.univ.filter p).card := by
  classical
  let f (a : α) : ℕ := if p a then 1 else 0
  have inner (x : X L) : (∑ a : α, f (order x a)) = (Finset.univ.filter p).card := by
    rw [Equiv.sum_comp (order x) f]
    simpa [f] using (Finset.sum_boole (R := ℕ) p Finset.univ)
  calc
    _ = ∑ a : α, ∑ x : X L, f (order x a) := by
      apply Finset.sum_congr rfl
      intro a _
      simpa only [f, Nat.cast_id] using (Finset.sum_boole (R := ℕ) (fun x : X L => p (order x a)) Finset.univ).symm
    _ = ∑ x : X L, ∑ a : α, f (order x a) := Finset.sum_comm
    _ = _ := by simp [inner,X]

theorem aggregate {α : Type} [Fintype α] (order : X L → Equiv.Perm α)
    (hist : α → Tr q) (good : α → Prop) (out : Tr q → Bool)
    (h n : ℕ) (heavy : α → Prop) (probe : α → Fin q → Tr q → Probe L)
    (causal : ∀ a i p z, (∀ j : Fin q, j < i → p j = z j) → probe a i p = probe a i z)
    (honest : ∀ a x i, hist (order x a) i = reply x (probe a i (hist (order x a))))
    (swapTruth : ∀ a x k, good (order (toggle x k) a) ↔ ¬ good (order x a))
    (small : ∀ a x, ¬heavy (order x a) → (firstYes (probe a) (hist (order x a))).card < h)
    (high : n^h * (Finset.univ.filter heavy).card ≤ Fintype.card α * (q.choose h * 4^h)) :
    let hits := (Finset.univ.filter (fun D => out (hist D) = true ↔ good D)).card
    let total := Fintype.card α
    2^L*n^h*((2*hits-total)+(total-2*hits)) ≤
      total*(2^L*q.choose h*4^h + n^h*(∑ i ∈ Finset.range h, L.choose i)) := by
  classical
  let A := 2^L
  let T := ∑ i ∈ Finset.range h, L.choose i
  let N := Fintype.card α
  let win := fun D : α => out (hist D) = true ↔ good D
  let hits := (Finset.univ.filter win).card
  let nh := (Finset.univ.filter heavy).card
  let wins (a : α) := (Finset.univ.filter (fun x : X L => win (order x a))).card
  let costs (a : α) := (Finset.univ.filter (fun x : X L => heavy (order x a))).card
  have fb (a : α) : 2*wins a ≤ A+(costs a+T) ∧ A ≤ 2*wins a+(costs a+T) :=
    frameBounds (probe a) (fun x => hist (order x a)) h (causal a) (honest a)
      (fun x => good (order x a)) (swapTruth a) out (fun x => heavy (order x a)) (small a)
  have hw : (∑ a : α, wins a) = A*hits := by
    convert! countPermuted order win using 1
    · apply Finset.sum_congr rfl
      intro a _
      apply congrArg Finset.card
      ext x
      simp [wins]
    · congr 1
      apply congrArg Finset.card
      ext D
      simp
  have hc : (∑ a : α, costs a) = A*nh := countPermuted order heavy
  have f1 := Finset.sum_le_sum (s := Finset.univ) (fun a _ => (fb a).1)
  have f2 := Finset.sum_le_sum (s := Finset.univ) (fun a _ => (fb a).2)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw, hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at f1 f2
  change 2*(A*hits) ≤ N*A+(A*nh+N*T) at f1
  change N*A ≤ 2*(A*hits)+(A*nh+N*T) at f2
  have unscaled : A*((2*hits-N)+(N-2*hits)) ≤ A*nh+N*T := by
    rw [Nat.mul_add,Nat.mul_sub,Nat.mul_sub,Nat.mul_comm A N,Nat.mul_left_comm A 2 hits]
    omega
  change n^h * nh ≤ N * (q.choose h * 4^h) at high
  change A*n^h*((2*hits-N)+(N-2*hits)) ≤ N*(A*q.choose h*4^h + n^h*T)
  calc
    _ = n^h*(A*((2*hits-N)+(N-2*hits))) := by ring
    _ ≤ n^h*(A*nh + N*T) := Nat.mul_le_mul_left _ unscaled
    _ = A*(n^h*nh) + N*(n^h*T) := by ring
    _ ≤ A*(N*(q.choose h*4^h)) + N*(n^h*T) := Nat.add_le_add_right (Nat.mul_le_mul_left _ high) _
    _ = _ := by ring

end
end AdaptiveCube

namespace RouteCube
open PEqualNP.Outside.L_lib_2994_aux.Paths
open scoped Classical

variable {L : ℕ}

def bitSwap (b : Bool) (j : Fin 2) : Fin 2 := if b then flip j else j

theorem bitSwap_twice (b : Bool) (j : Fin 2) : bitSwap b (bitSwap b j) = j := by
  cases b <;> simp [bitSwap, flip_twice]

theorem bitSwap_not (b : Bool) (j : Fin 2) : bitSwap (!b) j = bitSwap b (flip j) := by
  cases b <;> simp [bitSwap, flip_twice]

def prefixBit (S : Finset (Fin L)) (t : Fin (L+1)) : Bool :=
  decide ((S.filter (fun i => i.val < t.val)).card % 2 = 1)

def swaps (S : Finset (Fin L)) : Pos L ≃ Pos L where
  toFun z := (bitSwap (prefixBit S z.2) z.1, z.2)
  invFun z := (bitSwap (prefixBit S z.2) z.1, z.2)
  left_inv _ := Prod.ext (bitSwap_twice _ _) rfl
  right_inv _ := Prod.ext (bitSwap_twice _ _) rfl

def cubeRoute (f : Pos L ≃ Site L) (S : Finset (Fin L)) := (swaps S).trans f

theorem cubeRoute_twice (f : Pos L ≃ Site L) (S : Finset (Fin L)) :
    cubeRoute (cubeRoute f S) S = f := by
  ext ⟨j,t⟩
  simp [cubeRoute, swaps, bitSwap_twice]

theorem cubeRoute_empty (f : Pos L ≃ Site L) : cubeRoute f ∅ = f := by
  ext ⟨j,t⟩
  simp [cubeRoute, swaps, prefixBit, bitSwap]

theorem cubeRoute_insert (f : Pos L ≃ Site L) (S : Finset (Fin L))
    (a : Fin L) (ha : a ∉ S) : cubeRoute f (insert a S) = flipped (cubeRoute f S) a := by
  classical
  apply Equiv.ext
  rintro ⟨j,t⟩
  change f (bitSwap (prefixBit (insert a S) t) j,t) =
    f (bitSwap (prefixBit S t) (if t.val ≤ a.val then j else flip j),t)
  by_cases h : a.val < t.val
  · have hh : ¬t.val ≤ a.val := by omega
    rw [ite_eq_right hh, ← bitSwap_not]
    congr 3
    unfold prefixBit
    rw [Finset.filter_insert, ite_eq_left h, Finset.card_insert_of_notMem (by simp [ha])]
    apply Bool.eq_iff_iff.mpr
    simp
    omega
  · have hh : t.val ≤ a.val := by omega
    simp [prefixBit, Finset.filter_insert, h, hh]

theorem cubeRoute_parity (f : Pos L ≃ Site L) (p : parity f) (S : Finset (Fin L)) :
    parity (cubeRoute f S) := by
  exact fun j t => p (bitSwap (prefixBit S t) j) t

theorem cubeRoute_terminals {s l t r : V L} (f : Pos L ≃ Site L)
    (h : terminals s l t r f) (S : Finset (Fin L)) : terminals s l t r (cubeRoute f S) := by
  induction S using Finset.induction_on with
  | empty => simpa [cubeRoute_empty] using h
  | @insert a S ha ih => rw [cubeRoute_insert _ _ _ ha]; exact terminals_flip ih a

theorem cubeRoute_gap (f : Pos L ≃ Site L) (S : Finset (Fin L)) :
    gapOf (cubeRoute f S) = gapOf f := rfl

theorem cubeRoute_flip_good {s l t r : V L} (odd : L % 2 = 1)
    (f : Pos L ≃ Site L) (ter : terminals s l t r f) (p : parity f)
    {S : Finset (Fin L)} {a : Fin L} (ha : a ∉ S) :
    good s t (edges (cubeRoute f (insert a S))) ↔ ¬good s t (edges (cubeRoute f S)) := by
  rw [cubeRoute_insert _ _ _ ha]
  exact flip_truth odd (cubeRoute_terminals f ter S) (cubeRoute_parity f p S) a

theorem mem_flip_of_gap_ne {f : Pos L ≃ Site L} (p : parity f) {e : Edge L}
    (a : Fin L) (ne : gapOf f e ≠ a.val) :
    e ∈ edges (flipped f a) ↔ e ∈ edges f := by
  have forward : ∀ {g : Pos L ≃ Site L}, parity g → gapOf g e ≠ a.val →
      e ∈ edges g → e ∈ edges (flipped g a) := by
    intro g pg sep he
    obtain ⟨⟨j,i⟩,_,eq⟩ := Finset.mem_image.mp he
    have hi : i ≠ a := fun h => sep (by rw [← eq, gap_edge pg, h])
    let k := if i.val ≤ a.val then j else flip j
    refine Finset.mem_image.mpr ⟨(k,i), Finset.mem_univ _, ?_⟩
    rw [flip_edge g a i k hi]
    dsimp only [k]
    by_cases h : i.val ≤ a.val <;> simp [h, flip_twice, eq]
  refine ⟨fun he => ?_,forward p ne⟩
  simpa only [flipped_twice] using forward (parity_flip p a) ne he

theorem mem_cubeRoute_without (f : Pos L ≃ Site L) (p : parity f) (S : Finset (Fin L))
    (e : Edge L) (absent : ∀ a ∈ S, gapOf f e ≠ a.val) :
    e ∈ edges (cubeRoute f S) ↔ e ∈ edges f := by
  induction S using Finset.induction_on with
  | empty => rw [cubeRoute_empty]
  | @insert a S ha ih =>
    rw [cubeRoute_insert _ _ _ ha, mem_flip_of_gap_ne (cubeRoute_parity f p S) a
        (absent a (Finset.mem_insert_self _ _))]
    exact ih (fun b hb => absent b (Finset.mem_insert_of_mem hb))

theorem cubeRoute_comm_single (f : Pos L ≃ Site L) (S : Finset (Fin L)) (a : Fin L) :
    cubeRoute (flipped f a) S = flipped (cubeRoute f S) a := by
  apply Equiv.ext
  rintro ⟨j,t⟩
  change f ((if t.val ≤ a.val then bitSwap (prefixBit S t) j else flip (bitSwap (prefixBit S t) j)),t) =
    f (bitSwap (prefixBit S t) (if t.val ≤ a.val then j else flip j),t)
  by_cases h : t.val ≤ a.val <;> cases b : prefixBit S t <;> simp [h,bitSwap,flip_twice]

theorem mem_cubeRoute_at_gap (f : Pos L ≃ Site L) (p : parity f) (S : Finset (Fin L))
    (e : Edge L) (a : Fin L) (eq : gapOf f e = a.val) :
    e ∈ edges (cubeRoute f S) ↔
      if a ∈ S then e ∈ edges (flipped f a) else e ∈ edges f := by
  classical
  by_cases h : a ∈ S
  · rw [ite_eq_left h]
    have hS := Finset.insert_erase h
    conv_lhs => rw [← hS, cubeRoute_insert _ _ _ (Finset.notMem_erase _ _), ← cubeRoute_comm_single]
    refine mem_cubeRoute_without (flipped f a) (parity_flip p a) _ _ ?_
    intro b hb ne
    exact (Finset.mem_erase.mp hb).1 (Fin.ext (ne.symm.trans eq))
  · rw [ite_eq_right h]
    refine mem_cubeRoute_without f p S e ?_
    intro b hb ne
    exact h ((Fin.ext (ne.symm.trans eq) : b = a) ▸ hb)

def support (x : Fin L → Bool) : Finset (Fin L) := Finset.univ.filter (fun a => x a = true)

theorem mem_support (x : Fin L → Bool) (a : Fin L) : a ∈ support x ↔ x a = true := by
  simp [support]

def toggle (x : Fin L → Bool) (a : Fin L) := Function.update x a (!(x a))

theorem support_toggle_false (x : Fin L → Bool) (a : Fin L) (h : x a = false) :
    support (toggle x a) = insert a (support x) := by
  ext b
  rw [mem_support,Finset.mem_insert,mem_support]
  by_cases eq : b = a
  · subst b; simp [toggle,h]
  · simp [toggle,eq]

theorem good_toggle {s l t r : V L} (odd : L % 2 = 1)
    (f : Pos L ≃ Site L) (ter : terminals s l t r f) (p : parity f)
    (x : Fin L → Bool) (a : Fin L) :
    good s t (edges (cubeRoute f (support (toggle x a)))) ↔
      ¬good s t (edges (cubeRoute f (support x))) := by
  have step (y : Fin L → Bool) (h : y a = false) :
      good s t (edges (cubeRoute f (support (toggle y a)))) ↔
        ¬good s t (edges (cubeRoute f (support y))) := by
    rw [support_toggle_false y a h]
    exact cubeRoute_flip_good odd f ter p (by simp [support,h])
  cases h : x a with
  | false => exact step x h
  | true =>
    have hh : toggle x a a = false := by simp [toggle,h]
    have eq : toggle (toggle x a) a = x := by
      funext b
      by_cases e : b = a
      · subst b; simp [toggle]
      · simp [toggle,Function.update_of_ne e]
    have he := step (toggle x a) hh
    rw [eq] at he
    tauto

abbrev Probe (L : ℕ) := Bool ⊕ (Fin L × Bool)

def reply (x : Fin L → Bool) : Probe L → Bool
  | .inl b => b
  | .inr (a,b) => x a ^^ b

noncomputable def probe (f : Pos L ≃ Site L) (e : Edge L) : Probe L := by
  classical
  let base := decide (e ∈ edges f)
  if h : gapOf f e < L then
    let a : Fin L := ⟨gapOf f e,h⟩
    exact if decide (e ∈ edges (flipped f a)) = base then .inl base else .inr (a,base)
  else exact .inl base

theorem probe_gap (f : Pos L ≃ Site L) (e : Edge L) {a : Fin L} {b : Bool}
    (h : probe f e = .inr (a,b)) : a.val = gapOf f e := by
  unfold probe at h
  split at h
  · dsimp only at h
    split at h
    · simp at h
    · injection h with hh
      exact (congrArg (fun z : Fin L × Bool => z.1.val) hh).symm
  · simp at h

theorem reply_probe (f : Pos L ≃ Site L) (p : parity f) (x : Fin L → Bool) (e : Edge L) :
    decide (e ∈ edges (cubeRoute f (support x))) = reply x (probe f e) := by
  classical
  by_cases h : gapOf f e < L
  · let a : Fin L := ⟨gapOf f e,h⟩
    have mem := mem_cubeRoute_at_gap f p (support x) e a rfl
    have form : probe f e = if decide (e ∈ edges (flipped f a)) = decide (e ∈ edges f)
        then .inl (decide (e ∈ edges f)) else .inr (a,decide (e ∈ edges f)) := by
      simp [probe,h,a]
    rw [form]
    cases hx : x a <;> by_cases old : e ∈ edges f <;> by_cases new : e ∈ edges (flipped f a) <;>
      simp_all [mem_support,reply]
  · have mem := mem_cubeRoute_without f p (support x) e (fun a _ ne => h (ne ▸ a.isLt))
    simp [probe,h,reply,mem]

abbrev Member (s l t r : V L) := {D // D ∈ family s l t r}

noncomputable def route {s l t r : V L} (D : Member s l t r) := (family_route D.property).choose
theorem route_spec {s l t r : V L} (D : Member s l t r) :
    terminals s l t r (route D) ∧ parity (route D) ∧ D.val = edges (route D) :=
  (family_route D.property).choose_spec

noncomputable def move {s l t r : V L} (S : Finset (Fin L))
    (D : Member s l t r) : Member s l t r :=
  ⟨edges (cubeRoute (route D) S), route_family (cubeRoute_terminals _ (route_spec D).1 _)
    (cubeRoute_parity _ (route_spec D).2.1 _)⟩

theorem route_move {s l t r : V L} (S : Finset (Fin L)) (D : Member s l t r) :
    route (move S D) = cubeRoute (route D) S :=
  route_unique (route_spec _).1 (cubeRoute_terminals _ (route_spec D).1 _)
    (route_spec _).2.1 (cubeRoute_parity _ (route_spec D).2.1 _) (route_spec _).2.2.symm

theorem move_twice {s l t r : V L} (S : Finset (Fin L)) (D : Member s l t r) :
    move S (move S D) = D := by
  apply Subtype.ext
  change edges (cubeRoute (route (move S D)) S) = D.val
  rw [route_move,cubeRoute_twice,(route_spec D).2.2]

noncomputable def permFamily {s l t r : V L} (S : Finset (Fin L)) :
    Equiv.Perm (Member s l t r) := ⟨move S, move S, move_twice S, move_twice S⟩

theorem honest_probe {s l t r : V L} {q : ℕ}
    (ask : Fin q → (Fin q → Bool) → Edge L)
    (tr : Finset (Edge L) → Fin q → Bool)
    (honest : ∀ D i, tr D i = true ↔ ask i (tr D) ∈ D)
    (D : Member s l t r) (x : Fin L → Bool) (i : Fin q) :
    tr (move (support x) D).val i =
      reply x (probe (route D) (ask i (tr (move (support x) D).val))) := by
  rw [←reply_probe (route D) (route_spec D).2.1]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact honest (move (support x) D).val i

theorem good_move {s l t r : V L} (odd : L % 2 = 1)
    (D : Member s l t r) (x : Fin L → Bool) (a : Fin L) :
    good s t (move (support (toggle x a)) D).val ↔ ¬good s t (move (support x) D).val :=
  good_toggle odd (route D) (route_spec D).1 (route_spec D).2.1 x a

end RouteCube

open scoped Classical

namespace QueryBridge

variable {E : Type} {q L : ℕ}

/-- The first affirmative probe of a bit occurs on a previously unseen edge. -/
theorem firstYesBound (ask : Fin q → AdaptiveCube.Tr q → E)
    (probe : E → AdaptiveCube.Probe L) (v : AdaptiveCube.Tr q) :
    (AdaptiveCube.firstYes (fun i a => probe (ask i a)) v).card ≤
      (Finset.univ.filter (QueryDiscoveries.fresh ask v)).card := by
  classical
  let f := fun i : Fin q => match probe (ask i v) with
    | Sum.inl _ => none
    | Sum.inr (k,_) => some k
  let times := Finset.univ.filter (QueryDiscoveries.fresh ask v)
  have sub : (AdaptiveCube.firstYes (fun i a => probe (ask i a)) v).image some ⊆ times.image f := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨i,b,atI,fst,yes⟩ := (Finset.mem_filter.mp hk).2
    have eq : probe (ask i v) = Sum.inr (k,b) := atI
    refine Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,yes,?_⟩,?_⟩
    · intro j lt same
      exact fst j lt b ((congrArg probe same).trans eq)
    · simp [f,eq]
  calc
    _ = ((AdaptiveCube.firstYes (fun i a => probe (ask i a)) v).image some).card :=
      (Finset.card_image_of_injective _ (Option.some_injective _)).symm
    _ ≤ (times.image f).card := Finset.card_le_card sub
    _ ≤ _ := Finset.card_image_le

theorem card_on_family {α : Type} (F : Finset α) (P : α → Prop) :
    ((Finset.univ : Finset F).filter (fun x => P x.val)).card = (F.filter P).card := by
  classical
  apply Finset.card_bij (fun x _ => x.val)
  · intro x hx
    exact Finset.mem_filter.mpr ⟨x.property,(Finset.mem_filter.mp hx).2⟩
  · intro x _ y _ eq
    exact Subtype.ext eq
  · intro x hx
    obtain ⟨mem,px⟩ := Finset.mem_filter.mp hx
    exact ⟨⟨x,mem⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,px⟩,rfl⟩

open PEqualNP.Outside.L_lib_2994_aux.Paths

theorem route_heavy {h : ℕ} (s l t r : V L) (large : 8 ≤ L+1) (few : 4*h ≤ L+1)
    (ask : Fin q → AdaptiveCube.Tr q → Edge L) (tr : Finset (Edge L) → AdaptiveCube.Tr q)
    (causal : ∀ i a b, (∀ j : Fin q, j < i → a j = b j) → ask i a = ask i b)
    (honest : ∀ D i, tr D i = true ↔ ask i (tr D) ∈ D) :
    (L+1)^h * ((Finset.univ : Finset (family s l t r)).filter (fun D =>
      h ≤ (Finset.univ.filter (QueryDiscoveries.fresh ask (tr D.val))).card)).card ≤
        q.choose h * (4^h * (family s l t r).card) := by
  classical
  let P := fun D => h ≤ (Finset.univ.filter (QueryDiscoveries.fresh ask (tr D))).card
  have reindex := card_on_family (family s l t r) P
  change (L+1)^h * ((Finset.univ : Finset (family s l t r)).filter (fun D => P D.val)).card ≤ _
  have extBound (K : Finset (Edge L)) (size : K.card = h) :
      (L+1)^h * ((family s l t r).filter (K ⊆ ·)).card ≤ 4^h * (family s l t r).card := by
    have small : K.card < L := by omega
    have est := estimate s l t r large K small (by omega)
    rw [size] at est
    convert! est using 1 <;> congr!
  have base := QueryDiscoveries.heavy_bound (family s l t r) ask tr causal honest h
    ((L+1)^h) (4^h * (family s l t r).card) extBound
  calc
    _ = (L+1)^h * ((family s l t r).filter P).card := by
      congr 1
      convert! reindex using 1 <;> congr!
    _ ≤ _ := by convert! base using 1 <;> congr!

end QueryBridge

namespace QuerySeed

theorem dist_sum {α : Type} (S : Finset α) (a b : α → ℕ) :
    Nat.dist (∑ u ∈ S, a u) (∑ u ∈ S, b u) ≤ ∑ u ∈ S, Nat.dist (a u) (b u) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert u S hu ih =>
    simp only [Finset.sum_insert hu]
    unfold Nat.dist at *
    omega

theorem collect {seeds : ℕ} (H : Fin seeds → ℕ) (c d f : ℕ)
    (each : ∀ u, c * Nat.dist (2 * H u) f ≤ f * d) :
    c * Nat.dist (2 * ∑ u, H u) (seeds*f) ≤ (seeds*f)*d := by
  have add := dist_sum (Finset.univ : Finset (Fin seeds)) (fun u => 2 * H u) (fun _ => f)
  rw [← Finset.mul_sum] at add
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at add
  calc
    _ ≤ c * ∑ u, Nat.dist (2 * H u) f := Nat.mul_le_mul_left c add
    _ = ∑ u, c * Nat.dist (2 * H u) f := Finset.mul_sum ..
    _ ≤ ∑ _u : Fin seeds, f * d := Finset.sum_le_sum (fun u _ => each u)
    _ = _ := by simp [Nat.mul_assoc]

end QuerySeed

namespace RouteInstance
open PEqualNP.Outside.L_lib_2994_aux.Paths
open scoped Classical

set_option maxHeartbeats 2500000 in
theorem singleSeed {L q h : ℕ} (s l t r : V L)
    (odd : L % 2 = 1) (large : 8 ≤ L+1) (few : 4*h ≤ L+1)
    (ask : Fin q → AdaptiveCube.Tr q → Edge L) (out : AdaptiveCube.Tr q → Bool)
    (tr : Finset (Edge L) → AdaptiveCube.Tr q)
    (causal : ∀ i a b, (∀ j : Fin q, j < i → a j = b j) → ask i a = ask i b)
    (honest : ∀ D i, tr D i = true ↔ ask i (tr D) ∈ D) :
    let hits := ((family s l t r).filter (fun D => out (tr D) = true ↔ good s t D)).card
    let total := (family s l t r).card
    2^L*(L+1)^h*((2*hits-total)+(total-2*hits)) ≤
      total*(2^L*q.choose h*4^h + (L+1)^h*(∑ i ∈ Finset.range h, L.choose i)) := by
  classical
  let α := RouteCube.Member s l t r
  let order (x : AdaptiveCube.X L) : Equiv.Perm α := RouteCube.permFamily (RouteCube.support x)
  let hist (D : α) := tr D.val
  let wins (D : Finset (Edge L)) := out (tr D) = true ↔ good s t D
  let truth (D : α) := good s t D.val
  let test (D : α) (i : Fin q) (v : AdaptiveCube.Tr q) := RouteCube.probe (RouteCube.route D) (ask i v)
  let heavy (D : α) := h ≤ (Finset.univ.filter (QueryDiscoveries.fresh ask (hist D))).card
  have test_causal : ∀ D i u v, (∀ j : Fin q, j < i → u j = v j) → test D i u = test D i v := by
    intro D i u v eq
    exact congrArg (RouteCube.probe (RouteCube.route D)) (causal i u v eq)
  have honest_test : ∀ D x i, hist (order x D) i = AdaptiveCube.reply x (test D i (hist (order x D))) :=
    fun D x i => RouteCube.honest_probe ask tr honest D x i
  have toggle_truth : ∀ D x k, truth (order (AdaptiveCube.toggle x k) D) ↔ ¬truth (order x D) :=
    fun D x k => RouteCube.good_move odd D x k
  have small : ∀ D x, ¬heavy (order x D) →
      (AdaptiveCube.firstYes (test D) (hist (order x D))).card < h := by
    intro D x light
    exact lt_of_le_of_lt (QueryBridge.firstYesBound ask (RouteCube.probe (RouteCube.route D)) _)
      (Nat.lt_of_not_ge light)
  have size : Fintype.card α = (family s l t r).card := Fintype.card_coe _
  have high : (L+1)^h*(Finset.univ.filter heavy).card ≤ Fintype.card α*(q.choose h*4^h) := by
    rw [size]
    calc
      _ ≤ q.choose h*(4^h*(family s l t r).card) := QueryBridge.route_heavy s l t r large few ask tr causal honest
      _ = _ := by ac_rfl
  have hc : @Finset.filter α heavy (fun a => Classical.propDecidable (heavy a)) Finset.univ =
      Finset.univ.filter heavy := by ext d; simp
  have est := AdaptiveCube.aggregate order hist truth out h (L+1) heavy test
    test_causal honest_test toggle_truth small (by rw [hc]; exact high)
  have reindex : ((Finset.univ : Finset α).filter (fun D => wins D.val)).card =
      ((family s l t r).filter (fun D => out (tr D) = true ↔ good s t D)).card := by
    convert! QueryBridge.card_on_family (family s l t r) wins using 1 <;>
      apply congrArg Finset.card <;> ext d <;> simp [wins]
    exact fun _ => Finset.mem_attach _ _
  change 2^L*(L+1)^h*((2*((Finset.univ : Finset α).filter (fun D => wins D.val)).card-Fintype.card α)+
      (Fintype.card α-2*((Finset.univ : Finset α).filter (fun D => wins D.val)).card)) ≤ _ at est
  rw [size,reindex] at est
  exact est

end RouteInstance

end PEqualNP.Outside.L_lib_2994_aux

open PEqualNP.Outside.L_lib_2994_aux
open PEqualNP.Outside.L_lib_2994_aux.Paths in
set_option maxHeartbeats 3500000 in
theorem PEqualNP.Outside.L_lib_2994 : letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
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
  ∀ q h seeds : ℕ, 8 ≤ n → 0 < h → 4*h ≤ n → 0 < seeds →
  let U := Fin seeds
  let Tr := Fin q → Bool
  ∀ (ask : U → Fin q → Tr → E) (out : U → Tr → Bool)
    (tr : U → Finset E → Tr),
    (∀ u i a b, (∀ j : Fin q, j < i → a j = b j) → ask u i a = ask u i b) →
    (∀ u D i, tr u D i = true ↔ ask u i (tr u D) ∈ D) →
    let hits := ∑ u : U, (F.filter (fun D => out u (tr u D) = true ↔ good D)).card
    let total := seeds*F.card
    2^len*n^h*((2*hits-total)+(total-2*hits)) ≤
      total*(2^len*(q.choose h)*4^h + n^h*(∑ i ∈ Finset.range h, len.choose i)) := by
  intro m len n VV E s l t r _ _ F ok q h seeds large _ few _ U Tr ask out tr causal honest hits total
  classical
  have F_eq : F = family s l t r := by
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
  dsimp only [hits,total]
  rw [F_eq]
  let H := fun u : U => ((family s l t r).filter (fun D => out u (tr u D) = true ↔ good s t D)).card
  have odd : len % 2 = 1 := by dsimp [len]; omega
  have each (u : U) :
      (2^len*n^h) * Nat.dist (2*H u) (family s l t r).card ≤
        (family s l t r).card * (2^len*q.choose h*4^h + n^h*(∑ i ∈ Finset.range h,len.choose i)) := by
    unfold Nat.dist
    convert! RouteInstance.singleSeed s l t r odd large few (ask u) (out u) (tr u) (causal u) (honest u) using 1 <;> congr!
  have allSeeds := QuerySeed.collect H _ _ _ each
  unfold Nat.dist at allSeeds
  convert! allSeeds using 1 <;> congr!
