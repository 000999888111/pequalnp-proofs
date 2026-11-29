import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Relation
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.CongrExclamation
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto


namespace PEqualNP.Outside.L_lib_2957.Layout

abbrev Lane := Fin 4

def a : Lane → Lane := ![0, 3, 2, 1]
def b : Lane → Lane := ![1, 0, 3, 2]
def j : Lane → Lane := ![2, 3, 0, 1]

def select (pick : Bool) (perm : Lane → Lane) (i : Lane) : Lane :=
  if pick then perm i else i

def block (x y : Bool) (i : Lane) : Lane :=
  select y b (select x a (select y b (select x a i)))

theorem block_eq : ∀ x y i, block x y i = select (x && y) j i := by decide

theorem j_inv : ∀ i, j (j i) = i := by decide

def shift (count : ℕ) (i : Lane) : Lane := if count % 2 = 0 then i else j i

theorem shift_add (m n : ℕ) (i : Lane) : shift m (shift n i) = shift (m+n) i := by
  unfold shift
  split <;> split <;> split <;> first | omega | rfl | exact j_inv i

theorem select_eq_shift (pick : Bool) (i : Lane) : select pick j i = shift pick.toNat i := by
  cases pick <;> rfl

def edge {V : Type*} (D : Finset (V × V)) (u v : V ⊕ V) : Prop :=
  ∃ e ∈ D, u = .inl e.1 ∧ v = .inr e.2

abbrev Connected {V : Type*} (D : Finset (V × V)) := Relation.EqvGen (edge D)

def Good {V : Type*} (D : Finset (V × V)) (s t : V) : Prop :=
  ∃ (c p : Fin 3) (l r : V → Fin 3), c ≠ p ∧ l s ≠ p ∧ r t ≠ p ∧
    (∀ i, l i ≠ c ∧ r i ≠ c) ∧ ∀ e ∈ D, l e.1 ≠ r e.2

private theorem opposite : ∀ (c p u v : Fin 3), c ≠ p → u ≠ c → v ≠ c →
    u ≠ v → (u = p ↔ v ≠ p) := by decide

theorem good_iff {V : Type*} (D : Finset (V × V)) (s t : V) :
    Good D s t ↔ ¬Connected D (.inl s) (.inr t) := by
  classical
  constructor
  · rintro ⟨c,p,l,r,hcp,hs,ht,hc,hd⟩ h
    let phase : V ⊕ V → Prop := Sum.elim (fun u => l u = p) (fun v => r v ≠ p)
    have preserves {u v} (hv : Connected D u v) : phase u ↔ phase v := by
      induction hv with
      | rel u v e =>
        obtain ⟨⟨i,j⟩, he, rfl, rfl⟩ := e
        exact opposite c p (l i) (r j) hcp (hc i).1 (hc j).2 (hd _ he)
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
    exact hs ((preserves h).mpr ht)
  · intro disconnected
    let reach := Connected D (.inl s)
    let l : V → Fin 3 := fun u => if reach (.inl u) then 2 else 1
    let r : V → Fin 3 := fun v => if reach (.inr v) then 1 else 2
    have here : reach (.inl s) := .refl _
    refine ⟨0, 1, l, r, by decide, by simp [l,here], by simp [r,reach,disconnected], ?_, ?_⟩
    · intro u
      constructor <;> simp [l,r] <;> split <;> decide
    · rintro ⟨i,j⟩ he
      have link : Connected D (.inl i) (.inr j) := .rel _ _ ⟨(i,j),he,rfl,rfl⟩
      have iff : reach (.inl i) ↔ reach (.inr j) :=
        ⟨fun h => .trans _ _ _ h link, fun h => .trans _ _ _ h (.symm _ _ link)⟩
      unfold l r
      by_cases h : reach (.inl i) <;> simp_all

section Paths

variable {V : Type*} {L : ℕ}

def Along (u v : V ⊕ V) (e : V × V) : Prop :=
  (u = .inl e.1 ∧ v = .inr e.2) ∨ (u = .inr e.2 ∧ v = .inl e.1)

structure Paths (V : Type*) (L : ℕ) where
  walk : Fin 2 × Fin (L+1) → V ⊕ V
  unique : Function.Injective walk
  step : Fin 2 × Fin L → V × V
  joins : ∀ (p : Fin 2) (i : Fin L), Along (walk (p,i.castSucc)) (walk (p,i.succ)) (step (p,i))

namespace Paths

variable (paths : Paths V L)

noncomputable def edges : Finset (V × V) := by
  classical exact Finset.univ.image paths.step

private theorem endpoints {u v u' v' : V ⊕ V} {e : V × V}
    (h : Along u v e) (h' : Along u' v' e) :
    (u = u' ∧ v = v') ∨ (u = v' ∧ v = u') := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases h' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp

theorem step_injective : Function.Injective paths.step := by
  rintro ⟨p,i⟩ ⟨q,j⟩ h
  have h₁ := paths.joins p i
  rw [h] at h₁
  rcases endpoints h₁ (paths.joins q j) with ⟨l,r⟩ | ⟨l,r⟩
  · have eq := paths.unique l
    simp only [Prod.mk.injEq] at eq
    exact Prod.ext eq.1 (Fin.ext (congrArg (fun z : Fin (L+1) => z.val) eq.2))
  · have one := congrArg (fun z : Fin 2 × Fin (L+1) => z.2.val) (paths.unique l)
    have two := congrArg (fun z : Fin 2 × Fin (L+1) => z.2.val) (paths.unique r)
    simp at one two
    omega

theorem card_edges : paths.edges.card = 2 * L := by
  classical
  simp [edges, Finset.card_image_of_injective _ paths.step_injective]

theorem step_mem (p : Fin 2) (i : Fin L) : paths.step (p,i) ∈ paths.edges := by
  classical exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem adjacent (p : Fin 2) (i : Fin L) :
    Connected paths.edges (paths.walk (p,i.castSucc)) (paths.walk (p,i.succ)) := by
  have link : Connected paths.edges (.inl (paths.step (p,i)).1) (.inr (paths.step (p,i)).2) :=
    .rel _ _ ⟨_,paths.step_mem p i,rfl,rfl⟩
  rcases paths.joins p i with ⟨h,k⟩ | ⟨h,k⟩ <;> rw [h,k]
  · exact link
  · exact .symm _ _ link

theorem path_connected (p : Fin 2) (i j : Fin (L+1)) :
    Connected paths.edges (paths.walk (p,i)) (paths.walk (p,j)) := by
  have from_zero (idx : Fin (L+1)) :
      Connected paths.edges (paths.walk (p,0)) (paths.walk (p,idx)) := by
    induction idx using Fin.induction with
    | zero => exact .refl _
    | succ j ih => exact .trans _ _ _ ih (paths.adjacent p j)
  exact .trans _ _ _ (.symm _ _ (from_zero i)) (from_zero j)

theorem connected_iff (p q : Fin 2) (i j : Fin (L+1)) :
    Connected paths.edges (paths.walk (p,i)) (paths.walk (q,j)) ↔ p = q := by
  constructor
  · intro h
    let onPath : V ⊕ V → Prop := fun u => ∃ z : Fin (L+1), paths.walk (p,z) = u
    have edge_preserves {v w} (hvw : edge paths.edges v w) : onPath v ↔ onPath w := by
      classical
      obtain ⟨e,he,rfl,rfl⟩ := hvw
      obtain ⟨⟨r,i⟩,_,rfl⟩ := Finset.mem_image.mp he
      have eqPath (a b : Fin (L+1)) : onPath (paths.walk (r,a)) ↔ onPath (paths.walk (r,b)) := by
        constructor <;> rintro ⟨z,hz⟩
        · have eq : p = r := congrArg Prod.fst (paths.unique hz)
          exact ⟨b, by rw [eq]⟩
        · have eq : p = r := congrArg Prod.fst (paths.unique hz)
          exact ⟨a, by rw [eq]⟩
      rcases paths.joins r i with ⟨ha,hb⟩ | ⟨ha,hb⟩
      · rw [← ha, ← hb]
        apply eqPath
      · rw [← ha, ← hb]
        apply eqPath
    have stable {u v} (h : Connected paths.edges u v) : onPath u ↔ onPath v := by
      induction h with
      | rel _ _ he => exact edge_preserves he
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih jh => exact ih.trans jh
    obtain ⟨z,hz⟩ := (stable h).mp ⟨i,rfl⟩
    exact congrArg Prod.fst (paths.unique hz)
  · rintro rfl
    exact paths.path_connected p i j

theorem good_endpoints (s t : V) (p q : Fin 2) (i j : Fin (L+1))
    (hs : paths.walk (p,i) = .inl s) (ht : paths.walk (q,j) = .inr t) :
    Good paths.edges s t ↔ p ≠ q := by
  rw [good_iff, ← hs, ← ht, paths.connected_iff]

noncomputable def degree (D : Finset (V × V)) (v : V ⊕ V) : ℕ := by
  classical exact (D.filter fun e => Sum.inl e.1 = v ∨ Sum.inr e.2 = v).card

private theorem incident (q : Fin 2) (k : Fin L) (v : V ⊕ V) :
    (Sum.inl (paths.step (q,k)).1 = v ∨ Sum.inr (paths.step (q,k)).2 = v) ↔
    (paths.walk (q,k.castSucc) = v ∨ paths.walk (q,k.succ) = v) := by
  rcases paths.joins q k with ⟨h,h'⟩ | ⟨h,h'⟩ <;> simp [h,h',or_comm]

open scoped Classical in
theorem degree_indices (v : V ⊕ V) :
    degree paths.edges v = (Finset.univ.filter (fun z : Fin 2 × Fin L =>
      paths.walk (z.1,z.2.castSucc) = v ∨ paths.walk (z.1,z.2.succ) = v)).card := by
  classical
  unfold degree edges
  rw [Finset.filter_image, Finset.card_image_of_injective _ paths.step_injective]
  congr 1
  ext ⟨q,k⟩
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using paths.incident q k v

private theorem count_with (p : Fin 2) (i : Fin (L+1)) :
    (Finset.univ.filter fun z : Fin 2 × Fin L =>
      (z.1,z.2.castSucc) = (p,i) ∨ (z.1,z.2.succ) = (p,i)).card =
      (if i.val < L then 1 else 0) + (if 0 < i.val then 1 else 0) := by
  classical
  let start : Finset (Fin 2 × Fin L) := if h : i.val < L then {(p,⟨i.val,h⟩)} else ∅
  let stop : Finset (Fin 2 × Fin L) := if h : 0 < i.val then {(p,⟨i.val-1,by omega⟩)} else ∅
  have start_mem (q : Fin 2) (k : Fin L) : (q,k) ∈ start ↔ (q,k.castSucc) = (p,i) := by
    dsimp [start]
    split <;> simp only [Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc, Finset.notMem_empty, false_iff]; omega
  have stop_mem (q : Fin 2) (k : Fin L) : (q,k) ∈ stop ↔ (q,k.succ) = (p,i) := by
    dsimp [stop]
    split <;> simp only [Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff, Fin.val_succ, Finset.notMem_empty, false_iff] <;> omega
  have total : (Finset.univ.filter fun z : Fin 2 × Fin L =>
      (z.1,z.2.castSucc) = (p,i) ∨ (z.1,z.2.succ) = (p,i)) = start ∪ stop := by
    ext ⟨q,k⟩
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union,start_mem,stop_mem]
  rw [total, Finset.card_union_of_disjoint]
  · dsimp [start,stop]; split <;> split <;> simp_all
  · rw [Finset.disjoint_left]
    rintro ⟨q,k⟩ ha hb
    have l := congrArg (fun z : Fin 2 × Fin (L+1) => z.2.val) ((start_mem q k).mp ha)
    have r := congrArg (fun z : Fin 2 × Fin (L+1) => z.2.val) ((stop_mem q k).mp hb)
    simp at l r
    omega

theorem degree_on (p : Fin 2) (i : Fin (L+1)) :
    degree paths.edges (paths.walk (p,i)) =
      (if i.val < L then 1 else 0) + (if 0 < i.val then 1 else 0) := by
  classical
  rw [paths.degree_indices, ← count_with p i]
  congr 1
  ext ⟨q,k⟩
  simp [paths.unique.eq_iff]

theorem degree_off (v : V ⊕ V) (h : v ∉ Set.range paths.walk) : degree paths.edges v = 0 := by
  classical
  rw [paths.degree_indices, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  rintro ⟨q,k⟩ he
  rcases (Finset.mem_filter.mp he).2 with d | d
  · exact h ⟨_,d⟩
  · exact h ⟨_,d⟩

end Paths

end Paths

section Layout

abbrev Venue (D : ℕ) := (Lane × Fin (D+1)) ⊕ (Bool ⊕ Fin (2*D+4))

def position (D : ℕ) (v : Venue D) : Fin 2 × ℕ :=
  match v with
  | .inl (p,r) => if p = 0 then (0,r.val) else if p = 1 then (0,2*D+2-r.val)
      else if p = 2 then (1,r.val) else (0,2*D+4+r.val)
  | .inr (.inl false) => (0,D+1)
  | .inr (.inl true) => (0,2*D+3)
  | .inr (.inr r) => (1,D+1+r.val)

def weave (D : ℕ) (z : Fin 2 × Fin (3*D+5)) : Venue D :=
  let t := z.2.val
  if z.1 = 0 then
    if h : t ≤ D then .inl (0,⟨t,by omega⟩)
    else if heq : t = D+1 then .inr (.inl false)
    else if h : t ≤ 2*D+2 then .inl (1,⟨2*D+2-t,by omega⟩)
    else if heq : t = 2*D+3 then .inr (.inl true)
    else .inl (3,⟨t-(2*D+4),by dsimp [t] at *; omega⟩)
  else if h : t ≤ D then .inl (2,⟨t,by omega⟩)
  else .inr (.inr ⟨t-D-1,by dsimp [t] at *; omega⟩)

theorem position_weave (D : ℕ) (z : Fin 2 × Fin (3*D+5)) :
    position D (weave D z) = (z.1,z.2.val) := by
  rcases z with ⟨q,t⟩
  fin_cases q <;> simp only [weave] <;> split_ifs <;>
    simp_all [position, Fin.isValue] <;> omega

theorem weave_injective (D : ℕ) : Function.Injective (weave D) := by
  intro z z' h
  have same := congrArg (position D) h
  rw [position_weave,position_weave] at same
  exact Prod.ext (congrArg (fun z : Fin 2 × ℕ => z.1) same) (Fin.ext (congrArg (fun z : Fin 2 × ℕ => z.2) same))

theorem weave_bijective (D : ℕ) : Function.Bijective (weave D) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨weave_injective D, ?_⟩
  simp [Venue, Lane, Fintype.card_sum, Fintype.card_prod]
  omega

theorem weave_long_start (D : ℕ) : weave D (0,0) = .inl (0,0) := by simp [weave]
theorem weave_short_start (D : ℕ) : weave D (1,0) = .inl (2,0) := by simp [weave]

theorem weave_long_end (D : ℕ) :
    weave D (0,Fin.last (3*D+4)) = .inl (3,Fin.last D) := by
  unfold weave
  simp only [Fin.val_last]
  split_ifs <;> simp_all [Fin.ext_iff] <;> omega

theorem weave_short_end (D : ℕ) :
    weave D (1,Fin.last (3*D+4)) = .inr (.inr (Fin.last (2*D+3))) := by
  unfold weave
  simp only [Fin.val_last]
  split_ifs <;> simp_all [Fin.ext_iff] <;> omega

end Layout

-- The path layout is adapted from L-lib-2934, public proof PR #66867.
-- A program now takes an arbitrary permutation at every stage.
def run (σ : ℕ→Equiv.Perm Lane) : ℕ→Lane→Lane
  | 0,p => p
  | n+1,p => σ n (run σ n p)

structure Input (k : ℕ) where
  perm : ℕ→Equiv.Perm Lane
  count : ℕ
  endAt : ∀ p,run perm (k+1) p=shift count p

def switch {k : ℕ} (x _y : Input k) (n : ℕ) := x.perm n
def travel {k : ℕ} (x _y : Input k) (n : ℕ) := run x.perm n
theorem travel_bijective {k : ℕ} (x y : Input k) (t : ℕ) : Function.Bijective (travel x y t) := by
  induction t with
  | zero => exact Function.bijective_id
  | succ t ih => exact (x.perm t).bijective.comp ih
theorem travel_all {k : ℕ} (x y : Input k) (p : Lane) : travel x y (k+1) p=shift x.count p := x.endAt p
end PEqualNP.Outside.L_lib_2957.Layout

namespace PEqualNP.Outside.L_lib_2957.Layout

abbrev levels (k : ℕ) := k+1
abbrev dist (k : ℕ) := 2*levels k+1

inductive Port (k : ℕ)
  | wire (t : Fin (levels k)) (p : Lane)
  | terminal (p : Lane)
  | cap
  | tail (i : Fin (dist k+2))
  deriving DecidableEq, Fintype

abbrev Vertex (k : ℕ) := Port k ⊕ Port k
abbrev Cell (k : ℕ) := Port k × Port k

def rank {k : ℕ} : Vertex k → Venue (dist k)
  | .inl (.wire t p) => .inl (p,⟨2*t.val+2,by have := t.isLt; unfold dist; omega⟩)
  | .inr (.wire t p) => .inl (p,⟨2*t.val+1,by have := t.isLt; unfold dist; omega⟩)
  | .inl (.terminal p) => .inl (p,0)
  | .inr (.terminal p) => .inl (p,Fin.last _)
  | .inl .cap => .inr (.inl false)
  | .inr .cap => .inr (.inl true)
  | .inl (.tail i) => .inr (.inr ⟨2*i.val,by have := i.isLt; omega⟩)
  | .inr (.tail i) => .inr (.inr ⟨2*i.val+1,by have := i.isLt; omega⟩)

def unrank {k : ℕ} : Venue (dist k) → Vertex k
  | .inl (p,r) =>
    if h₀ : r.val = 0 then .inl (.terminal p)
    else if hD : r.val = dist k then .inr (.terminal p)
    else if h : r.val % 2=1 then .inr (.wire ⟨r.val/2,by have := r.isLt; unfold dist at *; omega⟩ p)
    else .inl (.wire ⟨(r.val-1)/2,by have := r.isLt; unfold dist at *; omega⟩ p)
  | .inr (.inl false) => .inl .cap
  | .inr (.inl true) => .inr .cap
  | .inr (.inr i) => if i.val % 2=0 then
      .inl (.tail ⟨i.val/2,by have := i.isLt; omega⟩)
    else .inr (.tail ⟨i.val/2,by have := i.isLt; omega⟩)

theorem rank_unrank {k : ℕ} (v : Venue (dist k)) : rank (unrank v) = v := by
  rcases v with ⟨p,r⟩ | (b | r)
  · simp only [unrank]; split_ifs <;> simp_all only [rank, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_zero, Fin.val_last, true_and] <;> omega
  · cases b <;> rfl
  · simp only [unrank]; split_ifs <;> simp_all only [rank, Sum.inr.injEq, Fin.ext_iff] <;> omega

theorem unrank_rank {k : ℕ} (v : Vertex k) : unrank (rank v) = v := by
  rcases v with v | v <;> cases v with
  | wire t p => have h := t.isLt; simp only [rank,unrank]; split_ifs <;> simp_all only [dist, Sum.inl.injEq, Sum.inr.injEq, Port.wire.injEq, and_true, Fin.ext_iff] <;> omega
  | terminal p => simp [rank,unrank,dist]
  | cap => rfl
  | tail i => first | (simp [rank,unrank,Fin.ext_iff]; done) | (simp [rank,unrank,Fin.ext_iff]; omega)

def startLane {k : ℕ} (x y : Input k) : Lane → Lane :=
  shift (x.count)

theorem shift_inv (n : ℕ) (p : Lane) : shift n (shift n p) = p := by
  unfold shift
  split <;> simp_all [j_inv]

theorem start_inj {k : ℕ} (x y : Input k) : Function.Injective (startLane x y) :=
  Function.LeftInverse.injective (g := startLane x y) fun p => shift_inv _ p

def moved {k : ℕ} (x y : Input k) : Venue (dist k) → Venue (dist k)
  | .inl (p,r) => .inl (travel x y (r.val/2) (startLane x y p),r)
  | .inr u => .inr u

theorem moved_inj {k : ℕ} (x y : Input k) : Function.Injective (moved x y) := by
  rintro (⟨p,r⟩ | u) (⟨q,z⟩ | v) h <;> simp only [moved,Sum.inl.injEq,Prod.mk.injEq,Sum.inr.injEq,reduceCtorEq] at h ⊢
  · obtain ⟨h,rfl⟩ := h
    exact ⟨start_inj x y ((travel_bijective x y _).1 h),rfl⟩
  assumption

def gridNode {k : ℕ} (x y : Input k) (v : Venue (dist k)) : Vertex k := unrank (moved x y v)

theorem gridNode_inj {k : ℕ} (x y : Input k) : Function.Injective (gridNode x y) :=
  (Function.LeftInverse.injective (fun v => rank_unrank v)).comp (moved_inj x y)

theorem moved_last {k : ℕ} (x y : Input k) (p : Lane) :
    gridNode x y (.inl (p,Fin.last _)) = .inr (.terminal p) := by
  have half : dist k / 2 = levels k := by unfold dist; omega
  simp [gridNode,moved,unrank,half,levels,travel_all,startLane,shift_inv,dist]

theorem moved_first {k : ℕ} (x y : Input k) (p : Lane) :
    gridNode x y (.inl (p,0)) = .inl (.terminal (startLane x y p)) := by
  simp [gridNode,moved,unrank,travel,run]

end PEqualNP.Outside.L_lib_2957.Layout

namespace PEqualNP.Outside.L_lib_2957.Layout

abbrev FixedIndex (k : ℕ) := Lane ⊕ ((Fin (levels k) × Lane) ⊕ (Lane ⊕ (Unit ⊕ (Fin (dist k+2) ⊕ Fin (dist k+1)))))

def exitPort {k : ℕ} (t : Fin (levels k)) (p : Lane) : Port k :=
  if h : t.val+1 < levels k then .wire ⟨t.val+1,h⟩ p else .terminal p

def fixedEdge {k : ℕ} : FixedIndex k → Cell k
  | .inl p => (.terminal p,.wire 0 p)
  | .inr (.inl (t,p)) => (.wire t p,exitPort t p)
  | .inr (.inr (.inl b)) =>
    ![(.cap,.terminal 0),(.cap,.terminal 1),(.terminal 1,.cap),(.terminal 3,.cap)] b
  | .inr (.inr (.inr (.inl _))) => (.tail 0,.terminal 2)
  | .inr (.inr (.inr (.inr (.inl i)))) => (.tail i,.tail i)
  | .inr (.inr (.inr (.inr (.inr i)))) => (.tail i.succ,.tail i.castSucc)

def fixed (k : ℕ) : Finset (Cell k) := Finset.univ.image fixedEdge

def dynamic {k : ℕ} (x y : Input k) (z : Fin (levels k) × Lane) : Cell k :=
  (.wire z.1 (switch x y z.1.val z.2),.wire z.1 z.2)

def raw {k : ℕ} (x y : Input k) : Finset (Cell k) := fixed k ∪ Finset.univ.image (dynamic x y)
theorem raw_eq {k : ℕ} (x y : Input k) : raw x y=fixed k ∪ Finset.univ.image (dynamic x y) := rfl
theorem raw_card_le {k : ℕ} (x y : Input k) : (raw x y).card ≤ 2*(3*dist k+4) := by
  rw [raw_eq]
  have bound := Finset.card_union_le (fixed k) (Finset.univ.image (dynamic x y))
  have left := Finset.card_image_le (s := (Finset.univ : Finset (FixedIndex k))) (f := fixedEdge)
  have right := Finset.card_image_le (s := Finset.univ) (f := dynamic x y)
  change (fixed k).card ≤ _ at left
  simp only [FixedIndex,Lane,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,Finset.card_univ] at left right
  unfold dist at *
  omega

end PEqualNP.Outside.L_lib_2957.Layout

namespace PEqualNP.Outside.L_lib_2957.Layout

theorem position_inj (D : ℕ) : Function.Injective (position D) := by
  rintro v w eq
  obtain ⟨z,rfl⟩ := (weave_bijective D).2 v
  obtain ⟨u,rfl⟩ := (weave_bijective D).2 w
  rw [position_weave,position_weave] at eq
  congr 1
  exact Prod.ext (congrArg (fun z : Fin 2 × ℕ => z.1) eq) (Fin.ext (congrArg (fun z : Fin 2 × ℕ => z.2) eq))

set_option maxHeartbeats 1000000 in
theorem weave_adjacent {D : ℕ} (R : Venue D → Venue D → Prop) (sym : ∀ {a b}, R a b → R b a)
    (track : ∀ (p : Lane) (i : Fin D), R (.inl (p,i.castSucc)) (.inl (p,i.succ)))
    (cap0 : R (.inl (0,Fin.last D)) (.inr (.inl false)))
    (cap1 : R (.inl (1,Fin.last D)) (.inr (.inl false)))
    (capA : R (.inl (1,0)) (.inr (.inl true)))
    (capB : R (.inl (3,0)) (.inr (.inl true)))
    (tail0 : R (.inl (2,Fin.last D)) (.inr (.inr 0)))
    (tail : ∀ i : Fin (2*D+3), R (.inr (.inr i.castSucc)) (.inr (.inr i.succ)))
    (p : Fin 2) (i : Fin (3*D+4)) :
    R (weave D (p,i.castSucc)) (weave D (p,i.succ)) := by
  fin_cases p
  · by_cases ha : i.val < D
    · convert track 0 ⟨i.val,ha⟩ using 1 <;> (apply position_inj _; rw [position_weave]; norm_num [position,Fin.ext_iff])
    by_cases hb : i.val = D
    · convert cap0 using 1 <;> (apply position_inj _; rw [position_weave]; norm_num [position,Fin.ext_iff]; omega)
    by_cases hc : i.val = D+1
    · convert sym cap1 using 1 <;> (apply position_inj _; rw [position_weave]; norm_num [position,Fin.ext_iff]; omega)
    by_cases hd : i.val < 2*D+2
    · convert sym (track 1 ⟨2*D+1-i.val,by omega⟩) using 1 <;> (apply position_inj _; rw [position_weave]; norm_num [position,Fin.ext_iff]; omega)
    by_cases he : i.val = 2*D+2
    · convert capA using 1 <;> (apply position_inj _; rw [position_weave]; norm_num [position,Fin.ext_iff]; omega)
    by_cases hf : i.val = 2*D+3
    · convert sym capB using 1 <;> (apply position_inj _; rw [position_weave]; norm_num [position,Fin.ext_iff]; omega)
    convert track 3 ⟨i.val-(2*D+4),by have := i.isLt; omega⟩ using 1 <;> (apply position_inj _; rw [position_weave]; norm_num [position,Fin.ext_iff]; omega)
  · by_cases ha : i.val < D
    · convert track 2 ⟨i.val,ha⟩ using 1 <;> (apply position_inj _; rw [position_weave]; norm_num [position,Fin.ext_iff])
    by_cases hb : i.val = D
    · convert tail0 using 1 <;> (apply position_inj _; rw [position_weave]; norm_num [position,Fin.ext_iff]; omega)
    convert tail ⟨i.val-(D+1),by have := i.isLt; omega⟩ using 1 <;> (apply position_inj _; rw [position_weave]; norm_num [position,Fin.ext_iff]; omega)

end PEqualNP.Outside.L_lib_2957.Layout

namespace PEqualNP.Outside.L_lib_2957.Layout

def bankDegree {k : ℕ} (v : Vertex k) : ℕ :=
  if v = .inl (.terminal 0) ∨ v = .inl (.terminal 2) ∨ v = .inr (.terminal 3) ∨
     v = .inr (.tail (Fin.last (dist k+1))) then 1 else 2

theorem rank_inj {k : ℕ} : Function.Injective (@rank k) :=
  Function.LeftInverse.injective unrank_rank

theorem node_in {k : ℕ} (x y : Input k) (p : Lane) (r : Fin (dist k+1)) (t : Fin (levels k))
    (h : r.val = 2*t.val+1) :
    gridNode x y (.inl (p,r)) = .inr (.wire t (travel x y t.val (startLane x y p))) := by
  apply rank_inj
  unfold gridNode
  rw [rank_unrank]
  have hr : r.val/2=t.val := by omega
  simp only [moved,rank,hr, Sum.inl.injEq,Prod.mk.injEq, true_and]; exact Fin.ext h

theorem node_out {k : ℕ} (x y : Input k) (p : Lane) (r : Fin (dist k+1)) (t : Fin (levels k))
    (h : r.val = 2*t.val+2) :
    gridNode x y (.inl (p,r)) = .inl (.wire t (travel x y (t.val+1) (startLane x y p))) := by
  apply rank_inj
  unfold gridNode
  rw [rank_unrank]
  have hr : r.val/2=t.val+1 := by omega
  simp only [moved,rank,hr, Sum.inl.injEq,Prod.mk.injEq, true_and]; exact Fin.ext h

theorem tail_left {k : ℕ} (x y : Input k) (r : Fin (2*dist k+4)) (q : Fin (dist k+2))
    (h : r.val = 2*q.val) : gridNode x y (.inr (.inr r)) = .inl (.tail q) := by
  apply rank_inj; unfold gridNode; rw [rank_unrank]
  simp [moved,rank,Fin.ext_iff,h]

theorem tail_right {k : ℕ} (x y : Input k) (r : Fin (2*dist k+4)) (q : Fin (dist k+2))
    (h : r.val = 2*q.val+1) : gridNode x y (.inr (.inr r)) = .inr (.tail q) := by
  apply rank_inj; unfold gridNode; rw [rank_unrank]
  simp [moved,rank,Fin.ext_iff,h]

def touched {k : ℕ} (x y : Input k) (v w : Vertex k) : Prop :=
  ∃ e ∈ raw x y, Along v w e

theorem touch_sym {k : ℕ} {x y : Input k} {v w : Vertex k} (h : touched x y v w) : touched x y w v := by
  obtain ⟨e,he,h⟩ := h
  exact ⟨e,he,h.elim (fun a => Or.inr ⟨a.2,a.1⟩) (fun a => Or.inl ⟨a.2,a.1⟩)⟩

theorem touch_fixed {k : ℕ} (x y : Input k) (z : FixedIndex k) :
    touched x y (.inl (fixedEdge z).1) (.inr (fixedEdge z).2) := by
  refine ⟨_, ?_, Or.inl ⟨rfl,rfl⟩⟩
  rw [raw_eq]
  exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ z))

theorem touch_switch {k : ℕ} (x y : Input k) (t : Fin (levels k)) (p : Lane) :
    touched x y (.inr (.wire t p)) (.inl (.wire t (switch x y t.val p))) := by
  refine ⟨dynamic x y (t,p),?_,Or.inr ⟨rfl,rfl⟩⟩
  rw [raw_eq]
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (t,p)))

theorem touch_track {k : ℕ} (x y : Input k) (p : Lane) (i : Fin (dist k)) :
    touched x y (gridNode x y (.inl (p,i.castSucc))) (gridNode x y (.inl (p,i.succ))) := by
  by_cases zero : i.val=0
  · have hz : i.castSucc = 0 := Fin.ext zero
    rw [hz,moved_first,node_in x y p i.succ 0 (by simp [zero])]
    exact touch_fixed x y (.inl (startLane x y p))
  by_cases odd : i.val % 2=1
  · let t : Fin (levels k) := ⟨i.val/2,by have := i.isLt; unfold dist at *; omega⟩
    have h : i.val=2*t.val+1 := by dsimp [t]; omega
    rw [node_in x y p i.castSucc t h,node_out x y p i.succ t (by simp [h])]
    exact touch_switch x y t (travel x y t.val (startLane x y p))
  · let t : Fin (levels k) := ⟨(i.val-1)/2,by have := i.isLt; unfold dist at *; omega⟩
    have h : i.val=2*t.val+2 := by dsimp [t]; omega
    rw [node_out x y p i.castSucc t h]
    let lane := travel x y (t.val+1) (startLane x y p)
    have fixed := touch_fixed x y (.inr (.inl (t,lane)))
    change touched x y (.inl (.wire t lane)) (.inr (exitPort t lane)) at fixed
    by_cases after : t.val+1 < levels k
    · let n : Fin (levels k) := ⟨t.val+1,after⟩
      rw [node_in x y p i.succ n (by change i.val+1 = 2*(t.val+1)+1; omega)]
      simpa [exitPort,after,lane,n] using fixed
    · have endt : t.val+1=levels k := by have := t.isLt; omega
      have endi : i.succ=Fin.last (dist k) := by ext; simp [dist]; omega
      rw [endi,moved_last]
      have hlane : lane = p := by
        unfold lane; rw [endt,travel_all]; exact shift_inv _ p
      change touched x y (.inl (.wire t lane)) (.inr (.terminal p))
      simpa [exitPort,after,hlane] using fixed

theorem touch_tail {k : ℕ} (x y : Input k) (i : Fin (2*dist k+3)) :
    touched x y (gridNode x y (.inr (.inr i.castSucc))) (gridNode x y (.inr (.inr i.succ))) := by
  by_cases even : i.val % 2=0
  · let u : Fin (dist k+2) := ⟨i.val/2,by have := i.isLt; omega⟩
    have h : i.val=2*u.val := by dsimp [u]; omega
    rw [tail_left x y _ u h,tail_right x y _ u (by simp [h])]
    exact touch_fixed x y (.inr (.inr (.inr (.inr (.inl u)))))
  · let u : Fin (dist k+1) := ⟨i.val/2,by have := i.isLt; omega⟩
    have h : i.val=2*u.val+1 := by dsimp [u]; omega
    rw [tail_right x y _ u.castSucc h,tail_left x y _ u.succ (by simp only [Fin.val_succ]; omega)]
    exact touch_sym (touch_fixed x y (.inr (.inr (.inr (.inr (.inr u))))))

theorem touch_all {k : ℕ} (x y : Input k) (q : Fin 2) (i : Fin (3*dist k+4)) :
    touched x y (gridNode x y (weave (dist k) (q,i.castSucc))) (gridNode x y (weave (dist k) (q,i.succ))) := by
  apply weave_adjacent (fun u v => touched x y (gridNode x y u) (gridNode x y v)) (fun h => touch_sym h)
  · exact touch_track x y
  · rw [moved_last]; exact touch_sym (touch_fixed x y (.inr (.inr (.inl 0))))
  · rw [moved_last]; exact touch_sym (touch_fixed x y (.inr (.inr (.inl 1))))
  · rw [moved_first]
    by_cases par : (x.count) % 2=0
    · simp only [startLane,shift,par,ite_true]; exact (touch_fixed x y (.inr (.inr (.inl 2))))
    · simp only [startLane,shift,par,ite_false]; exact (touch_fixed x y (.inr (.inr (.inl 3))))
  · rw [moved_first]
    by_cases par : (x.count) % 2=0
    · simp only [startLane,shift,par,ite_true]; exact (touch_fixed x y (.inr (.inr (.inl 3))))
    · simp only [startLane,shift,par,ite_false]; exact (touch_fixed x y (.inr (.inr (.inl 2))))
  · rw [moved_last,tail_left x y _ 0 (by rfl)]
    exact touch_sym (touch_fixed x y (.inr (.inr (.inr (.inl ())))))
  · exact touch_tail x y

end PEqualNP.Outside.L_lib_2957.Layout

namespace PEqualNP.Outside.L_lib_2957.Layout

noncomputable def gridPaths {k : ℕ} (x y : Input k) : Paths (Port k) (3*dist k+4) where
  walk z := gridNode x y (weave _ z)
  unique := (gridNode_inj x y).comp (weave_injective _)
  step z := (touch_all x y z.1 z.2).choose
  joins q i := (touch_all x y q i).choose_spec.2

theorem path_mem_edges {V : Type*} {L : ℕ} (p : Paths V L) (e : V × V) :
    e ∈ p.edges ↔ ∃ z, p.step z = e := by
  classical simp [Paths.edges]

theorem grid_edges {k : ℕ} (x y : Input k) : (gridPaths x y).edges = raw x y := by
  apply Finset.eq_of_subset_of_card_le
  · intro e he
    obtain ⟨⟨q,i⟩,rfl⟩ := (path_mem_edges _ _).mp he
    exact (touch_all x y q i).choose_spec.1
  · rw [Paths.card_edges]
    exact raw_card_le x y

theorem grid_surj {k : ℕ} (x y : Input k) : Function.Surjective (gridPaths x y).walk :=
  (Function.RightInverse.surjective unrank_rank).comp
    ((Finite.injective_iff_surjective.mp (moved_inj x y)).comp (weave_bijective _).2)

theorem path_first_long {k : ℕ} (x y : Input k) :
    (gridPaths x y).walk (0,0) = .inl (.terminal (startLane x y 0)) := by
  change gridNode x y (weave _ (0,0)) = _
  rw [weave_long_start,moved_first]

theorem path_first_short {k : ℕ} (x y : Input k) :
    (gridPaths x y).walk (1,0) = .inl (.terminal (startLane x y 2)) := by
  change gridNode x y (weave _ (1,0)) = _
  rw [weave_short_start,moved_first]

theorem path_last_long {k : ℕ} (x y : Input k) :
    (gridPaths x y).walk (0,Fin.last _) = .inr (.terminal 3) := by
  change gridNode x y (weave _ _) = _
  rw [weave_long_end,moved_last]

theorem path_last_short {k : ℕ} (x y : Input k) :
    (gridPaths x y).walk (1,Fin.last _) = .inr (.tail (Fin.last _)) := by
  change gridNode x y (weave _ _) = _
  rw [weave_short_end,tail_right x y _ (Fin.last _) (by simp; omega)]

theorem bank_end_iff {k : ℕ} (x y : Input k) (q : Fin 2) (i : Fin (3*dist k+5)) :
    let v := (gridPaths x y).walk (q,i)
    (v = .inl (.terminal 0) ∨ v = .inl (.terminal 2) ∨ v = .inr (.terminal 3) ∨
       v = .inr (.tail (Fin.last _))) ↔ i = 0 ∨ i = Fin.last _ := by
  let P := gridPaths x y
  change (P.walk (q,i) = _ ∨ P.walk (q,i) = _ ∨ P.walk (q,i) = _ ∨ P.walk (q,i) = _) ↔ _
  have iff : (P.walk (q,i) = P.walk (0,0) ∨ P.walk (q,i) = P.walk (1,0) ∨
      P.walk (q,i) = P.walk (0,Fin.last _) ∨ P.walk (q,i) = P.walk (1,Fin.last _)) ↔
      i = 0 ∨ i = Fin.last _ := by
    simp only [P.unique.eq_iff,Prod.mk.injEq]
    fin_cases q <;> simp
  dsimp only [P] at iff ⊢
  rw [path_first_long,path_first_short,path_last_long,path_last_short] at iff
  by_cases h : (x.count) % 2=0
  · simpa only [startLane,shift,h,ite_true] using iff
  · simp only [startLane,shift,h,ite_false] at iff
    rw [show j 0 = 2 from rfl,show j 2 = 0 from rfl] at iff
    tauto

theorem grid_degree {k : ℕ} (x y : Input k) (v : Vertex k) :
    Paths.degree (raw x y) v = bankDegree v := by
  obtain ⟨⟨q,i⟩,rfl⟩ := grid_surj x y v
  rw [← grid_edges,Paths.degree_on]
  unfold bankDegree
  simp only [show ( (gridPaths x y).walk (q,i) = .inl (.terminal 0) ∨
      (gridPaths x y).walk (q,i) = .inl (.terminal 2) ∨
      (gridPaths x y).walk (q,i) = .inr (.terminal 3) ∨
      (gridPaths x y).walk (q,i) = .inr (.tail (Fin.last _)) ) ↔ _ from bank_end_iff x y q i]
  have bounds := i.isLt
  have hlast : i = Fin.last _ ↔ i.val = 3*dist k+4 := Fin.ext_iff
  have hfirst : i = 0 ↔ i.val=0 := Fin.ext_iff
  simp only [hfirst,hlast]
  split_ifs <;> omega

theorem grid_good {k : ℕ} (x y : Input k) :
    Good (raw x y) (.terminal 0) (.tail (Fin.last (dist k+1))) ↔
      (x.count) % 2=0 := by
  rw [← grid_edges]
  by_cases h : (x.count) % 2=0
  · have first : (gridPaths x y).walk (0,0) = .inl (.terminal 0) := by
      rw [path_first_long]; simp [startLane,shift,h]
    rw [Paths.good_endpoints (gridPaths x y) _ _ 0 1 0 (Fin.last _) first (path_last_short x y)]
    simp [h]
  · have first : (gridPaths x y).walk (1,0) = .inl (.terminal 0) := by
      rw [path_first_short]; simp [startLane,shift,h,j]
    rw [Paths.good_endpoints (gridPaths x y) _ _ 1 1 0 (Fin.last _) first (path_last_short x y)]
    simp [h]

theorem abstract_graph {k : ℕ} (x y : Input k) : ∃ paths : Paths (Port k) (3*dist k+4),
    paths.edges = raw x y ∧ (∀ v, Paths.degree (raw x y) v = bankDegree v) ∧
    (Good (raw x y) (.terminal 0) (.tail (Fin.last (dist k+1))) ↔
      (x.count) % 2=0) :=
  ⟨gridPaths x y,grid_edges x y,grid_degree x y,grid_good x y⟩

end PEqualNP.Outside.L_lib_2957.Layout

namespace PEqualNP.Outside.L_lib_2957.Orbit
open Finset
variable {V : Type} [DecidableEq V]

abbrev PairPerm (V : Type) := Equiv.Perm V × Equiv.Perm V
def Ports (α : Equiv.Perm V) (t r : V) :=
  (α t=t ∧ α r=r) ∨ (α t=r ∧ α r=t)

def labels (s l t r : V) : Subgroup (PairPerm V) where
  carrier := {p : PairPerm V | p.1 s=s ∧ p.1 l=l ∧ Ports p.2 t r}
  one_mem' := ⟨rfl,rfl,.inl ⟨rfl,rfl⟩⟩
  mul_mem' := by
    intro p q hp hq
    obtain ⟨ps,pl,pport⟩ := hp
    obtain ⟨qs,ql,qport⟩ := hq
    refine ⟨?_,?_,?_⟩
    · change p.1 (q.1 s)=s;rw [qs,ps]
    · change p.1 (q.1 l)=l;rw [ql,pl]
    · rcases pport with ⟨a,b⟩|⟨a,b⟩ <;> rcases qport with ⟨c,d⟩|⟨c,d⟩ <;>
        simp [Ports,Equiv.Perm.mul_apply,c,d,a,b]
  inv_mem' := by
    rintro p ⟨ps,pl,pport⟩
    refine ⟨p.1.symm_apply_eq.mpr ps.symm,p.1.symm_apply_eq.mpr pl.symm,?_⟩
    rcases pport with ⟨a,b⟩|⟨a,b⟩
    · exact .inl ⟨p.2.symm_apply_eq.mpr a.symm,p.2.symm_apply_eq.mpr b.symm⟩
    · exact .inr ⟨p.2.symm_apply_eq.mpr b.symm,p.2.symm_apply_eq.mpr a.symm⟩

def rename (p : PairPerm V) (D : Finset (V×V)) := D.map (p.1.prodCongr p.2).toEmbedding

@[simp] theorem rename_one (D : Finset (V×V)) : rename 1 D=D := by
  unfold rename
  exact Finset.map_refl

theorem rename_mul (p q : PairPerm V) (D : Finset (V×V)) : rename (p*q) D=rename p (rename q D) := by
  simp only [rename,Finset.map_map];rfl

theorem uniform [Fintype V] (s l t r : V) (F : Finset (Finset (V×V))) (D : Finset (V×V))
    (act : ∀ p : labels s l t r,rename p.val D∈F)
    (trans : ∀ U∈F,∀ U'∈F,∃ p : labels s l t r,rename p.val U=U')
    (U : Finset (V×V)) (hU : U∈F) :
    letI := Fintype.ofFinite (labels s l t r)
    F.card*(univ.filter (fun p : labels s l t r => rename p.val D=U)).card=Fintype.card (labels s l t r) := by
  classical
  letI := Fintype.ofFinite (labels s l t r)
  let f (p : labels s l t r) := rename p.val D
  let fiber (T : Finset (V×V)) := univ.filter fun p => f p=T
  have same (T : Finset (V×V)) (hT : T∈F) : (fiber T).card=(fiber U).card := by
    obtain ⟨q,hq⟩ := trans T hT U hU
    let shift := Equiv.mulLeft q
    have eq : (fiber T).map shift.toEmbedding =fiber U := by
      ext p
      rw [Finset.mem_map_equiv]
      simp only [fiber,mem_filter,mem_univ,true_and]
      change rename (q⁻¹*p).val D=T ↔ rename p.val D=U
      constructor
      · intro h
        rw [←hq,←h,←rename_mul]
        simp
      · intro h
        have tt := congrArg (rename (q⁻¹).val) h
        rw [←hq,←rename_mul,←rename_mul] at tt
        simpa using tt
    rw [←eq,Finset.card_map]
  have total := Finset.sum_card_fiberwise_eq_card_filter (univ : Finset (labels s l t r)) F f
  have all : (univ.filter (fun p => f p∈F))=univ := by ext p;simp [f,act]
  rw [all,Finset.card_univ] at total
  change (∑ T ∈ F,(fiber T).card)=_ at total
  rw [Finset.sum_congr rfl same,Finset.sum_const,nsmul_eq_mul] at total
  exact total

end PEqualNP.Outside.L_lib_2957.Orbit
namespace PEqualNP.Outside.L_lib_2957.Orbit
open Finset
variable {V : Type} [DecidableEq V] {L : ℕ}

def tag : V⊕V→Bool := Sum.elim (fun _ => true) (fun _ => false)
def data : V⊕V→V := Sum.elim id id
def tagged (b : Bool) (v : V) : V⊕V := if b then Sum.inl v else Sum.inr v
@[simp] theorem tag_tagged (b : Bool) (v : V) : tag (tagged b v)=b := by cases b <;> rfl
@[simp] theorem data_tagged (b : Bool) (v : V) : data (tagged b v)=v := by cases b <;> rfl
@[simp] theorem tagged_data (x : V⊕V) : tagged (tag x) (data x)=x := by cases x <;> rfl

def piece (σ : Equiv.Perm (V⊕V)) (same : ∀ x,tag (σ x)=tag x) (b : Bool) : Equiv.Perm V where
  toFun x := data (σ (tagged b x))
  invFun x := data (σ.symm (tagged b x))
  left_inv x := by
    change data (σ.symm (tagged b (data (σ (tagged b x)))))=x
    have hb : tag (σ (tagged b x))=b := (same _).trans (tag_tagged ..)
    have hz : tagged b (data (σ (tagged b x)))=σ (tagged b x) := by
      conv_lhs => arg 1;rw [←hb]
      rw [tagged_data]
    rw [hz,Equiv.symm_apply_apply,data_tagged]
  right_inv x := by
    change data (σ (tagged b (data (σ.symm (tagged b x)))))=x
    have eq := same (σ.symm (tagged b x))
    rw [Equiv.apply_symm_apply,tag_tagged] at eq
    have hz : tagged b (data (σ.symm (tagged b x)))=σ.symm (tagged b x) := by
      conv_lhs => arg 1;rw [eq]
      rw [tagged_data]
    rw [hz,Equiv.apply_symm_apply,data_tagged]

theorem piece_tag (σ : Equiv.Perm (V⊕V)) (same : ∀ x,tag (σ x)=tag x) (b : Bool) (v : V) :
    tagged b (piece σ same b v) = σ (tagged b v) := by
  change tagged b (data _) = _
  have hb : tag (σ (tagged b v))=b := (same _).trans (tag_tagged ..)
  conv_lhs => arg 1;rw [←hb]
  exact tagged_data _

def Along (a b : V⊕V) (e : V×V) := (a=.inl e.1 ∧ b=.inr e.2) ∨ (a=.inr e.2 ∧ b=.inl e.1)
theorem alternate {a b : V⊕V} {e : V×V} (h : Along a b e) : tag b= !tag a := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl

abbrev Slot (L : ℕ) := Fin 2×Fin (L+1)
structure Chart (V : Type) (L : ℕ) (s l t r : V) (D : Finset (V×V)) where
  walk : Slot L ≃ (V⊕V)
  first : walk (0,0)=.inl s ∧ walk (1,0)=.inl l
  last : (walk (0,Fin.last L)=.inr t ∧ walk (1,Fin.last L)=.inr r) ∨
    (walk (0,Fin.last L)=.inr r ∧ walk (1,Fin.last L)=.inr t)
  step : ∀ j (i : Fin L),∃ e∈D,Along (walk (j,i.castSucc)) (walk (j,i.succ)) e
  card : D.card=2*L

variable {s l t r : V} {D D' : Finset (V×V)} (f : Chart V L s l t r D) (g : Chart V L s l t r D')

theorem chart_tag (j : Fin 2) (i : Fin (L+1)) : tag (f.walk (j,i))=tag (g.walk (j,i)) := by
  induction i using Fin.induction with
  | zero =>
    fin_cases j
    · change tag (f.walk (0,0))=tag (g.walk (0,0));rw [f.first.1,g.first.1]
    · change tag (f.walk (1,0))=tag (g.walk (1,0));rw [f.first.2,g.first.2]
  | succ i ih =>
    obtain ⟨_,_,ff⟩ := f.step j i
    obtain ⟨_,_,gg⟩ := g.step j i
    rw [alternate ff,alternate gg,ih]

def matchWalk := f.walk.symm.trans g.walk
theorem sameSide (v : V⊕V) : tag (matchWalk f g v)=tag v := by
  obtain ⟨⟨j,i⟩,rfl⟩ := f.walk.surjective v
  simpa [matchWalk] using (chart_tag f g j i).symm

def renamePair : PairPerm V := (piece (matchWalk f g) (sameSide f g) true,piece (matchWalk f g) (sameSide f g) false)

theorem matchLeft (v : V) : Sum.inl ((renamePair f g).1 v)=matchWalk f g (Sum.inl v) :=
  piece_tag _ (sameSide f g) true v
theorem matchRight (v : V) : Sum.inr ((renamePair f g).2 v)=matchWalk f g (Sum.inr v) :=
  piece_tag _ (sameSide f g) false v

theorem chartLabel : renamePair f g ∈ labels s l t r := by
  have atSite (z : Slot L) : matchWalk f g (f.walk z)=g.walk z := by simp [matchWalk]
  have left (j : Fin 2) (v : V) (hf : f.walk (j,0)=Sum.inl v) (hg : g.walk (j,0)=Sum.inl v) :
      (renamePair f g).1 v=v := by
    apply Sum.inl.inj (β:=V)
    exact (matchLeft f g v).trans ((congrArg (matchWalk f g) hf.symm).trans ((atSite _).trans hg))
  have right (j : Fin 2) (v v' : V) (hf : f.walk (j,Fin.last L)=Sum.inr v)
      (hg : g.walk (j,Fin.last L)=Sum.inr v') : (renamePair f g).2 v=v' := by
    apply Sum.inr.inj (α:=V)
    exact (matchRight f g v).trans ((congrArg (matchWalk f g) hf.symm).trans ((atSite _).trans hg))
  refine ⟨left 0 s f.first.1 g.first.1,left 1 l f.first.2 g.first.2,?_⟩
  rcases f.last with ⟨a,b⟩|⟨a,b⟩ <;> rcases g.last with ⟨c,d⟩|⟨c,d⟩
  · exact .inl ⟨right _ _ _ a c,right _ _ _ b d⟩
  · exact .inr ⟨right _ _ _ a c,right _ _ _ b d⟩
  · exact .inr ⟨right _ _ _ b d,right _ _ _ a c⟩
  · exact .inl ⟨right _ _ _ b d,right _ _ _ a c⟩

end PEqualNP.Outside.L_lib_2957.Orbit
namespace PEqualNP.Outside.L_lib_2957.Orbit
open Finset
variable {V : Type} [DecidableEq V] {L : ℕ} {s l t r : V} {D D' : Finset (V×V)}
variable (f : Chart V L s l t r D) (g : Chart V L s l t r D')
noncomputable def chosen (z : Fin 2×Fin L) := (f.step z.1 z.2).choose
theorem chosen_mem (z : Fin 2×Fin L) : chosen f z∈D := (f.step z.1 z.2).choose_spec.1
theorem chosen_along (z : Fin 2×Fin L) : Along (f.walk (z.1,z.2.castSucc)) (f.walk (z.1,z.2.succ)) (chosen f z) :=
  (f.step z.1 z.2).choose_spec.2

theorem endpoints {u v u' v' : V⊕V} {e : V×V} (h : Along u v e) (h' : Along u' v' e) :
    (u=u' ∧ v=v') ∨ (u=v' ∧ v=u') := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases h' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

theorem chosen_inj : Function.Injective (chosen f) := by
  rintro ⟨p,i⟩ ⟨q,j⟩ eq
  have hp := chosen_along f (p,i)
  rw [eq] at hp
  rcases endpoints hp (chosen_along f (q,j)) with ⟨l,r⟩|⟨l,r⟩
  · have e := f.walk.injective l
    exact Prod.ext (show p=q from congrArg Prod.fst e) (show i=j from Fin.ext (congrArg (fun z : Slot L => z.2.val) e))
  · have a := congrArg (fun z : Slot L => z.2.val) (f.walk.injective l)
    have b := congrArg (fun z : Slot L => z.2.val) (f.walk.injective r)
    simp at a b;omega

theorem all_chosen : univ.image (chosen f)=D := by
  apply Finset.eq_of_subset_of_card_le
  · intro e he
    obtain ⟨z,_,rfl⟩ := mem_image.mp he
    exact chosen_mem f z
  · simp [Finset.card_image_of_injective _ (chosen_inj f),f.card]

theorem along_unique {a b : V⊕V} {e e' : V×V} (h : Along a b e) (h' : Along a b e') : e=e' := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases h' with ⟨i,j⟩|⟨i,j⟩ <;> simp_all [Prod.ext_iff]

theorem edgeMatch (z : Fin 2×Fin L) :
    ((renamePair f g).1 (chosen f z).1,(renamePair f g).2 (chosen f z).2)=chosen g z := by
  apply along_unique _ (chosen_along g z)
  obtain h|h := chosen_along f z
  · left
    constructor
    · rw [matchLeft,←h.1];simp [matchWalk]
    · rw [matchRight,←h.2];simp [matchWalk]
  · right
    constructor
    · rw [matchRight,←h.1];simp [matchWalk]
    · rw [matchLeft,←h.2];simp [matchWalk]

include f g in
theorem chart_trans : ∃ p : labels s l t r,rename p.val D=D' := by
  refine ⟨⟨renamePair f g,chartLabel f g⟩,?_⟩
  have eq : rename (renamePair f g) D=D' := by
    apply Finset.eq_of_subset_of_card_le
    · intro e he
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp he
      rw [←all_chosen f] at ha
      obtain ⟨z,_,rfl⟩ := mem_image.mp ha
      change ((renamePair f g).1 (chosen f z).1,(renamePair f g).2 (chosen f z).2)∈D'
      rw [edgeMatch];exact chosen_mem g z
    · simp only [rename,Finset.card_map,f.card,g.card,Nat.le_refl]
  exact eq

end PEqualNP.Outside.L_lib_2957.Orbit
namespace PEqualNP.Outside.L_lib_2957.Orbit
open Finset
variable {V : Type} [DecidableEq V] {L : ℕ} {s l t r : V} {D : Finset (V×V)}
variable (f : Chart V L s l t r D)

def transport (p : labels s l t r) : Chart V L s l t r (rename p.val D) where
  walk := f.walk.trans (p.val.1.sumCongr p.val.2)
  first := by
    obtain ⟨hs,hl,_⟩ := p.property
    constructor
    · simp only [Equiv.trans_apply,f.first.1,Equiv.sumCongr_apply,Sum.map_inl,hs]
    · simp only [Equiv.trans_apply,f.first.2,Equiv.sumCongr_apply,Sum.map_inl,hl]
  last := by
    obtain ⟨_,_,hp⟩ := p.property
    rcases f.last with ⟨a,b⟩|⟨a,b⟩ <;> rcases hp with ⟨c,d⟩|⟨c,d⟩ <;>
      simp only [Equiv.trans_apply,a,b,Equiv.sumCongr_apply,Sum.map_inr,c,d,or_true,true_or,and_self]
  step := by
    intro j i
    obtain ⟨e,he,adj⟩ := f.step j i
    refine ⟨(p.val.1 e.1,p.val.2 e.2),Finset.mem_map.mpr ⟨e,he,rfl⟩,?_⟩
    rcases adj with ⟨a,b⟩|⟨a,b⟩
    · left;simp [a,b]
    · right;simp [a,b]
  card := by simp [rename,f.card]

noncomputable def chartFamily [Fintype V] (L : ℕ) (s l t r : V) :=
  Finset.univ.filter fun D : Finset (V×V) => @decide (Nonempty (Chart V L s l t r D)) (Classical.propDecidable _)

theorem family_uniform [Fintype V] (D U : Finset (V×V)) (dchart : Chart V L s l t r D)
    (uchart : Chart V L s l t r U) :
    letI := Fintype.ofFinite (labels s l t r)
    (chartFamily L s l t r).card*
      (univ.filter (fun p : labels s l t r => rename p.val D=U)).card=Fintype.card (labels s l t r) := by
  classical
  apply uniform s l t r _ D
  · intro p;simp [chartFamily,show Nonempty (Chart V L s l t r (rename p.val D)) from ⟨transport dchart p⟩]
  · intro a ha b hb
    simp only [chartFamily,mem_filter,mem_univ,true_and,decide_eq_true_eq] at ha hb
    exact chart_trans ha.some hb.some
  · simp [chartFamily,show Nonempty (Chart V L s l t r U) from ⟨uchart⟩]

end PEqualNP.Outside.L_lib_2957.Orbit
namespace PEqualNP.Outside.L_lib_2957.Orbit
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {L : ℕ}
abbrev Fresh (b : ℕ) := Fin 2×Fin b
abbrev Extended (V : Type) (b : ℕ) := V ⊕ Fresh b

def locate (L b : ℕ) (i : Fin (L+2*b+1)) : Fin (L+1)⊕(Fin b×Bool) :=
  if h : i.val<L+1 then .inl ⟨i.val,h⟩
  else .inr (⟨(i.val-(L+1))/2,by have := i.isLt;omega⟩,decide ((i.val-(L+1)) % 2=1))

def index (L b : ℕ) : (Fin (L+1)⊕(Fin b×Bool))→Fin (L+2*b+1)
  | .inl i => ⟨i.val,by have := i.isLt;omega⟩
  | .inr (j,a) => ⟨L+1+2*j.val+a.toNat,by have := j.isLt;cases a <;> simp <;> omega⟩

theorem index_locate (L b : ℕ) (i : Fin (L+2*b+1)) : index L b (locate L b i)=i := by
  unfold locate
  split
  · rfl
  · apply Fin.ext
    simp only [index]
    by_cases eq : (i.val-(L+1)) % 2=1 <;> simp only [eq,decide_true,decide_false,Bool.toNat_true,Bool.toNat_false] <;> omega

theorem locate_index (L b : ℕ) (v : Fin (L+1)⊕(Fin b×Bool)) : locate L b (index L b v)=v := by
  rcases v with i|⟨j,x⟩
  · simp [index,locate,i.isLt]
  · unfold locate
    split
    · rename_i h
      change L+1+2*j.val+x.toNat<L+1 at h
      omega
    · apply congrArg Sum.inr
      apply Prod.ext
      · apply Fin.ext
        change (L+1+2*j.val+x.toNat-(L+1))/2=j.val
        cases x <;> simp <;> omega
      · change decide ((L+1+2*j.val+x.toNat-(L+1)) % 2=1)=x
        cases x <;> simp <;> omega

def expanded (b : ℕ) (f : Slot L ≃ (V⊕V)) (dst : Equiv.Perm (Fin 2)) (z : Slot (L+2*b)) :
    (Extended V b⊕Extended V b) :=
  match locate L b z.2 with
  | .inl i => Sum.map Sum.inl Sum.inl (f (z.1,i))
  | .inr (i,false) => .inl (.inr (dst z.1,i))
  | .inr (i,true) => .inr (.inr (dst z.1,i))

def reverted (b : ℕ) (f : Slot L ≃ (V⊕V)) (dst : Equiv.Perm (Fin 2)) :
    (Extended V b⊕Extended V b)→Slot (L+2*b)
  | .inl (.inl a) => ((f.symm (.inl a)).1,index L b (.inl (f.symm (.inl a)).2))
  | .inr (.inl a) => ((f.symm (.inr a)).1,index L b (.inl (f.symm (.inr a)).2))
  | .inl (.inr (j,i)) => (dst.symm j,index L b (.inr (i,false)))
  | .inr (.inr (j,i)) => (dst.symm j,index L b (.inr (i,true)))

def expandedEquiv (b : ℕ) (f : Slot L ≃ (V⊕V)) (dst : Equiv.Perm (Fin 2)) :
    Slot (L+2*b) ≃ (Extended V b⊕Extended V b) where
  toFun := expanded b f dst
  invFun := reverted b f dst
  left_inv := by
    rintro ⟨j,i⟩
    have inv := index_locate L b i
    rcases h : locate L b i with h₀|⟨h₀,c⟩
    · rw [h] at inv
      cases e : f (j,h₀) with
      | inl a =>
        have ef := congrArg f.symm e.symm
        simp only [Equiv.symm_apply_apply] at ef
        simp [expanded,h,e,reverted,ef,inv]
      | inr a =>
        have ef := congrArg f.symm e.symm
        simp only [Equiv.symm_apply_apply] at ef
        simp [expanded,h,e,reverted,ef,inv]
    · rw [h] at inv
      cases c <;> simp [expanded,h,reverted,inv]
  right_inv := by
    rintro ((v|⟨j,i⟩)|(v|⟨j,i⟩)) <;>
      simp [reverted,expanded,locate_index]

end PEqualNP.Outside.L_lib_2957.Orbit
namespace PEqualNP.Outside.L_lib_2957.Orbit
open Finset
variable {V : Type} [DecidableEq V] {L b : ℕ}

def oldName (b : ℕ) : V↪Extended V b := ⟨Sum.inl,Sum.inl_injective⟩
def baseEdge (b : ℕ) : (V×V)↪(Extended V b×Extended V b) := (oldName b).prodMap (oldName b)

def exitName (target : Fin 2→V) (i : Fin 2) : Extended V b :=
  if h : 0<b then .inr (i,⟨b-1,by omega⟩) else .inl (target i)

def priorName (target : Fin 2→V) (z : Fresh b) : Extended V b :=
  if h : 0<z.2.val then .inr (z.1,⟨z.2.val-1,by have := z.2.isLt;omega⟩) else .inl (target z.1)

def inLink (target : Fin 2→V) (z : Fresh b) : Extended V b×Extended V b := (.inr z,priorName target z)
def outLink (z : Fresh b) : Extended V b×Extended V b := (.inr z,.inr z)

def padGraph (b : ℕ) (target : Fin 2→V) (D : Finset (V×V)) :=
  D.map (baseEdge b) ∪ (univ.image (inLink target : Fresh b→_) ∪ univ.image (outLink : Fresh b→_))

theorem pad_size (target : Fin 2→V) (D : Finset (V×V)) (card : D.card=2*L) :
    (padGraph b target D).card≤2*(L+2*b) := by
  have h := Finset.card_union_le (D.map (baseEdge b)) (univ.image (inLink target : Fresh b→_) ∪ univ.image (outLink : Fresh b→_))
  have f := Finset.card_union_le (univ.image (inLink target : Fresh b→_)) (univ.image (outLink : Fresh b→_))
  have g := Finset.card_image_le (s:=(univ : Finset (Fresh b))) (f:=inLink target)
  have j := Finset.card_image_le (s:=(univ : Finset (Fresh b))) (f:=outLink (V:=V))
  simp only [Finset.card_map,card] at h
  simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fresh] at g j
  change _ ≤ _ 
  exact h.trans (by omega)

theorem expanded_orig (walk : Slot L ≃ (V⊕V)) (dst : Equiv.Perm (Fin 2)) (q : Fin 2) (i : Fin (L+1)) :
    expandedEquiv b walk dst (q,index L b (.inl i))=Sum.map Sum.inl Sum.inl (walk (q,i)) := by
  simp [expandedEquiv,expanded,locate_index]

theorem expanded_l (walk : Slot L ≃ (V⊕V)) (dst : Equiv.Perm (Fin 2)) (q : Fin 2) (i : Fin b) :
    expandedEquiv b walk dst (q,index L b (.inr (i,false)))=.inl (.inr (dst q,i)) := by
  simp [expandedEquiv,expanded,locate_index]

theorem expanded_r (walk : Slot L ≃ (V⊕V)) (dst : Equiv.Perm (Fin 2)) (q : Fin 2) (i : Fin b) :
    expandedEquiv b walk dst (q,index L b (.inr (i,true)))=.inr (.inr (dst q,i)) := by
  simp [expandedEquiv,expanded,locate_index]

theorem extend_step {s l t r : V} {D : Finset (V×V)} (f : Chart V L s l t r D)
    (target : Fin 2→V) (dst : Equiv.Perm (Fin 2)) (ends : ∀ q,f.walk (q,Fin.last L)=.inr (target (dst q)))
    (q : Fin 2) (i : Fin (L+2*b)) :
    ∃ e∈padGraph b target D,Along (expandedEquiv b f.walk dst (q,i.castSucc))
      (expandedEquiv b f.walk dst (q,i.succ)) e := by
  by_cases base : i.val<L
  · let u : Fin L := ⟨i.val,base⟩
    have bef : i.castSucc=index L b (.inl u.castSucc) := rfl
    have aft : i.succ=index L b (.inl u.succ) := rfl
    obtain ⟨e,he,h⟩ := f.step q u
    refine ⟨baseEdge b e,mem_union_left _ (Finset.mem_map_of_mem _ he),?_⟩
    rw [bef,aft,expanded_orig,expanded_orig]
    rcases h with ⟨a,c⟩|⟨a,c⟩ <;> simp [Along,a,c,baseEdge,oldName]
  · let j : Fin b := ⟨(i.val-L)/2,by have := i.isLt;omega⟩
    let z : Fresh b := (dst q,j)
    by_cases odd : (i.val-L) % 2=1
    · have p : i.castSucc=index L b (.inr (j,false)) := by apply Fin.ext;change i.val=L+1+2*j.val+0;dsimp [j];omega
      have a : i.succ=index L b (.inr (j,true)) := by apply Fin.ext;change i.val+1=L+1+2*j.val+1;dsimp [j];omega
      refine ⟨outLink z,mem_union_right _ (mem_union_right _ (mem_image_of_mem _ (mem_univ z))),Or.inl ?_⟩
      rw [p,a,expanded_l,expanded_r];exact ⟨rfl,rfl⟩
    · have a : i.succ=index L b (.inr (j,false)) := by apply Fin.ext;change i.val+1=L+1+2*j.val+0;dsimp [j];omega
      refine ⟨inLink target z,mem_union_right _ (mem_union_left _ (mem_image_of_mem _ (mem_univ z))),Or.inr ⟨?_,?_⟩⟩
      · by_cases pos : 0<j.val
        · let k : Fin b := ⟨j.val-1,by have := j.isLt;omega⟩
          have u : i.castSucc=index L b (.inr (k,true)) := by
            clear a
            apply Fin.ext;change i.val=L+1+2*((i.val-L)/2-1)+1
            change 0<(i.val-L)/2 at pos
            omega
          rw [u,expanded_r]
          simp [inLink,priorName,z,pos,k]
        · have old : i.castSucc=index L b (.inl (Fin.last L)) := by
            apply Fin.ext;change i.val=L;dsimp [j] at pos;omega
          rw [old,expanded_orig,ends]
          simp [inLink,priorName,z,pos]
      · rw [a,expanded_l];rfl

end PEqualNP.Outside.L_lib_2957.Orbit
namespace PEqualNP.Outside.L_lib_2957.Orbit
open Finset
variable {V : Type} [DecidableEq V] {L b : ℕ} {s l t r : V} {D : Finset (V×V)}

theorem pad_last (f : Chart V L s l t r D) (target : Fin 2→V) (dst : Equiv.Perm (Fin 2))
    (ends : ∀ q,f.walk (q,Fin.last L)=.inr (target (dst q))) (q : Fin 2) :
    expandedEquiv b f.walk dst (q,Fin.last (L+2*b))=.inr (exitName target (dst q)) := by
  by_cases pos : 0<b
  · let e : Fin b := ⟨b-1,by omega⟩
    have last : Fin.last (L+2*b)=index L b (.inr (e,true)) := by
      apply Fin.ext;change L+2*b=L+1+2*(b-1)+1;omega
    rw [last,expanded_r]
    simp [exitName,pos,e]
  · have last : Fin.last (L+2*b)=index L b (.inl (Fin.last L)) := by
      apply Fin.ext;change L+2*b=L;omega
    rw [last,expanded_orig,ends];simp [exitName,pos]

theorem permBool (σ : Equiv.Perm (Fin 2)) : (σ 0=0 ∧ σ 1=1) ∨ (σ 0=1 ∧ σ 1=0) := by
  have neq : σ 0≠σ 1 := fun h => (by decide : (0:Fin 2)≠1) (σ.injective h)
  have e₀ := (σ 0).isLt
  have e₁ := (σ 1).isLt
  simp only [Fin.ext_iff,Fin.val_zero,Fin.val_one] at *
  omega

noncomputable def paddedChart (f : Chart V L s l t r D) (target : Fin 2→V) (dst : Equiv.Perm (Fin 2))
    (ends : ∀ q,f.walk (q,Fin.last L)=.inr (target (dst q))) :
    Chart (Extended V b) (L+2*b) (.inl s) (.inl l) (exitName target 0) (exitName target 1) (padGraph b target D) := by
  let walk := expandedEquiv b f.walk dst
  have first (j : Fin 2) : walk (j,0)=Sum.map Sum.inl Sum.inl (f.walk (j,0)) := expanded_orig (b:=b) f.walk dst j (0 : Fin (L+1))
  have step := extend_step (b:=b) f target dst ends
  let paths : Layout.Paths (Extended V b) (L+2*b) :=
    {walk := walk,unique := walk.injective,step := fun z => (step z.1 z.2).choose,
     joins := fun j i => (step j i).choose_spec.2}
  have subset : paths.edges ⊆ padGraph b target D := by
    intro e he
    obtain ⟨⟨q,i⟩,rfl⟩ := (Layout.path_mem_edges paths e).mp he
    exact (step q i).choose_spec.1
  have c := (paths.card_edges ▸ Finset.card_le_card subset)
  refine ⟨walk,⟨?_,?_⟩,?_,step,Nat.le_antisymm (pad_size target D f.card) c⟩
  · rw [first,f.first.1];rfl
  · rw [first,f.first.2];rfl
  · rcases permBool dst with ⟨x,y⟩|⟨x,y⟩
    · exact Or.inl ⟨by simpa [walk,x] using pad_last (b:=b) f target dst ends 0,by simpa [walk,y] using pad_last (b:=b) f target dst ends 1⟩
    · exact Or.inr ⟨by simpa [walk,x] using pad_last (b:=b) f target dst ends 0,by simpa [walk,y] using pad_last (b:=b) f target dst ends 1⟩

end PEqualNP.Outside.L_lib_2957.Orbit
namespace PEqualNP.Outside.L_lib_2957.Layout
open Finset Orbit

def baseTarget (k : ℕ) (q : Fin 2) : Port k := if q=0 then .tail (Fin.last _) else .terminal 3
def align (x : Input k) : Equiv.Perm (Fin 2) := if x.count % 2=0 then 1 else Equiv.swap 0 1
def targetRow (x : Input k) : Equiv.Perm (Fin 2) := (align x).trans (Equiv.swap 0 1)

noncomputable def originalOrder (x : Input k) : Slot (3*dist k+4) ≃ Vertex k :=
  Equiv.ofBijective (gridPaths x x).walk ⟨(gridPaths x x).unique,by
    intro v
    have sur := (Finite.injective_iff_bijective.mp (moved_inj x x)).2
    obtain ⟨u,eu⟩ := sur (rank v)
    obtain ⟨z,hz⟩ := (weave_bijective (dist k)).2 u
    refine ⟨z,?_⟩
    change unrank (moved x x (weave _ z))=v
    rw [hz,eu,unrank_rank]⟩

noncomputable def orderedWalk (x : Input k) : Slot (3*dist k+4) ≃ Vertex k :=
  ((align x).prodCongr (Equiv.refl _)).trans (originalOrder x)

theorem ordered_last (x : Input k) (q : Fin 2) :
    orderedWalk x (q,Fin.last _) = Sum.inr (baseTarget k (targetRow x q)) := by
  change (gridPaths x x).walk (align x q,Fin.last _) = Sum.inr _
  by_cases even : x.count % 2=0 <;> fin_cases q <;>
    simp [align,targetRow,baseTarget,even,path_last_long,path_last_short]

noncomputable def graphChart (x : Input k) :
    Chart (Port k) (3*dist k+4) (.terminal 0) (.terminal 2) (baseTarget k 0) (baseTarget k 1) (raw x x) := by
  refine ⟨orderedWalk x,?_,?_,?_,?_⟩
  · change (gridPaths x x).walk (align x 0,0)=_ ∧ (gridPaths x x).walk (align x 1,0)=_
    by_cases even : x.count % 2=0 <;> simp [align,even,path_first_long,path_first_short,startLane,shift,j]
  · rcases Orbit.permBool (targetRow x) with ⟨h,e⟩|⟨h,e⟩
    · exact .inl ⟨by simpa [h] using ordered_last x 0,by simpa [e] using ordered_last x 1⟩
    · exact .inr ⟨by simpa [h] using ordered_last x 0,by simpa [e] using ordered_last x 1⟩
  · intro q i
    exact touch_all x x (align x q) i
  · rw [←grid_edges];exact (gridPaths x x).card_edges

theorem graphChart_last (x : Input k) (q : Fin 2) :
    (graphChart x).walk (q,Fin.last _)=Sum.inr (baseTarget k (targetRow x q)) := ordered_last x q

noncomputable def fullChart (x : Input k) (b : ℕ) :=
  paddedChart (b:=b) (graphChart x) (baseTarget k) (targetRow x) (graphChart_last x)

theorem full_last (x : Input k) (b : ℕ) (q : Fin 2) :
    (fullChart x b).walk (q,Fin.last _)=Sum.inr (exitName (b:=b) (baseTarget k) (targetRow x q)) :=
  pad_last (b:=b) (graphChart x) (baseTarget k) (targetRow x) (graphChart_last x) q

theorem port_card (x : Input k) : Fintype.card (Port k)=3*dist k+5 := by
  have v := Fintype.card_congr (originalOrder x)
  simp only [Slot,Vertex,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] at v
  omega

end PEqualNP.Outside.L_lib_2957.Layout

namespace PEqualNP.Outside.L_lib_2957.Path
open Finset

abbrev V (m : ℕ) := Fin ((2*m+1)+1)
abbrev Site (m : ℕ) := Fin 2 × Fin (m+1)
def number (m : ℕ) : Site m ≃ V m :=
  finProdFinEquiv.trans (finCongr (by omega : 2*(m+1)=(2*m+1)+1))

theorem setPair {X Y : Type} [DecidableEq Y] (e : X≃Y) {i j : X} (ij : i≠j) {s l : Y} (sl : s≠l) :
    ∃ v : X≃Y,v i=s ∧ v j=l := by
  let a := e.trans (Equiv.swap (e i) s)
  have ai : a i=s := Equiv.swap_apply_left .. 
  have neq : a j≠s := fun eq => ij (a.injective (ai.trans eq.symm))
  refine ⟨a.trans (Equiv.swap (a j) l),?_,Equiv.swap_apply_left ..⟩
  change Equiv.swap (a j) l (a i)=s
  rw [ai,Equiv.swap_apply_of_ne_of_ne neq.symm sl]

def point (m : ℕ) (L R : Site m≃V m) (j : Fin 2) (i : V m) : V m ⊕ V m :=
  let t : Fin (m+1) := ⟨i.val/2,by have := i.isLt;omega⟩
  if i.val % 2=0 then Sum.inl (L (j,t)) else Sum.inr (R (j,t))

def inverse (m : ℕ) (L R : Site m≃V m) : V m⊕V m → Fin 2×V m
  | .inl x => let p := L.symm x; (p.1,⟨2*p.2.val,by have := p.2.isLt;omega⟩)
  | .inr x => let p := R.symm x; (p.1,⟨2*p.2.val+1,by have := p.2.isLt;omega⟩)

def weave (m : ℕ) (L R : Site m≃V m) : (Fin 2×V m) ≃ (V m⊕V m) where
  toFun j := point m L R j.1 j.2
  invFun := inverse m L R
  left_inv := by
    rintro ⟨j,i⟩
    unfold point
    dsimp only
    split_ifs with even
    all_goals simp only [inverse,Equiv.symm_apply_apply,Prod.mk.injEq,true_and];apply Fin.ext;dsimp;omega
  right_inv := by
    rintro (x|x)
    · simp only [inverse,point,show ∀ k : ℕ,2*k % 2=0 by intro k;omega,ite_true]
      convert congrArg Sum.inl (L.apply_symm_apply x) using 1
      congr 3 <;> ext <;> simp <;> omega
    · simp only [inverse,point,show ∀ k : ℕ,(2*k+1) % 2≠0 by intro k;omega,ite_false]
      convert congrArg Sum.inr (R.apply_symm_apply x) using 1
      congr 3 <;> ext <;> simp <;> omega

def edge (m : ℕ) (L R : Site m≃V m) (s : Fin 2×Fin (2*m+1)) : V m×V m :=
  (L (s.1,⟨(s.2.val+1)/2,by have := s.2.isLt;omega⟩),
   R (s.1,⟨s.2.val/2,by have := s.2.isLt;omega⟩))

theorem edge_inj (m : ℕ) (L R : Site m≃V m) : Function.Injective (edge m L R) := by
  rintro ⟨j,i⟩ ⟨j',i'⟩ eq
  obtain ⟨left,right⟩ := Prod.mk.inj eq
  obtain ⟨a,b⟩ := Prod.mk.inj (L.injective left)
  obtain ⟨_,c⟩ := Prod.mk.inj (R.injective right)
  have p := congrArg Fin.val b
  have q := congrArg Fin.val c
  refine Prod.ext a (Fin.ext ?_)
  change i.val=i'.val
  change (i.val+1)/2=(i'.val+1)/2 at p
  change i.val/2=i'.val/2 at q
  omega

noncomputable def family (m : ℕ) (s l t r : V m) : Finset (Finset (V m×V m)) := by
  classical
  exact univ.filter fun D => D.card=2*(2*m+1) ∧ ∃ f : (Fin 2×V m)≃(V m⊕V m),
    f (0,0)=Sum.inl s ∧ f (1,0)=Sum.inl l ∧
    ((f (0,Fin.last (2*m+1))=Sum.inr t ∧ f (1,Fin.last (2*m+1))=Sum.inr r) ∨
     (f (0,Fin.last (2*m+1))=Sum.inr r ∧ f (1,Fin.last (2*m+1))=Sum.inr t)) ∧
    ∀ (j : Fin 2) (i : Fin (2*m+1)),∃ e∈D,
      (f (j,i.castSucc)=Sum.inl e.1 ∧ f (j,i.succ)=Sum.inr e.2) ∨
      (f (j,i.castSucc)=Sum.inr e.2 ∧ f (j,i.succ)=Sum.inl e.1)

theorem inhabitedFamily (m : ℕ) (s l t r : V m) (sl : s≠l) (tr : t≠r) : 0<(family m s l t r).card := by
  classical
  obtain ⟨L,l0,l1⟩ := setPair (number m) (i:=(0,0)) (j:=(1,0))
    (by intro h;have e := congrArg Prod.fst h;exact (by decide : (0:Fin 2)≠1) e) sl
  obtain ⟨R,r0,r1⟩ := setPair (number m) (i:=(0,Fin.last m)) (j:=(1,Fin.last m))
    (by intro h;have e := congrArg Prod.fst h;exact (by decide : (0:Fin 2)≠1) e) tr
  let D := univ.image (edge m L R)
  let f := weave m L R
  have top (j : Fin 2) : f (j,Fin.last (2*m+1))=Sum.inr (R (j,Fin.last m)) := by
    change point m L R j (Fin.last (2*m+1))=_
    unfold point
    simp only [Fin.val_last,show (2*m+1) % 2≠0 by omega,ite_false]
    congr 3;apply Fin.ext;dsimp;omega
  have bottom (j : Fin 2) : f (j,0)=Sum.inl (L (j,0)) := by
    change point m L R j 0=_
    simp [point]
  apply Finset.card_pos.mpr
  refine ⟨D,Finset.mem_filter.mpr ⟨mem_univ _,?_,f,(bottom 0).trans (congrArg Sum.inl l0),
    (bottom 1).trans (congrArg Sum.inl l1),Or.inl ⟨(top 0).trans (congrArg Sum.inr r0),(top 1).trans (congrArg Sum.inr r1)⟩,?_⟩⟩
  · simp [D,Finset.card_image_of_injective _ (edge_inj m L R)]
  · intro j i
    refine ⟨edge m L R (j,i),mem_image_of_mem _ (mem_univ _),?_⟩
    change (point m L R j i.castSucc=Sum.inl _ ∧ point m L R j i.succ=Sum.inr _) ∨
      (point m L R j i.castSucc=Sum.inr _ ∧ point m L R j i.succ=Sum.inl _)
    by_cases even : i.val % 2=0
    · left
      simp only [point,Fin.val_castSucc,Fin.val_succ,even,ite_true,show (i.val+1) % 2≠0 by omega,ite_false,
        edge,Sum.inl.injEq,Sum.inr.injEq,Equiv.apply_eq_iff_eq,Prod.mk.injEq,true_and,Fin.ext_iff] <;> omega
    · right
      simp only [point,Fin.val_castSucc,Fin.val_succ,even,ite_false,show (i.val+1) % 2=0 by omega,ite_true,
        edge,Sum.inl.injEq,Sum.inr.injEq,Equiv.apply_eq_iff_eq,Prod.mk.injEq,true_and,Fin.ext_iff] <;> omega

end PEqualNP.Outside.L_lib_2957.Path
namespace PEqualNP.Outside.L_lib_2957.Layout
open Finset

def stageSwap (h : Fin 6) : Equiv.Perm Lane :=
  if h.val % 3=0 then Equiv.swap 1 3 else if h.val % 3=1 then Equiv.swap 0 1 else Equiv.swap 2 3

def ownerBit (x y : Bool) (h : Fin 6) := if h.val % 3=0 then x else y

def single (σ : Equiv.Perm Lane) (q : Bool) : Equiv.Perm Lane := if q then σ else 1

theorem six_stage_action : ∀ (x y : Bool) (p : Lane),
    single (stageSwap 5) (ownerBit x y 5)
      (single (stageSwap 4) (ownerBit x y 4)
       (single (stageSwap 3) (ownerBit x y 3)
        (single (stageSwap 2) (ownerBit x y 2)
         (single (stageSwap 1) (ownerBit x y 1)
          (single (stageSwap 0) (ownerBit x y 0) p)))))=shift (x && y).toNat p := by decide

def activeCount {b : ℕ} (S : Finset (Fin b)) (n : ℕ) := (S.filter (fun i => i.val<n)).card

theorem count_start {b : ℕ} (S : Finset (Fin b)) : activeCount S 0=0 := by simp [activeCount]
theorem count_end {b : ℕ} (S : Finset (Fin b)) : activeCount S b=S.card := by
  rw [activeCount,Finset.filter_true_of_mem (fun i _ => i.isLt)]

theorem count_next {b : ℕ} (S : Finset (Fin b)) (i : Fin b) :
    activeCount S (i.val+1)=activeCount S i.val+(decide (i∈S)).toNat := by
  by_cases mem : i∈S
  · have plus : S.filter (fun j => j.val < i.val+1)=insert i (S.filter (fun j => j.val < i.val)) := by
      ext j;simp only [mem_filter,mem_insert]
      constructor
      · rintro ⟨h,lt⟩
        by_cases eq : j.val=i.val
        · exact .inl (Fin.ext eq)
        · exact .inr ⟨h,by omega⟩
      · rintro (rfl|⟨h,lt⟩)
        · exact ⟨mem,by omega⟩
        · exact ⟨h,by omega⟩
    simp only [activeCount,plus,Finset.card_insert_of_notMem (show i∉S.filter (fun j => j.val < i.val) by simp),mem,decide_true,Bool.toNat_true]
  · have no : S.filter (fun j => j.val < i.val+1)=S.filter (fun j => j.val < i.val) := by
      ext j
      simp only [mem_filter]
      constructor
      · rintro ⟨h,lt⟩
        have ne : j.val≠i.val := fun eq => mem (Fin.ext eq ▸ h)
        exact ⟨h,by omega⟩
      · rintro ⟨h,lt⟩;exact ⟨h,by omega⟩
    simp only [activeCount,no,mem,decide_false,Bool.toNat_false,Nat.add_zero]

theorem bank_action {b : ℕ} (word : ℕ→Equiv.Perm Lane) (atStage : ℕ)
    (mask : Finset (Fin b)) (h : Fin 6)
    (localSteps : ∀ i : Fin b,word (atStage+i.val)=single (stageSwap h) (decide (i∈mask)))
    (p : Lane) : run word (atStage+b) p =
      single (stageSwap h) (decide (mask.card % 2=1)) (run word atStage p) := by
  have cancel (p : Lane) : stageSwap h (stageSwap h p)=p := by
    unfold stageSwap;split_ifs <;> exact Equiv.swap_apply_self .. 
  have compose (n : ℕ) (bit : Bool) (z : Lane) :
      single (stageSwap h) bit (single (stageSwap h) (decide (n % 2=1)) z)=
      single (stageSwap h) (decide ((n+bit.toNat) % 2=1)) z := by
    cases bit
    · simp [single]
    · by_cases odd : n % 2=1
      · have even : (n+1) % 2≠1 := by omega
        simpa [single,odd,even] using cancel z
      · have next : (n+1) % 2=1 := by omega
        simp [single,odd,next]
  have all (n : ℕ) (hn : n≤b) : run word (atStage+n) p =
      single (stageSwap h) (decide ((activeCount mask n) % 2=1)) (run word atStage p) := by
    induction n with
    | zero => simp [single,count_start]
    | succ n ih =>
      let q : Fin b := ⟨n,hn⟩
      change word (atStage+n) (run word (atStage+n) p)=_
      rw [ih (by omega),localSteps q,count_next mask q]
      exact compose .. 
  simpa only [count_end] using all b (by rfl)

end PEqualNP.Outside.L_lib_2957.Layout
namespace PEqualNP.Outside.L_lib_2957.Layout
open Finset
variable {k b : ℕ}

def offset (b i h : ℕ) := (6*i+h)*b
theorem offset_step (b i h : ℕ) : offset b i (h+1)=offset b i h+b := by simp [offset,Nat.add_mul,Nat.add_assoc]
theorem offset_coordinate (b i : ℕ) : offset b (i+1) 0=offset b i 6 := by simp [offset,Nat.mul_add]

theorem coordinate_action (w : ℕ→Equiv.Perm Lane) (i : Fin k) (X Y : Finset (Fin k))
    (mask : Fin 6→Finset (Fin b))
    (localWord : ∀ h : Fin 6,∀ j : Fin b,w (offset b i.val h.val+j.val)=single (stageSwap h) (decide (j∈mask h)))
    (parity : ∀ h : Fin 6,(mask h).card % 2=(ownerBit (decide (i∈X)) (decide (i∈Y)) h).toNat)
    (p : Lane) : run w (offset b (i.val+1) 0) p =
      shift ((decide (i∈X)) && (decide (i∈Y))).toNat (run w (offset b i.val 0) p) := by
  have step (h : Fin 6) :
      run w (offset b i.val (h.val+1)) p =
        single (stageSwap h) (ownerBit (decide (i∈X)) (decide (i∈Y)) h) (run w (offset b i.val h.val) p) := by
    rw [offset_step,bank_action w _ (mask h) h (localWord h) p,parity h]
    cases ownerBit (decide (i∈X)) (decide (i∈Y)) h <;> rfl
  have h0 : run w (offset b i.val 1) p=single (stageSwap 0) (ownerBit (decide (i∈X)) (decide (i∈Y)) 0) (run w (offset b i.val 0) p) := step 0
  have h1 : run w (offset b i.val 2) p=single (stageSwap 1) (ownerBit (decide (i∈X)) (decide (i∈Y)) 1) (run w (offset b i.val 1) p) := step 1
  have h2 : run w (offset b i.val 3) p=single (stageSwap 2) (ownerBit (decide (i∈X)) (decide (i∈Y)) 2) (run w (offset b i.val 2) p) := step 2
  have h3 : run w (offset b i.val 4) p=single (stageSwap 3) (ownerBit (decide (i∈X)) (decide (i∈Y)) 3) (run w (offset b i.val 3) p) := step 3
  have h4 : run w (offset b i.val 5) p=single (stageSwap 4) (ownerBit (decide (i∈X)) (decide (i∈Y)) 4) (run w (offset b i.val 4) p) := step 4
  have h5 : run w (offset b i.val 6) p=single (stageSwap 5) (ownerBit (decide (i∈X)) (decide (i∈Y)) 5) (run w (offset b i.val 5) p) := step 5
  rw [offset_coordinate,h5,h4,h3,h2,h1,h0,six_stage_action]

theorem stream_action (w : ℕ→Equiv.Perm Lane) (X Y : Finset (Fin k))
    (mask : Fin k→Fin 6→Finset (Fin b))
    (localWord : ∀ i : Fin k,∀ h : Fin 6,∀ j : Fin b,
      w (offset b i.val h.val+j.val)=single (stageSwap h) (decide (j∈mask i h)))
    (parity : ∀ i h,(mask i h).card % 2=(ownerBit (decide (i∈X)) (decide (i∈Y)) h).toNat)
    (p : Lane) : run w (offset b k 0) p=shift (X∩Y).card p := by
  have travelled (j : ℕ) (hj : j≤k) : run w (offset b j 0) p=shift (activeCount (X∩Y) j) p := by
    induction j with
    | zero => simp [offset,run,count_start,shift]
    | succ j ih =>
      let i : Fin k := ⟨j,hj⟩
      have membership : decide (i∈X∩Y)=(decide (i∈X) && decide (i∈Y)) := by simp
      rw [coordinate_action w i X Y (mask i) (localWord i) (parity i) p,ih (by omega),shift_add,count_next (X∩Y) i,membership]
      exact congrArg (fun c => shift c p) (Nat.add_comm ..)
  simpa only [count_end] using travelled k (by rfl)

def source (width : ℕ) (nz : 0<width) (i : ℕ) : Fin 6×Fin width :=
  (⟨i/width % 6,Nat.mod_lt _ (by decide)⟩,⟨i % width,Nat.mod_lt _ nz⟩)

def word {k b : ℕ} (nz : 0<b) (mask : Fin k→Fin 6→Finset (Fin b)) (i : ℕ) : Equiv.Perm Lane :=
  if h : i/b/6<k then
    let p:=source b nz i
    single (stageSwap p.1) (decide (p.2∈mask ⟨i/b/6,h⟩ p.1))
  else 1

theorem word_at (nz : 0<b) (mask : Fin k→Fin 6→Finset (Fin b)) (i : Fin k) (h : Fin 6) (j : Fin b) :
    word nz mask (offset b i.val h.val+j.val)=single (stageSwap h) (decide (j∈mask i h)) := by
  let z := offset b i.val h.val+j.val
  have div : z/b=6*i.val+h.val := by
    dsimp [z,offset];rw [Nat.add_comm,Nat.add_mul_div_right _ _ nz,Nat.div_eq_of_lt j.isLt,Nat.zero_add]
  have rem : z % b=j.val := by simp [z,offset,Nat.add_mod,Nat.mod_eq_of_lt j.isLt]
  have co : z/b/6=i.val := by rw [div];omega
  have hh : z/b % 6=h.val := by rw [div];omega
  change word nz mask z=_
  have S : source b nz z=(h,j) := Prod.ext (Fin.ext hh) (Fin.ext rem)
  have ci (h' : z/b/6<k) : (⟨z/b/6,h'⟩ : Fin k)=i := Fin.ext co
  simp only [word,dif_pos (show z/b/6<k by omega),S,ci]

end PEqualNP.Outside.L_lib_2957.Layout
namespace PEqualNP.Outside.L_lib_2957.Layout
open Finset Orbit
abbrev stages (k b : ℕ) := 6*k*b
def blank (k : ℕ) : Input k where
  perm := fun _ => 1
  count := 0
  endAt p := by
    have eq (a : ℕ) : run (fun _ => (1 : Equiv.Perm Lane)) a p=p := by
      induction a with
      | zero => rfl
      | succ a ih => exact ih
    simpa [shift] using eq (k+1)

def program {k b : ℕ} (nz : 0<b) (mask : Fin k→Fin 6→Finset (Fin b)) (X Y : Finset (Fin k))
    (parity : ∀ i h,(mask i h).card % 2=(ownerBit (decide (i∈X)) (decide (i∈Y)) h).toNat) :
    Input (stages k b) where
  perm := word nz mask
  count := (X∩Y).card
  endAt p := by
    have h : stages k b/b/6=k := by
      simp [stages,Nat.mul_div_cancel _ nz,Nat.mul_comm 6 k]
    change word nz mask (stages k b) (run (word nz mask) (stages k b) p)=_
    rw [show word nz mask (stages k b)=1 by simp [word,h]]
    exact stream_action (word nz mask) X Y mask (word_at nz mask) parity p

def leftLane (h : Fin 6) : Lane := if h.val % 3=0 then 1 else if h.val % 3=1 then 0 else 2
def rightLane (h : Fin 6) : Lane := if h.val % 3=0 then 3 else if h.val % 3=1 then 1 else 3
theorem lane_ne : ∀ h : Fin 6,leftLane h≠rightLane h := by decide
theorem asSwap (h : Fin 6) : stageSwap h=Equiv.swap (leftLane h) (rightLane h) := by
  unfold stageSwap leftLane rightLane;split_ifs <;> rfl

abbrev FullPort (k b : ℕ) := Extended (Port k) b
def firstL (k b : ℕ) : FullPort k b := .inl (.terminal 0)
def secondL (k b : ℕ) : FullPort k b := .inl (.terminal 2)
def firstR (k b : ℕ) : FullPort k b := exitName (baseTarget k) 0
def secondR (k b : ℕ) : FullPort k b := exitName (baseTarget k) 1

theorem distinctTerminals (k b : ℕ) :
    firstL k b≠secondL k b ∧ firstR k b≠secondR k b := by
  constructor
  · simp [firstL,secondL,Port.terminal.injEq]
  · by_cases hb : 0<b <;> simp [firstR,secondR,exitName,baseTarget,hb]

def copies (m k d : ℕ) := ((2*m+2) -(3*dist (stages k (128*d^4))+5))/2

theorem fits (m k d : ℕ) (hk : 0<k) (hd : 2≤d) (enough : 16384*d^5*k≤2*m+2) :
    (3*dist (stages k (128*d^4))+5)+2*copies m k d=2*m+2 := by
  have powle : d^4≤d^5 := (pow_le_pow_right₀ (by omega : 1≤d) (by decide))
  have small : 4608*(d^4*k)≤8192*(d^5*k) := Nat.mul_le_mul (by decide) (Nat.mul_le_mul_right k powle)
  have extra : 14≤8192*(d^5*k) := by
    have pos : 0<d^5*k := Nat.mul_pos (pow_pos (by omega) _) hk
    have e:=Nat.mul_le_mul_left 8192 pos
    omega
  have norm : 3*dist (stages k (128*d^4))+5=4608*(d^4*k)+14 := by unfold dist levels stages;ring
  unfold copies
  rw [norm]
  have h : 16384*d^5*k=2*(8192*(d^5*k)) := by ring
  omega

theorem nominalLabels (m k d : ℕ) (hk : 0<k) (hd : 2≤d) (enough : 16384*d^5*k≤2*m+2)
    (s l t r : Fin (2*m+2)) (sl : s≠l) (tr : t≠r) :
    let a:=stages k (128*d^4)
    let b:=copies m k d
    ∃ L R : FullPort a b≃Fin (2*m+2),
      L (firstL a b)=s ∧ L (secondL a b)=l ∧ R (firstR a b)=t ∧ R (secondR a b)=r := by
  intro a b
  have pc := port_card (blank a)
  have n : Fintype.card (FullPort a b)=2*m+2 := by
    simpa only [FullPort,Extended,Fresh,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,pc,a,b] using fits m k d hk hd enough
  let e : FullPort a b≃Fin (2*m+2) := Fintype.equivFinOfCardEq n
  obtain ⟨L,Ls,Ll⟩ := Path.setPair e (distinctTerminals a b).1 sl
  obtain ⟨R,Rt,Rr⟩ := Path.setPair e (distinctTerminals a b).2 tr
  exact ⟨L,R,Ls,Ll,Rt,Rr⟩

end PEqualNP.Outside.L_lib_2957.Layout
namespace PEqualNP.Outside.L_lib_2957.Orbit
open Finset
variable {V : Type} {L : ℕ} {s l t r : V} {D : Finset (V×V)}

noncomputable def geometryPath [DecidableEq V] (f : Chart V L s l t r D) : Layout.Paths V L where
  walk := f.walk
  unique := f.walk.injective
  step := chosen f
  joins j i := chosen_along f (j,i)

theorem geometry_edges [DecidableEq V] (f : Chart V L s l t r D) : (geometryPath f).edges=D := by
  calc
    _ = univ.image (chosen f) := by ext e;simp only [Layout.Paths.edges,geometryPath,mem_image]
    _ = _ := all_chosen f

theorem isGood [DecidableEq V] (f : Chart V L s l t r D) (q : Fin 2)
    (dest : f.walk (q,Fin.last L)=.inr t) : Layout.Good D s t ↔ (0 : Fin 2)≠q := by
  have h := Layout.Paths.good_endpoints (geometryPath f) s t 0 q 0 (Fin.last L) f.first.1 dest
  simpa only [geometry_edges] using h

def interchange [DecidableEq V] (s l t r : V) : labels s l t r :=
  ⟨(1,Equiv.swap t r),rfl,rfl,.inr ⟨Equiv.swap_apply_left ..,Equiv.swap_apply_right ..⟩⟩

theorem balance [DecidableEq V] [Fintype V] (n : ℕ) (s l t r : V) :
    let F := chartFamily n s l t r
    letI := Classical.propDecidable
    2*(F.filter (fun D => Layout.Good D s t)).card=F.card := by
  classical
  let F := chartFamily n s l t r
  let p := interchange s l t r
  let flip (D : Finset (V×V)) := rename p.val D
  have square (D : Finset (V×V)) : flip (flip D)=D := by
    rw [show flip (flip D)=rename (p.val*p.val) D by exact (rename_mul ..).symm]
    have eq : p.val*p.val=1 := Prod.ext rfl (Equiv.swap_mul_self _ _)
    rw [eq,rename_one]
  have members (D : Finset (V×V)) (hd : D∈F) : flip D∈F ∧ (Layout.Good (flip D) s t ↔ ¬Layout.Good D s t) := by
    have ex : Nonempty (Chart V n s l t r D) := by simpa [F,chartFamily] using hd
    let f := ex.some
    let g := transport f p
    refine ⟨by simp [F,chartFamily,flip,show Nonempty (Chart V n s l t r (rename p.val D)) from ⟨g⟩],?_⟩
    rcases f.last with ⟨a,b⟩|⟨a,b⟩
    · have dest : g.walk (1,Fin.last n)=.inr t := by simp [g,transport,p,interchange,b]
      rw [isGood g 1 dest,isGood f 0 a];decide
    · have dest : g.walk (0,Fin.last n)=.inr t := by simp [g,transport,p,interchange,a]
      rw [isGood g 0 dest,isGood f 1 b];decide
  let eqv : Finset (V×V) ≃ Finset (V×V) := ⟨flip,flip,square,square⟩
  let yes := F.filter (fun D => Layout.Good D s t)
  let no := F.filter (fun D => ¬Layout.Good D s t)
  have card : yes.card=no.card := by
    have eq : yes.map eqv.toEmbedding=no := by
      ext D
      obtain ⟨D,rfl⟩ := eqv.surjective D
      rw [Finset.mem_map_equiv,Equiv.symm_apply_apply]
      constructor
      · intro h
        obtain ⟨hd,hg⟩ := mem_filter.mp h
        have m := members D hd
        exact mem_filter.mpr ⟨m.1,fun g => (m.2.mp g) hg⟩
      · intro h
        obtain ⟨hd,hg⟩ := mem_filter.mp h
        have m := members (flip D) hd
        rw [square] at m
        exact mem_filter.mpr ⟨m.1,m.2.mpr hg⟩
    rw [←eq,Finset.card_map]
  have total := Finset.card_filter_add_card_filter_not (s:=F) (p:=fun D => Layout.Good D s t)
  change 2*yes.card=F.card
  change yes.card+no.card=F.card at total
  omega

end PEqualNP.Outside.L_lib_2957.Orbit
namespace PEqualNP.Outside.L_lib_2957.Orbit
open Finset
variable {V W : Type} [DecidableEq V] [DecidableEq W] {L : ℕ} {s l t r : V} {D : Finset (V×V)}

def mapEdges (α β : V≃W) (D : Finset (V×V)) := D.map (α.prodCongr β).toEmbedding

def mappedChart (f : Chart V L s l t r D) (α β : V≃W) :
    Chart W L (α s) (α l) (β t) (β r) (mapEdges α β D) where
  walk := f.walk.trans (α.sumCongr β)
  first := by simp [f.first.1,f.first.2]
  last := by
    rcases f.last with ⟨a,b⟩|⟨a,b⟩ <;> simp [a,b]
  step j i := by
    obtain ⟨e,h,edge⟩ := f.step j i
    refine ⟨(α e.1,β e.2),Finset.mem_map.mpr ⟨e,h,rfl⟩,?_⟩
    rcases edge with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> simp [Along,h₁,h₂]
  card := by simp [mapEdges,f.card]

theorem map_sensor {I : Type} [DecidableEq I] (left₀ right₀ : V≃W)
    (p : PairPerm W) (base : Finset (V×V)) (free : Finset I) (edge : I→V×V) :
    rename p (mapEdges left₀ right₀ (base∪free.image edge)) =
      rename p (mapEdges left₀ right₀ base) ∪ free.image (fun i => (p.1 (left₀ (edge i).1),p.2 (right₀ (edge i).2))) := by
  classical
  ext z
  simp only [rename,mapEdges,Finset.map_union,Finset.mem_union,Finset.mem_image,Finset.mem_map]
  apply or_congr_right
  constructor
  · rintro ⟨_,⟨_,⟨i,hi,rfl⟩,rfl⟩,rfl⟩
    exact ⟨i,hi,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨_,⟨_,⟨i,hi,rfl⟩,rfl⟩,rfl⟩

end PEqualNP.Outside.L_lib_2957.Orbit

namespace PEqualNP.Outside.L_lib_2957.Layout
open Finset Orbit
variable {n k pad : ℕ}
abbrev Graph (n : ℕ) := Finset (Fin n×Fin n)

def graphName (α β : FullPort k pad≃Fin n) (p : PairPerm (Fin n)) (x : Input k) : Graph n :=
  rename p (mapEdges α β (padGraph pad (baseTarget k) (raw x x)))

noncomputable def namedChart (α β : FullPort k pad≃Fin n) (s l t r : Fin n)
    (hs : α (firstL k pad)=s) (hl : α (secondL k pad)=l) (ht : β (firstR k pad)=t) (hr : β (secondR k pad)=r)
    (x : Input k) :
    Chart (Fin n) ((3*dist k+4)+2*pad) s l t r (mapEdges α β (padGraph pad (baseTarget k) (raw x x))) := by
  simpa only [firstL,secondL,firstR,secondR] using
    (show Chart (Fin n) ((3*dist k+4)+2*pad) s l t r _ by
      rw [←hs,←hl,←ht,←hr]
      exact mappedChart (fullChart x pad) α β)

theorem correctName (α β : FullPort k pad≃Fin n) (s l t r : Fin n)
    (hs : α (firstL k pad)=s) (hl : α (secondL k pad)=l) (ht : β (firstR k pad)=t) (hr : β (secondR k pad)=r)
    (p : labels s l t r) (distinct : t≠r) (x : Input k) :
    Good (graphName α β p.val x) s t ↔
      (x.count+(if p.val.2 t=t then 0 else 1)) % 2=0 := by
  subst s;subst l;subst t;subst r
  let f := mappedChart (fullChart x pad) α β
  let g := transport f p
  have endOf (q : Fin 2) : g.walk (q,Fin.last _)=.inr (p.val.2 (β (exitName (baseTarget k) (targetRow x q)))) := by
    simp only [g,transport,f,mappedChart,Equiv.trans_apply,full_last,Equiv.sumCongr_apply,Sum.map_inr]
  have ne := distinct
  rcases p.property.2.2 with ⟨keep₀,keep₁⟩|⟨swap₀,swap₁⟩
  · rw [if_pos keep₀]
    by_cases even : x.count % 2=0
    · have dest := endOf 1
      simp only [targetRow,align,if_pos even,Equiv.trans_apply,Equiv.Perm.one_apply,
        Equiv.swap_apply_right] at dest
      have eq := Orbit.isGood g 1 (dest.trans (congrArg Sum.inr keep₀))
      simpa [graphName,firstL,firstR,even,g,f] using eq
    · have dest := endOf 0
      simp only [targetRow,align,if_neg even,Equiv.trans_apply,Equiv.swap_apply_left,
        Equiv.swap_apply_right] at dest
      have eq := Orbit.isGood g 0 (dest.trans (congrArg Sum.inr keep₀))
      simpa [graphName,firstL,firstR,even,g,f] using eq
  · have switch : p.val.2 (β (firstR k pad))≠β (firstR k pad) := fun h => ne (h.symm.trans swap₀)
    rw [if_neg switch]
    by_cases even : x.count % 2=0
    · have dest := endOf 0
      simp only [targetRow,align,if_pos even,Equiv.trans_apply,Equiv.Perm.one_apply,Equiv.swap_apply_left] at dest
      have eq := Orbit.isGood g 0 (dest.trans (congrArg Sum.inr swap₁))
      simpa [graphName,firstL,firstR,g,f,show (x.count+1) % 2≠0 by omega] using eq
    · have dest := endOf 1
      simp only [targetRow,align,if_neg even,Equiv.trans_apply,Equiv.swap_apply_right,Equiv.swap_apply_left] at dest
      have eq := Orbit.isGood g 1 (dest.trans (congrArg Sum.inr swap₁))
      simpa [graphName,firstL,firstR,g,f,show (x.count+1) % 2=0 by omega] using eq

end PEqualNP.Outside.L_lib_2957.Layout

namespace PEqualNP.Outside.L_lib_2957.Shares
open Finset
variable {α : Type} [DecidableEq α]

def overlay (J x fallback : Finset α) := (x∩J) ∪ (fallback\J)
@[simp] theorem overlay_mem (J x fallback : Finset α) (i : α) :
    i∈overlay J x fallback ↔ (i∈J ∧ i∈x) ∨ (i∉J ∧ i∈fallback) := by
  simp [overlay,and_comm]

def swapBank (J : Finset α) : (Finset α×Finset α) ≃ (Finset α×Finset α) where
  toFun t := (overlay J t.1 t.2,overlay J t.2 t.1)
  invFun t := (overlay J t.1 t.2,overlay J t.2 t.1)
  left_inv t := by
    apply Prod.ext <;> ext i <;> by_cases hi : i∈J <;> simp [hi]
  right_inv t := by
    apply Prod.ext <;> ext i <;> by_cases hi : i∈J <;> simp [hi]

def toggle (pivot : α) (x : Finset α) : Finset α := if pivot∈x then x.erase pivot else insert pivot x
@[simp] theorem toggle_mem (pivot i : α) (x : Finset α) :
    i∈toggle pivot x ↔ if i=pivot then i∉x else i∈x := by
  by_cases same : i=pivot <;> by_cases h : pivot∈x <;> simp_all [toggle]

@[simp] theorem toggle_twice (pivot : α) (x : Finset α) : toggle pivot (toggle pivot x)=x := by
  ext i;by_cases same : i=pivot <;> simp [same]

theorem parity (p : α) (x : Finset α) : (toggle p x).card % 2=(x.card+1) % 2 := by
  by_cases h : p∈x
  · have nonempty := Finset.card_pos.mpr ⟨p,h⟩
    simp [toggle,h,Finset.card_erase_of_mem];omega
  · simp [toggle,h]

def Bank (α : Type) (bit : Bool) := {s : Finset α // s.card % 2=bit.toNat}

def encode (p : α) (bit : Bool) : Bank α false ≃ Bank α bit where
  toFun a := ⟨if bit then toggle p a.1 else a.1,by
    have h := a.2
    cases bit <;> simp_all [parity] <;> omega⟩
  invFun a := ⟨if bit then toggle p a.1 else a.1,by
    have h := a.2
    cases bit <;> simp_all [parity] <;> omega⟩
  left_inv a := by apply Subtype.ext;cases bit <;> simp
  right_inv a := by apply Subtype.ext;cases bit <;> simp

def changePivot (old new : α) (bit : Bool) : Bank α false ≃ Bank α false :=
    (encode old bit).trans (encode new bit).symm

theorem sameShares (old new : α) (bit : Bool) (a : Bank α false) :
    encode new bit (changePivot old new bit a)=encode old bit a := by simp [changePivot]

end PEqualNP.Outside.L_lib_2957.Shares

namespace PEqualNP.Outside.L_lib_2957.Shares

def jointEncode {ι α : Type} [DecidableEq α] (pivot : ι → α) (bits : ι → Bool) :
    (ι → Bank α false) ≃ ((i : ι) → Bank α (bits i)) where
  toFun z i := encode (pivot i) (bits i) (z i)
  invFun z i := (encode (pivot i) (bits i)).symm (z i)
  left_inv z := by funext i; exact (encode _ _).symm_apply_apply _
  right_inv z := by funext i; exact (encode _ _).apply_symm_apply _

def changeByLabel {L ι α : Type} [DecidableEq α] (old new : L → ι → α)
    (bits : L → ι → Bool) : (L × (ι → Bank α false)) ≃ (L × (ι → Bank α false)) where
  toFun t := (t.1,fun i => changePivot (old t.1 i) (new t.1 i) (bits t.1 i) (t.2 i))
  invFun t := (t.1,fun i => (changePivot (old t.1 i) (new t.1 i) (bits t.1 i)).symm (t.2 i))
  left_inv t := by cases t; simp
  right_inv t := by cases t; simp

theorem changeByLabel_spec {L ι α : Type} [DecidableEq α] (old new : L → ι → α)
    (bits : L → ι → Bool) (t : L × (ι → Bank α false)) :
    jointEncode (new t.1) (bits t.1) ((changeByLabel old new bits t).2) =
      jointEncode (old t.1) (bits t.1) t.2 := by
  funext i
  exact sameShares _ _ _ _

theorem uniformByLabel {L ι α β : Type} [DecidableEq α] (old new : L → ι → α)
    (bits : L → ι → Bool) (read : (l : L) → ((i : ι) → Bank α (bits l i)) → β)
    (target : β) :
    Nat.card {t : L × (ι → Bank α false) //
      read t.1 (jointEncode (old t.1) (bits t.1) t.2) = target} =
    Nat.card {t : L × (ι → Bank α false) //
      read t.1 (jointEncode (new t.1) (bits t.1) t.2) = target} := by
  let e := changeByLabel old new bits
  apply Nat.card_congr
  apply e.subtypeEquiv
  intro t
  change (read t.1 (jointEncode (old t.1) (bits t.1) t.2) = target) ↔
    read t.1 (jointEncode (new t.1) (bits t.1) ((changeByLabel old new bits t).2)) = target
  rw [changeByLabel_spec]

end PEqualNP.Outside.L_lib_2957.Shares
namespace PEqualNP.Outside.L_lib_2957.Shares
open Finset
variable {α I G : Type} [DecidableEq α] {k : ℕ}
abbrev PairBits (k : ℕ) := Finset (Fin k) × Finset (Fin k)
abbrev Data (k : ℕ) (I α : Type) := (PairBits k×PairBits k)×(I→Bank α false)

def exchange (J : Finset (Fin k)) : Equiv.Perm (PairBits k×PairBits k) where
  toFun s := ((overlay J s.1.1 s.2.1,overlay J s.1.2 s.2.2),(overlay J s.2.1 s.1.1,overlay J s.2.2 s.1.2))
  invFun s := ((overlay J s.1.1 s.2.1,overlay J s.1.2 s.2.2),(overlay J s.2.1 s.1.1,overlay J s.2.2 s.1.2))
  left_inv s := by
    apply Prod.ext <;> apply Prod.ext <;> ext i <;> by_cases e : i∈J <;> simp [e]
  right_inv s := by
    apply Prod.ext <;> apply Prod.ext <;> ext i <;> by_cases e : i∈J <;> simp [e]

def adjust (p p₀ : I→α) (bits : PairBits k→I→Bool) : Equiv.Perm (Data k I α) where
  toFun s := (s.1,fun i => changePivot (p i) (p₀ i) (bits s.1.1 i) (s.2 i))
  invFun s := (s.1,fun i => (changePivot (p i) (p₀ i) (bits s.1.1 i)).symm (s.2 i))
  left_inv s := by cases s;simp
  right_inv s := by cases s;simp

def scramble (J : Finset (Fin k)) (p p₀ : I→α) (bits : PairBits k→I→Bool) : Equiv.Perm (Data k I α) :=
  ((exchange J).prodCongr (Equiv.refl _)).trans (adjust p p₀ bits)

theorem scramble_spec (J : Finset (Fin k)) (p p₀ : I→α) (bits : PairBits k→I→Bool) (s : Data k I α) :
    let z := scramble J p p₀ bits s
    z.1.1=(exchange J s.1).1 ∧
      jointEncode p₀ (bits z.1.1) z.2=jointEncode p (bits (exchange J s.1).1) s.2 := by
  refine ⟨rfl,?_⟩
  funext i
  exact sameShares .. 

theorem uniform_scramble {K G D : Type} [Fintype G] [Fintype K] [DecidableEq D]
    (F : Finset D) (read : G→K→D) (twist : G→Equiv.Perm K) (target : D)
    (h : ∀ u,F.card*(univ.filter fun g => read g u=target).card=Fintype.card G) :
    F.card*(univ.filter (fun z : G×K => read z.1 (twist z.1 z.2)=target)).card=Fintype.card G*Fintype.card K := by
  classical
  let weight (g : G) (u : K) : ℕ := if read g u=target then 1 else 0
  have each (g : G) : (∑ u : K,weight g (twist g u))=∑ u : K,weight g u := Equiv.sum_comp .. 
  have one (u : K) : F.card*(∑ g : G,weight g u)=Fintype.card G := by
    simpa only [weight,Finset.card_filter] using h u
  simp only [Finset.card_filter,Fintype.sum_prod_type]
  change F.card*(∑ g : G,∑ u : K,weight g (twist g u))=_
  simp_rw [each]
  rw [Finset.sum_comm,Finset.mul_sum]
  simp [one,Nat.mul_comm]

end PEqualNP.Outside.L_lib_2957.Shares

namespace PEqualNP.Outside.L_lib_2957.Ownership
open Finset

theorem decompose {E I X Y : Type} [DecidableEq E] [Fintype I]
    (x₀ : X) (y₀ : Y) (base A B : Finset E) (role : I→Fin 3) (edge : I→X→Y→E)
    (zero : ∀ i,role i=0 → ∀ x y,edge i x y=edge i x₀ y₀)
    (left : ∀ i,role i=1 → ∀ x y,edge i x y=edge i x y₀ ∧ edge i x y∈A)
    (right : ∀ i,role i=2 → ∀ x y,edge i x y=edge i x₀ y ∧ edge i x y∈B) :
    ∃ (H : Finset E) (P : X→Finset E) (Q : Y→Finset E),
      (∀ x,P x⊆A) ∧ (∀ y,Q y⊆B) ∧ (∀ x y,Disjoint H (P x∪Q y)) ∧
      ∀ x y,H∪P x∪Q y=base∪univ.image (fun i => edge i x y) := by
  classical
  let group (r : Fin 3) := univ.filter fun i => role i=r
  let H := base ∪ (group 0).image (fun i => edge i x₀ y₀)
  let P (x : X) := (group 1).image (fun i => edge i x y₀)
  let Q (y : Y) := (group 2).image (fun i => edge i x₀ y)
  refine ⟨H,fun x => P x\H,fun y => Q y\H,?_,?_,?_,?_⟩
  · rintro x e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_sdiff.mp he).1
    exact (left i (mem_filter.mp hi).2 x y₀).2
  · rintro y e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_sdiff.mp he).1
    exact (right i (mem_filter.mp hi).2 x₀ y).2
  · intro x y
    apply disjoint_left.mpr
    intro e h t
    rcases mem_union.mp t with t|t <;> exact (mem_sdiff.mp t).2 h
  · intro x y
    ext e
    simp only [mem_union,mem_sdiff]
    constructor
    · rintro ((h|⟨h,_⟩)|⟨h,_⟩)
      · rcases mem_union.mp h with b|v
        · exact .inl b
        · obtain ⟨i,hi,rfl⟩ := mem_image.mp v
          exact .inr (mem_image.mpr ⟨i,mem_univ _,zero i (mem_filter.mp hi).2 ..⟩)
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
        exact .inr (mem_image.mpr ⟨i,mem_univ _,(left i (mem_filter.mp hi).2 x y).1⟩)
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
        exact .inr (mem_image.mpr ⟨i,mem_univ _,(right i (mem_filter.mp hi).2 x y).1⟩)
    · rintro (hb|h)
      · exact .inl (.inl (mem_union_left _ hb))
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      by_cases fixed : edge i x y∈H
      · exact .inl (.inl fixed)
      have atRole : role i=0 ∨ role i=1 ∨ role i=2 := by
        have := (role i).isLt;simp only [Fin.ext_iff];omega
      rcases atRole with eq|eq|eq
      · exact False.elim (fixed (mem_union_right _ (mem_image.mpr ⟨i,
          mem_filter.mpr ⟨mem_univ _,eq⟩,(zero i eq x y).symm⟩)))
      · exact .inl (.inr ⟨mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,eq⟩,(left i eq x y).1.symm⟩,fixed⟩)
      · exact .inr ⟨mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,eq⟩,(right i eq x y).1.symm⟩,fixed⟩

end PEqualNP.Outside.L_lib_2957.Ownership
namespace PEqualNP.Outside.L_lib_2957.Layout
open Finset Shares
variable {k b : ℕ} {V : Type} [DecidableEq V]
abbrev Idx (k : ℕ) := Fin k×Fin 6
abbrev Masks (k b : ℕ) := Idx k→Shares.Bank (Fin b) false

def levelBit (X Y : Finset (Fin k)) (z : Idx k) : Bool := ownerBit (decide (z.1∈X)) (decide (z.1∈Y)) z.2

def pattern (pivot : Idx k→Fin b) (M : Masks k b) (X Y : Finset (Fin k)) (i : Fin k) (h : Fin 6) :=
  (encode (pivot (i,h)) (levelBit X Y (i,h)) (M (i,h))).val

theorem pattern_parity (pivot : Idx k→Fin b) (M : Masks k b) (X Y : Finset (Fin k)) (i : Fin k) (h : Fin 6) :
    (pattern pivot M X Y i h).card % 2=(ownerBit (decide (i∈X)) (decide (i∈Y)) h).toNat :=
  (encode (pivot (i,h)) (levelBit X Y (i,h)) (M (i,h))).property

def actual (nz : 0<b) (pivot : Idx k→Fin b) (M : Masks k b) (X Y : Finset (Fin k)) : Input (stages k b) :=
  program nz (pattern pivot M X Y) X Y (pattern_parity pivot M X Y)

theorem offPivot (i p : Fin b) (ne : i≠p) (M : Shares.Bank (Fin b) false) (c : Bool) :
    i∈(encode p c M).val ↔ i∈M.val := by
  cases c
  · rfl
  · change i∈toggle p M.val ↔ i∈M.val
    simp [ne]

theorem outsideSwap (h : Fin 6) (q : Lane) (left : q≠leftLane h) (right : q≠rightLane h) (c : Bool) :
    single (stageSwap h) c q=q := by
  cases c <;> simp [single,asSwap,Equiv.swap_apply_of_ne_of_ne left right]

theorem inSwap (h : Fin 6) (q : Lane) (inside : q=leftLane h ∨ q=rightLane h) (c : Bool) :
    single (stageSwap h) c q=leftLane h ∨ single (stageSwap h) c q=rightLane h := by
  rcases inside with rfl|rfl <;> cases c <;> simp [single,asSwap]

def SquareAt (h : Fin 6) (L R : Lane→V) (A : Finset (V×V)) :=
  ∀ a,a=leftLane h ∨ a=rightLane h → ∀ b,b=leftLane h ∨ b=rightLane h → (L a,R b)∈A

theorem local_stage (A B : Finset (V×V)) (L R : Lane→V) (i : Fin k) (h : Fin 6) (j : Fin b) (q : Lane)
    (J fx fy : Finset (Fin k)) (pv : Idx k→Fin b) (M : Masks k b)
    (eligible : i∈J → j=pv (i,h) → SquareAt h L R (if h.val % 3=0 then A else B)) :
    let edge := fun x y : Finset (Fin k) => (L (single (stageSwap h)
      (decide (j∈pattern pv M (overlay J x fx) (overlay J y fy) i h)) q),R q)
    ∃ role : Fin 3,
      (role=0 → ∀ x y,edge x y=edge ∅ ∅) ∧
      (role=1 → ∀ x y,edge x y=edge x ∅ ∧ edge x y∈A) ∧
      (role=2 → ∀ x y,edge x y=edge ∅ y ∧ edge x y∈B) := by
  classical
  intro edge
  have unchanged (hh : ∀ x y,edge x y=edge ∅ ∅) : ∃ role : Fin 3,
      (role=0 → ∀ x y,edge x y=edge ∅ ∅) ∧ (role=1 → ∀ x y,edge x y=edge x ∅ ∧ edge x y∈A) ∧
      (role=2 → ∀ x y,edge x y=edge ∅ y ∧ edge x y∈B) := ⟨0,fun _ => hh,by intro no;omega,by intro no;omega⟩
  have sameBit (x y x' y' : Finset (Fin k)) (eq :
      levelBit (overlay J x fx) (overlay J y fy) (i,h)=levelBit (overlay J x' fx) (overlay J y' fy) (i,h)) :
      edge x y=edge x' y' := congrArg (fun c : Bool =>
        (L (single (stageSwap h) (decide (j∈(encode (pv (i,h)) c (M (i,h))).val)) q),R q)) eq
  by_cases live : i∈J
  · by_cases p : j=pv (i,h)
    · by_cases moved : q=leftLane h ∨ q=rightLane h
      · have covered (x y : Finset (Fin k)) : edge x y ∈ (if h.val % 3=0 then A else B) :=
          eligible live p _ (inSwap h q moved _) _ moved
        by_cases alice : h.val % 3=0
        · refine ⟨1,by intro no;omega,fun _ x y => ⟨?_,by simpa [alice] using covered x y⟩,by intro no;omega⟩
          apply sameBit
          change (if h.val % 3=0 then _ else _)=(if h.val % 3=0 then _ else _)
          simp only [if_pos alice]
        · refine ⟨2,by intro no;omega,by intro no;omega,fun _ x y => ⟨?_,by simpa [alice] using covered x y⟩⟩
          apply sameBit
          change (if h.val % 3=0 then _ else _)=(if h.val % 3=0 then _ else _)
          simp only [if_neg alice]
      · apply unchanged
        intro x y
        simp only [not_or] at moved
        simp [edge,outsideSwap h q moved.1 moved.2]
    · apply unchanged
      intro x y
      simp [edge,pattern,offPivot j _ p]
  · apply unchanged
    intro x y
    apply sameBit
    unfold levelBit
    congr 1 <;> by_cases qx : i∈fx <;> by_cases qy : i∈fy <;> simp [overlay_mem,live,qx,qy]

end PEqualNP.Outside.L_lib_2957.Layout
namespace PEqualNP.Outside.L_lib_2957.Layout
open Finset Orbit
abbrev Attempt (k b : ℕ) := Fin k × Fin 6 × Fin b

theorem below {k b : ℕ} (z : Attempt k b) : offset b z.1 z.2.1 + z.2.2.val < stages k b := by
  have a : 6*z.1.val+z.2.1.val+1≤6*k := by have := z.1.isLt;have := z.2.1.isLt;omega
  have h := Nat.mul_le_mul_right b a
  have j := z.2.2.isLt
  change (6*z.1.val+z.2.1.val)*b+z.2.2.val < (6*k)*b
  calc
    _ < (6*z.1.val+z.2.1.val)*b+b := Nat.add_lt_add_left j _
    _ = (6*z.1.val+z.2.1.val+1)*b := (Nat.succ_mul ..).symm
    _ ≤ _ := h

def station {k b : ℕ} (z : Attempt k b) : Fin (levels (stages k b)) :=
  ⟨offset b z.1 z.2.1+z.2.2.val,Nat.lt_succ_of_lt (below z)⟩

theorem station_decode {k b : ℕ} (nz : 0<b) (z : Attempt k b) :
    (station z).val/b/6=z.1.val ∧ (station z).val/b % 6=z.2.1.val ∧ (station z).val % b=z.2.2.val := by
  have h : (station z).val/b=6*z.1.val+z.2.1.val := by
    change ((6*z.1.val+z.2.1.val)*b+z.2.2.val)/b=_
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ nz,Nat.div_eq_of_lt z.2.2.isLt,Nat.zero_add]
  have lt := z.2.1.isLt
  refine ⟨by rw [h];omega,by rw [h];omega,?_⟩
  simp [station,offset,Nat.add_mod,Nat.mod_eq_of_lt z.2.2.isLt]

theorem station_inj {k b : ℕ} (nz : 0<b) : Function.Injective (station (k:=k) (b:=b)) := by
  intro z z' eq
  have h := station_decode nz z
  rw [eq] at h
  have j := station_decode nz z'
  exact Prod.ext (Fin.ext (h.1.symm.trans j.1))
    (Prod.ext (Fin.ext (h.2.1.symm.trans j.2.1)) (Fin.ext (h.2.2.symm.trans j.2.2)))

def whichLane (h : Fin 6) (q : Fin 2) := if q=0 then leftLane h else rightLane h
theorem which_inj (h : Fin 6) : Function.Injective (whichLane h) := by
  intro p q;fin_cases p <;> fin_cases q <;> simp [whichLane,lane_ne h,Ne.symm (lane_ne h)]

def addr {k b pad : ℕ} (z : Attempt k b×Fin 2) : FullPort (stages k b) pad :=
  .inl (.wire (station z.1) (whichLane z.1.2.1 z.2))

theorem addr_inj {k b pad : ℕ} (nz : 0<b) : Function.Injective (addr (k:=k) (b:=b) (pad:=pad)) := by
  rintro ⟨a,i⟩ ⟨c,j⟩ eq
  have h := Sum.inl.inj eq
  change Port.wire (station a) (whichLane a.2.1 i)=Port.wire (station c) (whichLane c.2.1 j) at h
  obtain ⟨t,r⟩ := Port.wire.inj h
  obtain rfl := station_inj nz t
  exact Prod.ext rfl (which_inj _ r)

theorem addr_root {k b pad : ℕ} (z : Attempt k b×Fin 2) :
    addr (pad:=pad) z ≠ firstL (stages k b) pad ∧ addr (pad:=pad) z≠secondL (stages k b) pad ∧
    addr (pad:=pad) z ≠ firstR (stages k b) pad ∧ addr (pad:=pad) z≠secondR (stages k b) pad := by
  by_cases pos : 0<pad <;> simp [addr,firstL,secondL,firstR,secondR,exitName,baseTarget,pos]

end PEqualNP.Outside.L_lib_2957.Layout

namespace PEqualNP.Outside.L_lib_2957.Square
open Finset
variable {X Y : Type} [Fintype X] [Fintype Y]

def shared (a : X→Y→ℕ) (x z : X) := ∑ y,a x y*a z y
def cycles (a : X→Y→ℕ) := ∑ x,∑ z,(shared a x z)^2

theorem sidorenko (a : X→Y→ℕ) :
    (∑ x,∑ y,a x y)^4 ≤ (Fintype.card X * Fintype.card Y)^2*cycles a := by
  have cs {I : Type} [Fintype I] (f : I→ℕ) :
      (∑ i,f i)^2≤Fintype.card I*(∑ i,(f i)^2) := by
    simpa only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,Nat.cast_id] using
      Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset I) (fun _ => (1:ℕ)) f
  have common : (∑ y,(∑ x,a x y)^2)=∑ x,∑ z,shared a x z := by
    simp_rw [pow_two,Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    exact Finset.sum_comm
  have h := cs (fun y => ∑ x,a x y)
  rw [common,Finset.sum_comm] at h
  have j := cs (fun z : X×X => shared a z.1 z.2)
  simp only [Fintype.sum_prod_type,Fintype.card_prod] at j
  calc
    _ = ((∑ x,∑ y,a x y)^2)^2 := by ring
    _ ≤ (Fintype.card Y*(∑ x,∑ z,shared a x z))^2 := Nat.pow_le_pow_left h 2
    _ = (Fintype.card Y)^2*(∑ x,∑ z,shared a x z)^2 := mul_pow ..
    _ ≤ (Fintype.card Y)^2*((Fintype.card X * Fintype.card X)*cycles a) := Nat.mul_le_mul_left _ j
    _ = _ := by ring

end PEqualNP.Outside.L_lib_2957.Square
namespace PEqualNP.Outside.L_lib_2957.Square
open Finset
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
abbrev Tuple (X Y : Type) := (X×X)×(Y×Y)
def edges (A : Finset (X×Y)) (x : X) (y : Y) : ℕ := if (x,y)∈A then 1 else 0
def complete (A : Finset (X×Y)) (z : Tuple X Y) : Prop :=
  (z.1.1,z.2.1)∈A ∧ (z.1.1,z.2.2)∈A ∧ (z.1.2,z.2.1)∈A ∧ (z.1.2,z.2.2)∈A
instance (A : Finset (X×Y)) (z : Tuple X Y) : Decidable (complete A z) := by unfold complete;infer_instance
def distinct (z : Tuple X Y) : Prop := z.1.1≠z.1.2 ∧ z.2.1≠z.2.2
instance (z : Tuple X Y) : Decidable (distinct z) := by unfold distinct;infer_instance
def squares (A : Finset (X×Y)) := univ.filter (fun z => complete A z ∧ distinct z)

theorem sum_edges (A : Finset (X×Y)) : (∑ x,∑ y,edges A x y)=A.card := by
  have flat : (∑ z : X×Y,edges A z.1 z.2)=∑ x,∑ y,edges A x y := Fintype.sum_prod_type _
  rw [←flat]
  simp [edges,←sum_filter]

theorem cycle_count (A : Finset (X×Y)) :
    cycles (edges A)=(univ.filter (complete A)).card := by
  classical
  have exp (x z : X) : (shared (edges A) x z)^2=
      ∑ y,∑ t,if complete A ((x,z),(y,t)) then (1:ℕ) else 0 := by
    rw [shared,pow_two,Finset.sum_mul_sum]
    apply sum_congr rfl;intro y _
    apply sum_congr rfl;intro t _
    simp only [edges,complete]
    split_ifs <;> simp_all
  simp only [cycles,exp]
  have flat : (∑ z : Tuple X Y,if complete A z then (1:ℕ) else 0)=
      ∑ x,∑ z,∑ y,∑ t,if complete A ((x,z),(y,t)) then (1:ℕ) else 0 := by
    simp only [Fintype.sum_prod_type]
  rw [←flat,←sum_filter];simp

theorem degenerates :
    (univ.filter (fun z : Tuple X Y => ¬distinct z)).card ≤
      Fintype.card X*(Fintype.card Y)^2+(Fintype.card X)^2*Fintype.card Y := by
  classical
  let a (z : X×(Y×Y)) : Tuple X Y := ((z.1,z.1),z.2)
  let b (z : (X×X)×Y) : Tuple X Y := (z.1,(z.2,z.2))
  have sub : (univ.filter (fun z : Tuple X Y => ¬distinct z))⊆univ.image a ∪ univ.image b := by
    rintro ⟨⟨x,z⟩,y,t⟩ hz
    by_cases same : x=z
    · subst z
      exact mem_union_left _ (mem_image.mpr ⟨(x,y,t),mem_univ _,rfl⟩)
    · have eq : y=t := by
        by_contra ne
        exact (mem_filter.mp hz).2 ⟨same,ne⟩
      subst t
      exact mem_union_right _ (mem_image.mpr ⟨((x,z),y),mem_univ _,rfl⟩)
  apply le_trans (card_le_card sub) ((Finset.card_union_le ..).trans ?_)
  have h := Nat.add_le_add (Finset.card_image_le (f:=a) (s:=univ)) (Finset.card_image_le (f:=b) (s:=univ))
  simpa [Fintype.card_prod,pow_two] using h

theorem cycles_le (A : Finset (X×Y)) :
    cycles (edges A)≤(squares A).card+
      (Fintype.card X*(Fintype.card Y)^2+(Fintype.card X)^2*Fintype.card Y) := by
  classical
  rw [cycle_count]
  have sub : univ.filter (complete A) ⊆ squares A ∪ univ.filter (fun z : Tuple X Y => ¬distinct z) := by
    intro z hz
    by_cases good : distinct z
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2,good⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,good⟩)
  exact (card_le_card sub).trans ((Finset.card_union_le ..).trans (Nat.add_le_add_left degenerates _))

end PEqualNP.Outside.L_lib_2957.Square
namespace PEqualNP.Outside.L_lib_2957.Square
open Finset
variable {n : ℕ}
abbrev Bank (n : ℕ) := Finset (Fin n×Fin n)
def free (A : Bank n) (S T : Finset (Fin n)) := A.filter fun z => z.1∉S ∧ z.2∉T

theorem leftover (A : Bank n) (S T : Finset (Fin n)) :
    A.card≤(free A S T).card+n*(S.card+T.card) := by
  classical
  have sub : A ⊆ free A S T ∪ ((S×ˢuniv)∪(univ×ˢT)) := by
    rintro ⟨x,y⟩ mem
    by_cases left : x∈S
    · exact mem_union_right _ (mem_union_left _ (mem_product.mpr ⟨left,mem_univ _⟩))
    by_cases right : y∈T
    · exact mem_union_right _ (mem_union_right _ (mem_product.mpr ⟨mem_univ _,right⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨mem,left,right⟩)
  have h := (card_le_card sub).trans (Finset.card_union_le ..)
  have j := Finset.card_union_le (S×ˢ(univ : Finset (Fin n))) ((univ : Finset (Fin n))×ˢT)
  apply h.trans
  apply Nat.add_le_add_left
  simpa only [Finset.card_product,Finset.card_univ,Fintype.card_fin,Nat.mul_add,Nat.mul_comm S.card n] using j

theorem free_density {d : ℕ} (A : Bank n) (S T : Finset (Fin n))
    (owner : n*n≤d*A.card) (few : 2*d*(S.card+T.card)≤n) :
    n*n≤(2*d)*(free A S T).card := by
  have h := owner.trans (Nat.mul_le_mul_left d (leftover A S T))
  have j := Nat.mul_le_mul_left n few
  rw [Nat.mul_add] at h
  nlinarith

theorem square_probability {d : ℕ} (A : Bank n) (S T : Finset (Fin n)) (hn : 0<n)
    (owner : n*n≤d*A.card) (few : 2*d*(S.card+T.card)≤n) (room : 64*d^4≤n) :
    n^4≤32*d^4*(squares (free A S T)).card := by
  let Z := free A S T
  have dense : n*n≤(2*d)*Z.card := free_density A S T owner few
  have sid := sidorenko (edges Z)
  rw [sum_edges,Fintype.card_fin] at sid
  have all := cycles_le Z
  simp only [Fintype.card_fin] at all
  have h : n^4*(n^4)≤ n^4*(16*d^4*((squares Z).card+2*n^3)) := by
    calc
      _ = (n*n)^4 := by ring
      _ ≤ ((2*d)*Z.card)^4 := Nat.pow_le_pow_left dense 4
      _ = 16*d^4*Z.card^4 := by ring
      _ ≤ 16*d^4*((n*n)^2*cycles (edges Z)) := Nat.mul_le_mul_left _ sid
      _ ≤ 16*d^4*((n*n)^2*((squares Z).card+(n*n^2+n^2*n))) := by gcongr
      _ = _ := by ring
  have simple := Nat.le_of_mul_le_mul_left h (pow_pos hn 4)
  have trim := Nat.mul_le_mul_right (n^3) room
  change n^4≤32*d^4*(squares Z).card
  nlinarith only [simple,trim]

end PEqualNP.Outside.L_lib_2957.Square

namespace PEqualNP.Outside.L_lib_2957.Exposure
open Finset
variable {V : Type} [DecidableEq V]

theorem fix_pair (S : Finset V) (a b c d : V) (ab : a≠b) (cd : c≠d)
    (ha : a∉S) (hb : b∉S) (hc : c∉S) (hd : d∉S) :
    ∃ σ : Equiv.Perm V,σ a=c ∧ σ b=d ∧ ∀ z∈S,σ z=z := by
  let τ := Equiv.swap a c
  have ac : τ a=c := Equiv.swap_apply_left ..
  have bc : τ b≠c := fun eq => ab ((τ.injective (eq.trans ac.symm)).symm)
  have fix (z : V) (hz : z∈S) : τ z=z :=
    Equiv.swap_apply_of_ne_of_ne (fun h => ha (h ▸ hz)) (fun h => hc (h ▸ hz))
  have fresh : τ b∉S := by
    intro t
    have eq := fix (τ b) t
    exact hb (τ.injective eq ▸ t)
  refine ⟨τ.trans (Equiv.swap (τ b) d),?_,?_,?_⟩
  · simp only [Equiv.trans_apply,ac,Equiv.swap_apply_of_ne_of_ne (Ne.symm bc) cd]
  · exact Equiv.swap_apply_left ..
  · intro z hz
    rw [Equiv.trans_apply,fix z hz]
    exact Equiv.swap_apply_of_ne_of_ne (fun h => fresh (h ▸ hz)) (fun h => hd (h ▸ hz))

theorem fiberFraction {X T : Type} [DecidableEq T] (seed : Finset X) (pool owned : Finset T) (next : X→T)
    (sub : owned⊆pool) (range : ∀ z∈seed,next z∈pool)
    (flat : ∀ a∈pool,∀ b∈pool,
      (seed.filter (fun z => next z=a)).card=(seed.filter (fun z => next z=b)).card)
    (b : ℕ) (dense : pool.card≤b*owned.card) :
    seed.card ≤ b*(seed.filter (fun z => next z∈owned)).card := by
  classical
  by_cases se : seed.Nonempty
  · obtain ⟨z,hz⟩ := se
    let m := (seed.filter fun i => next i=next z).card
    have sumEq (U : Finset T) (ss : U⊆pool) :
      (seed.filter (fun i => next i∈U)).card=U.card*m := by
      have h := Finset.sum_card_fiberwise_eq_card_filter seed U next
      rw [Finset.sum_congr rfl (fun a ha => flat a (ss ha) _ (range z hz)),Finset.sum_const,nsmul_eq_mul] at h
      exact h.symm
    have all : seed.filter (fun z => next z∈pool)=seed := Finset.filter_true_of_mem range
    have sa := sumEq pool (fun _ h => h)
    rw [all] at sa
    rw [sa,sumEq owned sub]
    simpa [Nat.mul_assoc] using Nat.mul_le_mul_right m dense
  · simp [Finset.not_nonempty_iff_eq_empty.mp se]

end PEqualNP.Outside.L_lib_2957.Exposure

namespace PEqualNP.Outside.L_lib_2957.Exposure
open Finset Square
abbrev Relab (n : ℕ) := Equiv.Perm (Fin n)×Equiv.Perm (Fin n)
def selection {n : ℕ} (sites : Tuple (Fin n) (Fin n)) (p : Relab n) : Tuple (Fin n) (Fin n) :=
  ((p.1 sites.1.1,p.1 sites.1.2),(p.2 sites.2.1,p.2 sites.2.2))

def available {n : ℕ} (S T : Finset (Fin n)) (z : Tuple (Fin n) (Fin n)) : Prop :=
  distinct z ∧ z.1.1∉S ∧ z.1.2∉S ∧ z.2.1∉T ∧ z.2.2∉T
instance {n : ℕ} (S T : Finset (Fin n)) (z : Tuple (Fin n) (Fin n)) : Decidable (available S T z) := by
  unfold available;infer_instance

theorem stepBound {n d : ℕ} (A : Bank n) (S T : Finset (Fin n)) (hn : 0<n)
    (density : n*n≤d*A.card) (few : 2*d*(S.card+T.card)≤n) (room : 64*d^4≤n)
    (seeds : Finset (Relab n)) (sites : Tuple (Fin n) (Fin n))
    (fresh : ∀ p∈seeds,available S T (selection sites p))
    (invariant : ∀ σ τ : Equiv.Perm (Fin n),(∀ z∈S,σ z=z) → (∀ z∈T,τ z=z) →
      ∀ p : Relab n,p∈seeds ↔ (σ*p.1,τ*p.2)∈seeds) :
    seeds.card ≤ 32*d^4*(seeds.filter (fun p => complete A (selection sites p))).card := by
  classical
  let pool := univ.filter (available S T)
  let good := squares (free A S T)
  have sub : good⊆pool := by
    intro a ha
    obtain ⟨f,v⟩ := (mem_filter.mp ha).2
    exact mem_filter.mpr ⟨mem_univ _,v,(mem_filter.mp f.1).2.1,(mem_filter.mp f.2.2.1).2.1,
      (mem_filter.mp f.1).2.2,(mem_filter.mp f.2.1).2.2⟩
  have sz : pool.card≤n^4 := by
    apply (Finset.card_filter_le ..).trans
    simp [Tuple,Fintype.card_prod,pow_succ,Nat.mul_assoc]
  have flat (a : Tuple (Fin n) (Fin n)) (aa : a∈pool) (b : Tuple (Fin n) (Fin n)) (bb : b∈pool) :
      (seeds.filter (fun p => selection sites p=a)).card=(seeds.filter (fun p => selection sites p=b)).card := by
    obtain ⟨av,al,ar,atop,ab⟩ := (mem_filter.mp aa).2
    obtain ⟨bv,bl,br,bt,bb'⟩ := (mem_filter.mp bb).2
    obtain ⟨σ,s₁,s₂,sfix⟩ := fix_pair S _ _ _ _ av.1 bv.1 al ar bl br
    obtain ⟨τ,t₁,t₂,tfix⟩ := fix_pair T _ _ _ _ av.2 bv.2 atop ab bt bb'
    let e := (Equiv.mulLeft σ).prodCongr (Equiv.mulLeft τ)
    let re(z : Tuple (Fin n) (Fin n)) : Tuple (Fin n) (Fin n) :=
      ((σ z.1.1,σ z.1.2),(τ z.2.1,τ z.2.2))
    have rm : re a=b := by ext <;> simp [re,s₁,s₂,t₁,t₂]
    have inj : Function.Injective re := by
      rintro ⟨⟨x,y⟩,z,w⟩ ⟨⟨x',y'⟩,z',w'⟩ h
      simp only [re,Prod.mk.injEq,Equiv.apply_eq_iff_eq] at h
      simp [h]
    have eq : (seeds.filter (fun p => selection sites p=a)).map e.toEmbedding =
        seeds.filter (fun p => selection sites p=b) := by
      ext p
      obtain ⟨p,rfl⟩ := e.surjective p
      rw [Finset.mem_map_equiv,Equiv.symm_apply_apply]
      simp only [mem_filter]
      have same : selection sites (e p)=re (selection sites p) := rfl
      rw [←rm,same,inj.eq_iff]
      exact and_congr_left (fun _ => invariant σ τ sfix tfix p)
    rw [←eq,Finset.card_map]
  have all := fiberFraction seeds pool good (selection sites) sub
    (fun p hp => mem_filter.mpr ⟨mem_univ _,fresh p hp⟩) flat (32*d^4)
    (sz.trans (square_probability A S T hn density few room))
  apply all.trans
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hm,hg⟩ := mem_filter.mp hp
  have f := (mem_filter.mp hg).2.1
  exact mem_filter.mpr ⟨hm,(mem_filter.mp f.1).1,(mem_filter.mp f.2.1).1,
    (mem_filter.mp f.2.2.1).1,(mem_filter.mp f.2.2.2).1⟩

end PEqualNP.Outside.L_lib_2957.Exposure
namespace PEqualNP.Outside.L_lib_2957.Exposure
open Finset Square
variable {n d : ℕ}
def history (S T : Finset (Fin n)) (p : Relab n) : (S→Fin n)×(T→Fin n) :=
  (fun i => p.1 i,fun j => p.2 j)

theorem prefixBound (A : Bank n) (S T : Finset (Fin n)) (sites : Tuple (Fin n) (Fin n))
    (hn : 0<n) (density : n*n≤d*A.card) (few : 2*d*(S.card+T.card)≤n) (room : 64*d^4≤n)
    (newSites : available S T sites) (seeds : Finset (Relab n))
    (observed : ∀ p q,history S T p=history S T q → (p∈seeds ↔ q∈seeds)) :
    seeds.card≤32*d^4*(seeds.filter (fun p => complete A (selection sites p))).card := by
  classical
  let key := history S T
  let keys := seeds.image key
  let bucket (c : (S→Fin n)×(T→Fin n)) := seeds.filter (fun q => key q=c)
  let ok (p : Relab n) := complete A (selection sites p)
  let yes := seeds.filter ok
  have point (c : (S→Fin n)×(T→Fin n)) (hc : c∈keys) :
      (bucket c).card ≤ 32*d^4*((bucket c).filter ok).card := by
    obtain ⟨rep,_,rfl⟩ := mem_image.mp hc
    let U := S.image rep.1
    let V := T.image rep.2
    have keep (p : Relab n) (e : key p=key rep) :
        (∀ a∈S,p.1 a=rep.1 a) ∧ (∀ a∈T,p.2 a=rep.2 a) :=
      ⟨fun a ha => congrArg (fun v : (S→Fin n)×(T→Fin n) => v.1 ⟨a,ha⟩) e,
       fun a ha => congrArg (fun v : (S→Fin n)×(T→Fin n) => v.2 ⟨a,ha⟩) e⟩
    have sz : 2*d*(U.card+V.card)≤n := by
      simpa only [U,V,Finset.card_image_of_injective _ rep.1.injective,Finset.card_image_of_injective _ rep.2.injective] using few
    apply stepBound A U V hn density sz room
    · intro p hp
      obtain ⟨px,py⟩ := keep p (mem_filter.mp hp).2
      have lf (v : Fin n) (hv : v∉S) : p.1 v∉U := by
        intro h
        obtain ⟨a,ha,eq⟩ := mem_image.mp h
        exact hv (p.1.injective ((px a ha).trans eq) ▸ ha)
      have rt (v : Fin n) (hv : v∉T) : p.2 v∉V := by
        intro h
        obtain ⟨a,ha,eq⟩ := mem_image.mp h
        exact hv (p.2.injective ((py a ha).trans eq) ▸ ha)
      exact ⟨⟨fun e => newSites.1.1 (p.1.injective e),fun e => newSites.1.2 (p.2.injective e)⟩,
        lf _ newSites.2.1,lf _ newSites.2.2.1,rt _ newSites.2.2.2.1,rt _ newSites.2.2.2.2⟩
    · intro σ τ lf rt p
      let q : Relab n := (σ*p.1,τ*p.2)
      have fixedKey : key q=key rep ↔ key p=key rep := by
        constructor
        · intro h
          obtain ⟨px,py⟩ := keep q h
          apply Prod.ext
          · funext i
            exact σ.injective ((px i i.property).trans (lf _ (mem_image_of_mem _ i.property)).symm)
          · funext i
            exact τ.injective ((py i i.property).trans (rt _ (mem_image_of_mem _ i.property)).symm)
        · intro h
          obtain ⟨px,py⟩ := keep p h
          apply Prod.ext
          · funext i
            exact (congrArg σ (px i i.property)).trans (lf _ (mem_image_of_mem _ i.property))
          · funext i
            exact (congrArg τ (py i i.property)).trans (rt _ (mem_image_of_mem _ i.property))
      change p∈bucket (key rep) ↔ q∈bucket (key rep)
      simp only [bucket,mem_filter]
      constructor
      · rintro ⟨inP,hP⟩
        have hQ := fixedKey.mpr hP
        exact ⟨(observed p q (hP.trans hQ.symm)).mp inP,hQ⟩
      · rintro ⟨inQ,hQ⟩
        have hP := fixedKey.mp hQ
        exact ⟨(observed p q (hP.trans hQ.symm)).mpr inQ,hP⟩
  have group (X : Finset (Relab n)) (hx : X⊆seeds) :
      (∑ c∈keys,(X.filter (fun p => key p=c)).card)=X.card := by
    rw [Finset.sum_card_fiberwise_eq_card_filter,Finset.filter_true_of_mem (fun p hp => mem_image_of_mem _ (hx hp))]
  have trim (c) : (bucket c).filter ok=yes.filter (fun p => key p=c) := by
    ext p;simp [bucket,yes,and_assoc,and_comm,and_left_comm]
  calc
    _ = ∑ c∈keys,(bucket c).card := (group seeds (fun _ h => h)).symm
    _ ≤ ∑ c∈keys,32*d^4*((bucket c).filter ok).card := sum_le_sum point
    _ = 32*d^4*yes.card := by simp_rw [trim];rw [←mul_sum,group yes (Finset.filter_subset ..)]

end PEqualNP.Outside.L_lib_2957.Exposure


namespace PEqualNP.Outside.L_lib_2957
open Finset

def pastMiss {k : Nat} {Ω : Type} [Fintype Ω] (J : Ω → Finset (Fin k)) (u : Ω) (i : Nat) :=
  ((Finset.univ \ J u).filter (fun j => j.val < i)).card

theorem finiteMoment {k : Nat} {Ω : Type} [Fintype Ω] (J : Ω → Finset (Fin k))
    (cap : ∀ (i : Fin k) (a : Nat),
      let bucket := Finset.univ.filter (fun u => pastMiss J u i.val = a)
      8*(bucket.filter (fun u => i ∉ J u)).card ≤ 3*bucket.card) :
    16^k*(∑ u, 2^(k-(J u).card)) ≤ 11^k*(Fintype.card Ω)*2^k := by
  classical
  have advance (u : Ω) (i : Fin k) : pastMiss J u (i.val+1) =
      pastMiss J u i.val + (if i ∈ J u then 0 else 1) := by
    unfold pastMiss
    let T := (Finset.univ \ J u).filter (fun j => j.val < i.val)
    by_cases h : i ∈ J u
    · have eq : ((Finset.univ \ J u).filter (fun j => j.val < i.val+1)) = T := by
        ext j
        simp only [T,Finset.mem_filter,Finset.mem_sdiff,Finset.mem_univ,true_and]
        constructor
        · rintro ⟨hj,lt⟩
          exact ⟨hj,by have ne : j.val ≠ i.val := fun eq => hj (Fin.ext eq ▸ h); omega⟩
        · rintro ⟨hj,lt⟩; exact ⟨hj,by omega⟩
      simp only [eq,h,if_true,Nat.add_zero,T]
    · have eq : ((Finset.univ \ J u).filter (fun j => j.val < i.val+1)) = insert i T := by
        ext j
        simp only [T,Finset.mem_filter,Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_insert]
        constructor
        · rintro ⟨hj,lt⟩
          by_cases he : j.val=i.val
          · exact Or.inl (Fin.ext he)
          · exact Or.inr ⟨hj,by omega⟩
        · rintro (rfl|⟨hj,lt⟩)
          · exact ⟨h,by omega⟩
          · exact ⟨hj,by omega⟩
      rw [eq,Finset.card_insert_of_notMem (by simp [T]),if_neg h]
  let mass (t : Nat) := ∑ u : Ω, 2^(pastMiss J u t)
  have step (i : Fin k) : 8*mass (i.val+1) ≤ 11*mass i.val := by
    let key := fun u : Ω => pastMiss J u i.val
    let cells := Finset.univ.image key
    have sumby (w : Ω → Nat) : (∑ a ∈ cells, ∑ u ∈ Finset.univ.filter (key · = a), w u) = ∑ u, w u :=
      Finset.sum_fiberwise_of_maps_to (fun u hu => Finset.mem_image_of_mem key hu) _
    unfold mass
    rw [←sumby (fun u => 2^pastMiss J u (i.val+1)),←sumby (fun u => 2^pastMiss J u i.val),Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    let B := Finset.univ.filter (key · = a)
    have eq1 : (∑ u ∈ B, 2^pastMiss J u (i.val+1)) = (B.card+(B.filter (fun u => i ∉ J u)).card)*2^a := by
      calc
        _ = ∑ u ∈ B, (2^a+(if i ∉ J u then 2^a else 0)) := by
          apply Finset.sum_congr rfl
          intro u hu
          have ea : pastMiss J u i.val = a := (Finset.mem_filter.mp hu).2
          rw [advance,ea]
          by_cases h : i ∈ J u <;> simp [h,pow_succ] <;> omega
        _ = _ := by
          rw [Finset.sum_add_distrib,←Finset.sum_filter]
          simp [Nat.add_mul]
    have eq0 : (∑ u ∈ B, 2^pastMiss J u i.val) = B.card*2^a := by
      calc
        _ = ∑ _u ∈ B, 2^a := Finset.sum_congr rfl fun u hu => congrArg (2^·) (show pastMiss J u i.val=a from (Finset.mem_filter.mp hu).2)
        _ = _ := by simp
    rw [eq1,eq0,←Nat.mul_assoc,←Nat.mul_assoc]
    apply Nat.mul_le_mul_right
    have h : 8*(B.filter (fun u => i ∉ J u)).card ≤ 3*B.card := cap i a
    omega
  have iter (j : Nat) (hj : j≤k) : 8^j*mass j ≤ 11^j*(Fintype.card Ω) := by
    induction j with
    | zero => simp [mass,pastMiss]
    | succ j ih =>
      have st := step ⟨j,by omega⟩
      calc
        8^(j+1)*mass (j+1) = 8^j*(8*mass (j+1)) := by ring
        _ ≤ 8^j*(11*mass j) := Nat.mul_le_mul_left _ st
        _ = 11*(8^j*mass j) := by ring
        _ ≤ 11*(11^j*(Fintype.card Ω)) := Nat.mul_le_mul_left _ (ih (by omega))
        _ = 11^(j+1)*(Fintype.card Ω) := by ring
  have fin (u : Ω) : pastMiss J u k = k-(J u).card := by
    simp [pastMiss,Finset.filter_true_of_mem (fun (j : Fin k) _ => j.isLt),Finset.card_sdiff_of_subset]
  have hr := Nat.mul_le_mul_right (2^k) (iter k le_rfl)
  rw [show (16:Nat)=8*2 by decide,mul_pow]
  simpa [mass,fin,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hr
end PEqualNP.Outside.L_lib_2957

namespace PEqualNP.Outside.L_lib_2957.Square

theorem increment (a n : ℕ) : a^(n+1)+(n+1)*a^n ≤ (a+1)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.mul_le_mul_right (a+1) ih
    simp only [pow_succ] at h ⊢
    nlinarith only [h,Nat.zero_le ((n+1)*a^n)]

theorem half (b : ℕ) (pos : 0<b) : 2*(b-1)^b≤b^b := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  simp only [Nat.succ_sub_one]
  apply le_trans _ (increment a a)
  rw [pow_succ];nlinarith [Nat.zero_le (a^a)]

theorem miss (b : ℕ) (pos : 0<b) (mass : ℕ→ℕ)
    (step : ∀ i,i<4*b → b*mass (i+1)≤(b-1)*mass i) : 16*mass (4*b)≤mass 0 := by
  have iter (i : ℕ) (hi : i≤4*b) : b^i*mass i≤(b-1)^i*mass 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have prev := ih (by omega)
      calc
        _ = b^i*(b*mass (i+1)) := by rw [pow_succ];ring
        _ ≤ b^i*((b-1)*mass i) := Nat.mul_le_mul_left _ (step i (by omega))
        _ = (b-1)*(b^i*mass i) := by ring
        _ ≤ (b-1)*((b-1)^i*mass 0) := Nat.mul_le_mul_left _ prev
        _ = _ := by rw [pow_succ];ring
  have base := Nat.pow_le_pow_left (half b pos) 4
  have ratio : 16*(b-1)^(4*b)≤b^(4*b) := by
    rw [Nat.mul_comm 4 b,pow_mul,pow_mul]
    simpa only [mul_pow,show (2:ℕ)^4=16 by decide] using base
  have all := iter (4*b) (by rfl)
  apply Nat.le_of_mul_le_mul_left (show b^(4*b)*(16*mass (4*b))≤b^(4*b)*mass 0 from ?_) (pow_pos pos _)
  calc
    _ = 16*(b^(4*b)*mass (4*b)) := by ring
    _ ≤ 16*((b-1)^(4*b)*mass 0) := Nat.mul_le_mul_left _ all
    _ = (16*(b-1)^(4*b))*mass 0 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ ratio

end PEqualNP.Outside.L_lib_2957.Square

namespace PEqualNP.Outside.L_lib_2957
open Finset
section
variable {Ω : Type} [Fintype Ω] {k b : Nat}

noncomputable def useful (hit : Ω → Fin k → Fin 6 → Fin (4*b) → Prop) (p : Ω) : Finset (Fin k) := by
  classical
  exact univ.filter (fun i => ∀ h, ∃ j, hit p i h j)

theorem bankMoment (bpos : 0 < b) (hit : Ω → Fin k → Fin 6 → Fin (4*b) → Prop)
    (step : ∀ (i : Fin k) (h : Fin 6) (j : Fin (4*b)) (S : Finset Ω)
      [DecidablePred (fun p => hit p i h j)],
      (∀ p q, (∀ l h' j', l < i ∨ (l=i ∧ h'=h ∧ j'<j) → (hit p l h' j' ↔ hit q l h' j')) →
        (p∈S ↔ q∈S)) → S.card ≤ b*(S.filter (fun p => hit p i h j)).card) :
    16^k*(∑ p : Ω, 2^(k-(useful hit p).card)) ≤ 11^k*(Fintype.card Ω)*2^k := by
  classical
  apply finiteMoment
  intro i a B
  let fail (h : Fin 6) := B.filter (fun p => ∀ j, ¬ hit p i h j)
  have bank (h : Fin 6) : 16*(fail h).card ≤ B.card := by
    let S (v : Nat) := B.filter (fun p => ∀ j : Fin (4*b), j.val<v → ¬ hit p i h j)
    have initial : S 0=B := by ext; simp [S]
    have final : S (4*b)=fail h := by ext; simp [S,fail]
    have shrink (v : Nat) (vlt : v<4*b) : b*(S (v+1)).card ≤ (b-1)*(S v).card := by
      let j : Fin (4*b) := ⟨v,vlt⟩
      have bound := step i h j (S v) (by
        intro p q agr
        have prev (l : Fin k) (hl : l < i) : l∈useful hit p ↔ l∈useful hit q := by
          simp only [useful,mem_filter,mem_univ,true_and]
          exact forall_congr' (fun h' => exists_congr (fun j' => agr _ _ _ (Or.inl hl)))
        have past : pastMiss (useful hit) p i.val = pastMiss (useful hit) q i.val := by
          unfold pastMiss
          congr 1
          ext l
          simp only [mem_filter,mem_sdiff,mem_univ,true_and]
          by_cases hl : l.val < i.val <;> simp [hl,prev,show (l < i) ↔ l.val < i.val from Iff.rfl]
        have bo : p∈B ↔ q∈B := by simp only [B,mem_filter,mem_univ,true_and,past]
        simp only [S,mem_filter,bo]
        apply and_congr_right
        intro _
        apply forall_congr'
        intro j'
        apply forall_congr'
        intro hj
        exact (agr i h j' (.inr ⟨rfl,rfl,hj⟩)).not)
      have split : S (v+1)=(S v).filter (fun p => ¬hit p i h j) := by
        ext p
        simp only [S,mem_filter]
        constructor
        · rintro ⟨inB,none⟩
          exact ⟨⟨inB,fun l hl => none l (by omega)⟩,none j (by dsimp [j]; omega)⟩
        · rintro ⟨⟨inB,none⟩,extra⟩
          refine ⟨inB,?_⟩
          intro l hl
          by_cases he : l.val=v
          · exact (show l=j from Fin.ext he) ▸ extra
          · exact none l (by omega)
      have sum := (S v).card_filter_add_card_filter_not (fun p => hit p i h j)
      rw [split]
      obtain ⟨z,hz⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt bpos)
      have hsub : b-1+1=b := by omega
      nlinarith only [bound,congrArg (fun t : Nat => (b-1)*t) sum,congrArg (fun t : Nat => b*t) sum,congrArg (fun t : Nat => t*(S v).card) hsub]
    simpa only [initial,final] using Square.miss b bpos (fun v => (S v).card) shrink
  have uni : B.filter (fun p => i∉useful hit p) = univ.biUnion fail := by
    ext p
    simp [fail,useful,Finset.mem_biUnion,not_forall,and_comm,and_left_comm]
  have ub := Finset.card_biUnion_le (s:=univ) (t:=fail)
  have total := Finset.sum_le_sum (s:=univ) (fun h _ => bank h)
  rw [←Finset.mul_sum] at total
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at total
  rw [uni]
  omega

end
end PEqualNP.Outside.L_lib_2957
namespace PEqualNP.Outside.L_lib_2957
open Finset Square Exposure
abbrev TryIndex (k b : Nat) := Fin k × Fin 6 × Fin (4*b)
private def earlier {k b : Nat} (i : Fin k) (h : Fin 6) (j : Fin (4*b)) (u : TryIndex k b) :=
  u.1 < i ∨ (u.1=i ∧ u.2.1=h ∧ u.2.2<j)

def squareAt {n k b : Nat} (X Y : TryIndex k b × Fin 2 → Fin n) (u : TryIndex k b) :
    Square.Tuple (Fin n) (Fin n) := ((X (u,0),X (u,1)),(Y (u,0),Y (u,1)))

theorem exposureMoment {n d k : Nat} (dp : 2≤d) (kp : 0<k) (room : 16384*d^5*k≤n)
    (A : Fin 6 → Square.Bank n) (dense : ∀ h, n*n ≤ d*(A h).card)
    (X Y : TryIndex k (32*d^4) × Fin 2 → Fin n)
    (xi : Function.Injective X) (yi : Function.Injective Y)
    (SL TR : Finset (Fin n)) (roots : SL.card+TR.card ≤ 4)
    (xf : ∀ a, X a ∉ SL) (yf : ∀ a, Y a ∉ TR) (Ω : Finset (Exposure.Relab n))
    (rootObs : ∀ p q : Exposure.Relab n, (∀ u∈SL,p.1 u=q.1 u) → (∀ u∈TR,p.2 u=q.2 u) → (p∈Ω ↔ q∈Ω)) :
    let hit := fun (p : ↥Ω) i h j => Square.complete (A h) (selection (squareAt X Y (i,h,j)) p.val)
    16^k*(∑ p : ↥Ω,2^(k-(useful hit p).card)) ≤ 11^k*Ω.card*2^k := by
  classical
  intro hit
  rw [←Fintype.card_coe]
  have d4 : 1≤d^4 := Nat.one_le_pow _ _ (by omega)
  have d5 : d≤d^5 := by nlinarith only [Nat.mul_le_mul_right d d4,pow_succ d 4]
  have powk := Nat.le_mul_of_pos_right (d^5) kp
  apply bankMoment (by positivity : 0<32*d^4) hit
  intro i h j S dec obs
  let b := 32*d^4
  let I := TryIndex k b
  let prev := (univ : Finset (I × Fin 2)).filter (fun z => earlier i h j z.1)
  let keep (base : Finset (Fin n)) (z : I × Fin 2 → Fin n) := base ∪ prev.image z
  let cur : I := (i,h,j)
  have before (u : I) (hu : earlier i h j u) (e : Fin 2) : (u,e)∈prev := mem_filter.mpr ⟨mem_univ _,hu⟩
  have was (base : Finset (Fin n)) (z : I × Fin 2 → Fin n) (u : I) (hu : earlier i h j u) (e : Fin 2) :
      z (u,e) ∈ keep base z := mem_union_right _ (mem_image_of_mem _ (before _ hu _))
  have fresh (base : Finset (Fin n)) (z : I × Fin 2 → Fin n) (inj : Function.Injective z)
      (fr : ∀ a,z a ∉ base) (e : Fin 2) : z (cur,e) ∉ keep base z := by
    intro hz
    rcases mem_union.mp hz with m|m
    · exact fr _ m
    obtain ⟨a,ha,eq⟩ := mem_image.mp m
    have eq' := inj eq
    subst a
    simpa [cur,earlier] using (mem_filter.mp ha).2
  have distinctSite (z : I × Fin 2 → Fin n) (inj : Function.Injective z) : z (cur,0) ≠ z (cur,1) := by
    intro he
    exact (by decide : (0:Fin 2)≠1) (congrArg Prod.snd (inj he))
  have availableNow : available (keep SL X) (keep TR Y) (squareAt X Y cur) :=
    ⟨⟨distinctSite X xi,distinctSite Y yi⟩,fresh _ _ xi xf _,fresh _ _ xi xf _,fresh _ _ yi yf _,fresh _ _ yi yf _⟩
  have bound (base : Finset (Fin n)) (z : I × Fin 2 → Fin n) :
      (keep base z).card ≤ base.card+k*6*(4*b)*2 := by
    have im := Finset.card_image_le (s:=prev) (f:=z)
    have hp := Finset.card_le_univ prev
    simp only [I,TryIndex,Fintype.card_prod,Fintype.card_fin] at hp
    have bu := Finset.card_union_le base (prev.image z)
    dsimp only [keep]
    rw [Nat.mul_assoc k 6 (4*b)]
    omega
  have few : 2*d*((keep SL X).card+(keep TR Y).card)≤n := by
    have add := Nat.add_le_add (bound SL X) (bound TR Y)
    have ar : (keep SL X).card+(keep TR Y).card ≤ 4+2*(k*6*(4*b)*2) := by omega
    have m := Nat.mul_le_mul_left (2*d) ar
    dsimp [b] at m
    nlinarith only [m,room,d5,powk]
  let e : ↥Ω ↪ Relab n := ⟨Subtype.val,Subtype.val_injective⟩
  let all := S.map e
  have pull (p : ↥Ω) : p.val ∈ all ↔ p∈S := Finset.mem_map' (f:=e)
  have raw := prefixBound (A h) (keep SL X) (keep TR Y) (squareAt X Y cur)
    (by nlinarith only [room,d5,powk,dp]) (dense h) few
    (by nlinarith only [room,powk,pow_succ d 4,Nat.mul_le_mul_left (d^4) dp,d4]) availableNow all (by
      intro p q heq
      have eqL (v : Fin n) (hv : v∈keep SL X) : p.1 v=q.1 v :=
        congrFun (congrArg Prod.fst heq) ⟨v,hv⟩
      have eqR (v : Fin n) (hv : v∈keep TR Y) : p.2 v=q.2 v :=
        congrFun (congrArg Prod.snd heq) ⟨v,hv⟩
      have ro := rootObs p q (fun u hu => eqL u (mem_union_left _ hu)) (fun u hu => eqR u (mem_union_left _ hu))
      by_cases pin : p ∈ Ω
      · let pp : ↥Ω := ⟨p,pin⟩
        let qq : ↥Ω := ⟨q,ro.mp pin⟩
        apply (pull pp).trans
        apply Iff.trans _ (pull qq).symm
        apply obs
        intro l h' j' prevH
        change complete (A h') (selection (squareAt X Y (l,h',j')) p) ↔ complete (A h') (selection (squareAt X Y (l,h',j')) q)
        have eh : earlier i h j (l,h',j') := prevH
        have el (a : Fin 2) := eqL _ (was SL X _ eh a)
        have er (a : Fin 2) := eqR _ (was TR Y _ eh a)
        simp only [selection,squareAt,el,er]
      · have nope (p : Relab n) (h : p∉Ω) : p∉all := by
          rintro v
          obtain ⟨a,_,he⟩ := mem_map.mp v
          exact h (he ▸ a.property)
        simp [nope p pin,nope q (fun h => pin (ro.mpr h))])
  dsimp only [all] at raw
  rw [Finset.card_map,Finset.filter_map,Finset.card_map] at raw
  convert raw using 1 <;> congr!

end PEqualNP.Outside.L_lib_2957
namespace PEqualNP.Outside.L_lib_2957.Layout
open Finset Orbit Square Exposure
open scoped Classical
variable {n k d pad : ℕ}
abbrev bankWidth (d : ℕ) := 4*(32*d^4)
abbrev Stages (k d : ℕ) := stages k (bankWidth d)

noncomputable instance labelFintype (s l t r : Fin n) : Fintype (labels s l t r) := Fintype.ofFinite _

def owner (A B : Square.Bank n) (h : Fin 6) := if h.val % 3=0 then A else B
def hitAt (α β : FullPort (Stages k d) pad≃Fin n) (A B : Square.Bank n)
    (p : PairPerm (Fin n)) (i : Fin k) (h : Fin 6) (j : Fin (bankWidth d)) :=
  Square.complete (owner A B h) (selection (squareAt (fun z => α (addr z)) (fun z => β (addr z)) (i,h,j)) p)

noncomputable def menu (α β : FullPort (Stages k d) pad≃Fin n) (A B : Square.Bank n) (p : PairPerm (Fin n)) :
    Finset (Fin k) := useful (fun q => hitAt α β A B q) p
noncomputable def pivot {k d pad : ℕ} (nz : 0<bankWidth d) (α β : FullPort (Stages k d) pad≃Fin n)
    (A B : Square.Bank n) (p : PairPerm (Fin n)) (z : Idx k) : Fin (bankWidth d) := by
  classical
  exact if ex : ∃ j,hitAt α β A B p z.1 z.2 j then ex.choose else ⟨0,nz⟩

theorem pivot_hit (nz : 0<bankWidth d) (α β : FullPort (Stages k d) pad≃Fin n)
    (A B : Square.Bank n) (p : PairPerm (Fin n)) (i : Fin k) (h : Fin 6) (live : i∈menu α β A B p) :
    hitAt α β A B p i h (pivot nz α β A B p (i,h)) := by
  classical
  have ex := (mem_filter.mp live).2 h
  simpa only [pivot,dif_pos ex] using ex.choose_spec

theorem labelMoment (hk : 0<k) (hd : 2≤d) (enough : 16384*d^5*k≤n)
    (α β : FullPort (Stages k d) pad≃Fin n) (s l t r : Fin n)
    (hs : α (firstL _ _)=s) (hl : α (secondL _ _)=l) (ht : β (firstR _ _)=t) (hr : β (secondR _ _)=r)
    (A B : Square.Bank n) (da : n*n≤d*A.card) (db : n*n≤d*B.card) :
    16^k*(∑ p : labels s l t r,2^(k-(menu α β A B p.val).card)) ≤ 11^k*Fintype.card (labels s l t r)*2^k := by
  classical
  let G := labels s l t r
  let Ω := univ.filter (fun p : PairPerm (Fin n) => p∈G)
  let e : G≃↥Ω :=
    { toFun := fun p => ⟨p.val,mem_filter.mpr ⟨mem_univ _,p.property⟩⟩
      invFun := fun p => ⟨p.val,(mem_filter.mp p.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have nz : 0<bankWidth d := by unfold bankWidth;positivity
  let X := fun z : Attempt k (bankWidth d)×Fin 2 => α (addr z)
  let Y := fun z : Attempt k (bankWidth d)×Fin 2 => β (addr z)
  have den (h : Fin 6) : n*n≤d*(owner A B h).card := by unfold owner;split <;> assumption
  have bound := exposureMoment hd hk enough (owner A B) den X Y
    (α.injective.comp (addr_inj nz)) (β.injective.comp (addr_inj nz)) {s,l} {t,r}
    (by have a := Finset.card_insert_le s ({l} : Finset (Fin n));have b := Finset.card_insert_le t ({r} : Finset (Fin n));simp at a b;omega)
    (fun z => by simp [X,←hs,←hl,addr_root] )
    (fun z => by simp [Y,←ht,←hr,addr_root] ) Ω (by
      intro p q a b
      have as := a s (by simp)
      have al := a l (by simp)
      have bt := b t (by simp)
      have br := b r (by simp)
      simp only [Ω,mem_filter,mem_univ,true_and]
      change (p.1 s=s ∧ p.1 l=l ∧ Ports p.2 t r) ↔ (q.1 s=s ∧ q.1 l=l ∧ Ports q.2 t r)
      simp only [Ports,as,al,bt,br])
  have eq : (∑ p : G,2^(k-(menu α β A B p.val).card)) =
      ∑ p : ↥Ω,2^(k-(menu α β A B p.val).card) := by
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  have card : Fintype.card G=Ω.card := (Fintype.card_congr e).trans (Fintype.card_coe Ω)
  rw [show Fintype.card (labels s l t r)=Ω.card from card,eq]
  exact bound

end PEqualNP.Outside.L_lib_2957.Layout
namespace PEqualNP.Outside.L_lib_2957.Layout
open Finset Orbit Shares Square
variable {n k d pad : ℕ}
def ground (α β : FullPort (Stages k d) pad≃Fin n) (p : PairPerm (Fin n)) :
    Finset (Fin n×Fin n) := rename p (mapEdges α β (padGraph pad (baseTarget _) (fixed _)))
def endpoint (α : FullPort (Stages k d) pad≃Fin n) (perm : Equiv.Perm (Fin n))
    (t : Fin (levels (Stages k d))) (q : Lane) := perm (α (Sum.inl (Port.wire t q)))

theorem graph_layers (α β : FullPort (Stages k d) pad≃Fin n) (p : PairPerm (Fin n)) (f : Input (Stages k d)) :
    graphName α β p f=ground α β p ∪ univ.image (fun z : Fin (levels (Stages k d))×Lane =>
      (endpoint α p.1 z.1 (f.perm z.1 z.2),endpoint β p.2 z.1 z.2)) := by
  have frame : padGraph pad (baseTarget _) (raw f f) =
      padGraph pad (baseTarget _) (fixed _) ∪ univ.image (fun z => baseEdge pad (dynamic f f z)) := by
    simp only [padGraph,raw_eq,Finset.map_union,Finset.map_eq_image,Finset.image_union,Finset.image_image]
    ac_rfl
  rw [graphName,frame,map_sensor]
  rfl

theorem hit_square (α β : FullPort (Stages k d) pad≃Fin n) (p : PairPerm (Fin n))
    (A B : Square.Bank n) (u : Attempt k (bankWidth d)) (hit : hitAt α β A B p u.1 u.2.1 u.2.2) :
    SquareAt u.2.1 (endpoint α p.1 (station u)) (endpoint β p.2 (station u)) (owner A B u.2.1) := by
  intro a ha b hb
  change (_ ∈ _) ∧ (_ ∈ _) ∧ (_ ∈ _) ∧ (_ ∈ _) at hit
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact hit.1
  · exact hit.2.1
  · exact hit.2.2.1
  · exact hit.2.2.2

theorem station_cases {k b : ℕ} (nz : 0<b) (t : Fin (levels (stages k b))) :
    (∃ u : Attempt k b,station u=t) ∨ t.val=stages k b := by
  by_cases hi : t.val<stages k b
  · left
    let exactStage (z : Attempt k b) : Fin (stages k b) := ⟨(station z).val,below z⟩
    have inj : Function.Injective exactStage := fun _ _ eq => station_inj nz (Fin.ext (congrArg (fun w : Fin (stages k b) => w.val) eq))
    have sz : Fintype.card (Attempt k b)=Fintype.card (Fin (stages k b)) := by
      simp [Attempt,stages,Fintype.card_prod];ring
    obtain ⟨u,hu⟩ := ((Fintype.bijective_iff_injective_and_card exactStage).mpr ⟨inj,sz⟩).2 ⟨t.val,hi⟩
    exact ⟨u,Fin.ext (congrArg (fun w : Fin (stages k b) => w.val) hu)⟩
  · right;have := t.isLt;unfold levels at this;omega

noncomputable def evaluated (nz : 0<bankWidth d) (α β : FullPort (Stages k d) pad≃Fin n)
    (A B : Square.Bank n) (p : PairPerm (Fin n)) (M : Masks k (bankWidth d)) (fx fy x y : Finset (Fin k)) :=
  let J := menu α β A B p
  actual nz (pivot nz α β A B p) M (overlay J x fx) (overlay J y fy)

theorem ownership (nz : 0<bankWidth d) (α β : FullPort (Stages k d) pad≃Fin n)
    (A B : Square.Bank n) (p : PairPerm (Fin n)) (M : Masks k (bankWidth d)) (fx fy : Finset (Fin k)) :
    ∃ (H : Square.Bank n) (P Q : Finset (Fin k)→Square.Bank n),
      (∀ x,P x⊆A) ∧ (∀ y,Q y⊆B) ∧ (∀ x y,Disjoint H (P x∪Q y)) ∧
      ∀ x y,H∪P x∪Q y=graphName α β p (evaluated nz α β A B p M fx fy x y) := by
  classical
  let J := menu α β A B p
  let pv := pivot nz α β A B p
  let f := evaluated nz α β A B p M fx fy
  let edge (z : Fin (levels (Stages k d))×Lane) (x y : Finset (Fin k)) :=
    (endpoint α p.1 z.1 ((f x y).perm z.1 z.2),endpoint β p.2 z.1 z.2)
  have roles (z : Fin (levels (Stages k d))×Lane) : ∃ role : Fin 3,
      (role=0 → ∀ x y,edge z x y=edge z ∅ ∅) ∧
      (role=1 → ∀ x y,edge z x y=edge z x ∅ ∧ edge z x y∈A) ∧
      (role=2 → ∀ x y,edge z x y=edge z ∅ y ∧ edge z x y∈B) := by
    rcases z with ⟨t,q⟩
    rcases station_cases nz t with ⟨⟨i,h,j⟩,rfl⟩|last
    · have eligible (live : i∈J) (selected : j=pv (i,h)) :
          SquareAt h (endpoint α p.1 (station (i,h,j))) (endpoint β p.2 (station (i,h,j))) (owner A B h) := by
        subst j;exact hit_square α β p A B (i,h,_) (pivot_hit nz α β A B p i h live)
      have localEq (x y : Finset (Fin k)) : edge (station (i,h,j),q) x y=
          (endpoint α p.1 (station (i,h,j)) (single (stageSwap h)
            (decide (j∈pattern pv M (overlay J x fx) (overlay J y fy) i h)) q),
            endpoint β p.2 (station (i,h,j)) q) := by
        exact congrArg (fun perm : Equiv.Perm Lane => (endpoint α p.1 (station (i,h,j)) (perm q),endpoint β p.2 (station (i,h,j)) q))
          (word_at nz (pattern pv M (overlay J x fx) (overlay J y fy)) i h j)
      simp_rw [localEq]
      exact local_stage A B _ _ i h j q J fx fy pv M eligible
    · have no : ∀ x y,edge (t,q) x y=edge (t,q) ∅ ∅ := by
        intro x y
        have div : t.val/bankWidth d/6=k := by
          rw [last];simp [Stages,stages,Nat.mul_div_cancel _ nz,Nat.mul_comm 6 k]
        simp [edge,f,evaluated,actual,program,word,div]
      exact ⟨0,fun _ => no,by intro h;omega,by intro h;omega⟩
  choose r role using roles
  obtain ⟨H,P,Q,pa,qb,apart,data⟩ := Ownership.decompose ∅ ∅ (ground α β p) A B r edge
    (fun i => (role i).1) (fun i => (role i).2.1) (fun i => (role i).2.2)
  exact ⟨H,P,Q,pa,qb,apart,fun x y => (data x y).trans (graph_layers α β p (f x y)).symm⟩

end PEqualNP.Outside.L_lib_2957.Layout
namespace PEqualNP.Outside.L_lib_2957.Layout
open Finset Orbit Shares Square
open scoped Classical
variable {n k d pad : ℕ}

abbrev Seed (n k d : ℕ) (s l t r : Fin n) := labels s l t r × (PairBits k × Masks k (bankWidth d))
def reshape (s l t r : Fin n) : (Seed n k d s l t r×PairBits k) ≃
    (labels s l t r×Shares.Data k (Idx k) (Fin (bankWidth d))) where
  toFun z := (z.1.1,((z.2,z.1.2.1),z.1.2.2))
  invFun z := ((z.1,(z.2.1.2,z.2.2)),z.2.1.1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem reindexFilter {A B : Type} [Fintype A] [Fintype B] (e : A≃B) (p : A→Prop) (q : B→Prop)
    [DecidablePred p] [DecidablePred q] (same : ∀ a,p a ↔ q (e a)) :
    (univ.filter p).card=(univ.filter q).card := by
  classical
  have eq : (univ.filter p).map e.toEmbedding=univ.filter q := by
    ext b
    obtain ⟨a,rfl⟩ := e.surjective b
    rw [Finset.mem_map_equiv,e.symm_apply_apply]
    simp only [mem_filter,mem_univ,true_and,same]
  rw [←eq,Finset.card_map]

noncomputable instance bankFintype (b : ℕ) (bit : Bool) : Fintype (Shares.Bank (Fin b) bit) := by
  classical
  unfold Shares.Bank
  infer_instance
noncomputable instance masksFintype (k b : ℕ) : Fintype (Masks k b) := by
  classical
  unfold Masks
  infer_instance
noncomputable abbrev seedCount (k d : ℕ) := masksFintype k (bankWidth d)

theorem overlayCard (J x y fx fy : Finset (Fin k)) :
    ((overlay J x fx)∩(overlay J y fy)).card=(x∩y∩J).card+((fx∩fy)\J).card := by
  have eq : (overlay J x fx)∩(overlay J y fy)=(x∩y∩J)∪((fx∩fy)\J) := by
    ext i
    by_cases h : i∈J <;> simp [overlay_mem,h]
  rw [eq,Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr (fun i h t => (mem_sdiff.mp t).2 (mem_inter.mp h).2)

noncomputable def rawSample (nz : 0<bankWidth d) (α β : FullPort (Stages k d) pad≃Fin n)
    (A B : Square.Bank n) {s l t r : Fin n} (u : Seed n k d s l t r) (x y : Finset (Fin k)) :=
  graphName α β u.1.val (evaluated nz α β A B u.1.val u.2.2 u.2.1.1 u.2.1.2 x y)

noncomputable def signFlip (α β : FullPort (Stages k d) pad≃Fin n)
    (A B : Square.Bank n) {s l t r : Fin n} (u : Seed n k d s l t r) :=
  decide ((((u.2.1.1∩u.2.1.2)\menu α β A B u.1.val).card + (if u.1.val.2 t=t then 0 else 1)) % 2=1)

theorem sample_good (nz : 0<bankWidth d) (α β : FullPort (Stages k d) pad≃Fin n)
    (s l t r : Fin n) (hs : α (firstL _ _)=s) (hl : α (secondL _ _)=l) (ht : β (firstR _ _)=t) (hr : β (secondR _ _)=r)
    (tr : t≠r) (A B : Square.Bank n) (u : Seed n k d s l t r) (x y : Finset (Fin k)) :
    Good (rawSample nz α β A B u x y) s t ↔
      ((x∩y∩menu α β A B u.1.val).card+(signFlip α β A B u).toNat) % 2=0 := by
  rw [rawSample,correctName α β s l t r hs hl ht hr u.1 tr]
  let J := menu α β A B u.1.val
  let fixed := ((u.2.1.1∩u.2.1.2)\J).card+(if u.1.val.2 t=t then 0 else 1)
  change (((overlay J x u.2.1.1)∩(overlay J y u.2.1.2)).card+_) % 2=0 ↔
    ((x∩y∩J).card+(decide (fixed % 2=1)).toNat) % 2=0
  rw [overlayCard,Nat.add_assoc]
  change ((x∩y∩J).card+fixed) % 2=0 ↔ _
  by_cases even : fixed % 2=1 <;> simp only [even,decide_true,decide_false,Bool.toNat_true,Bool.toNat_false] <;> omega

theorem program_ext {a : ℕ} {x y : Input a} (steps : x.perm=y.perm) (c : x.count=y.count) : x=y := by
  cases x;cases y;congr

theorem sample_uniform (nz : 0<bankWidth d) (α β : FullPort (Stages k d) pad≃Fin n)
    (s l t r : Fin n) (hs : α (firstL _ _)=s) (hl : α (secondL _ _)=l) (ht : β (firstR _ _)=t) (hr : β (secondR _ _)=r)
    (A B : Square.Bank n)
    (D : Square.Bank n) (target : Chart (Fin n) ((3*dist (Stages k d)+4)+2*pad) s l t r D) :
    let F := chartFamily ((3*dist (Stages k d)+4)+2*pad) s l t r
    F.card*(univ.filter (fun z : Seed n k d s l t r×PairBits k => rawSample nz α β A B z.1 z.2.1 z.2.2=D)).card =
      Fintype.card (Seed n k d s l t r)*(2^k)^2 := by
  classical
  intro F
  let G := labels s l t r
  let K := Shares.Data k (Idx k) (Fin (bankWidth d))
  let bit := fun (v : PairBits k) (i : Idx k) => levelBit v.1 v.2 i
  let p₀ := fun (_ : Idx k) => (⟨0,nz⟩ : Fin (bankWidth d))
  let pv (p : G) := pivot nz α β A B p.val
  let twist (p : G) := scramble (menu α β A B p.val) (pv p) p₀ bit
  let rd (p : G) (z : K) := graphName α β p.val (actual nz p₀ z.2 z.1.1.1 z.1.1.2)
  have mass (z : K) : F.card*(univ.filter fun p : G => rd p z=D).card=Fintype.card G := by
    let v := actual nz p₀ z.2 z.1.1.1 z.1.1.2
    let source := mapEdges α β (padGraph pad (baseTarget _) (raw v v))
    exact family_uniform source D (namedChart α β s l t r hs hl ht hr v) target
  have cal := uniform_scramble F rd twist D mass
  have compute (u : Seed n k d s l t r×PairBits k) :
      rawSample nz α β A B u.1 u.2.1 u.2.2 = rd ((reshape s l t r u).1) (twist (reshape s l t r u).1 (reshape s l t r u).2) := by
    let p := u.1.1
    let J := menu α β A B p.val
    let z : K := (reshape s l t r u).2
    have same := (scramble_spec J (pv p) p₀ bit z).2
    let w := (exchange J z.1).1
    have masks : pattern (pv p) z.2 w.1 w.2=pattern p₀ (twist p z).2 w.1 w.2 := by
      funext i h
      exact (congrArg (fun f => (f (i,h)).val) same).symm
    have alg : actual nz (pv p) z.2 w.1 w.2=actual nz p₀ (twist p z).2 w.1 w.2 := by
      apply program_ext
      · exact congrArg (word nz) masks
      · rfl
    exact congrArg (graphName α β p.val) alg
  have freq := reindexFilter (reshape s l t r) (fun u => rawSample nz α β A B u.1 u.2.1 u.2.2=D)
    (fun z => rd z.1 (twist z.1 z.2)=D) (fun u => by rw [compute])
  rw [freq,cal]
  simp [K,Data,PairBits,Seed,Fintype.card_prod,Fintype.card_finset,pow_two];ring

end PEqualNP.Outside.L_lib_2957.Layout
namespace PEqualNP.Outside.L_lib_2957
open Finset Layout Orbit Shares
open scoped Classical

theorem samplePaths (m : ℕ) (s l t r : Fin (2*m+2)) (sl : s≠l) (tr : t≠r)
    (k d : ℕ) (hk : 0<k) (hd : 2≤d) (enough : 16384*d^5*k≤2*m+2)
    (A B : Square.Bank (2*m+2)) (_dis : Disjoint A B)
    (da : (2*m+2)*(2*m+2)≤d*A.card) (db : (2*m+2)*(2*m+2)≤d*B.card) :
    let F:=chartFamily (2*m+1) s l t r
    ∃ (U : Type) (inst : Fintype U),letI := inst
      0<Fintype.card U ∧ ∃ (J : U→Finset (Fin k)) (flip : U→Bool) (H : U→Square.Bank (2*m+2))
        (P Q : U→Finset (Fin k)→Square.Bank (2*m+2)),
        let graph := fun u x y => H u∪P u x∪Q u y
        (∀ u x,P u x⊆A ∧ Q u x⊆B ∧ Disjoint (H u) (P u x∪Q u x)) ∧
        (∀ u x y,graph u x y∈F ∧ (Layout.Good (graph u x y) s t ↔ ((x∩y∩J u).card+(flip u).toNat) % 2=0)) ∧
        (∀ D∈F,F.card*(univ.filter (fun z : U×(Finset (Fin k)×Finset (Fin k)) => graph z.1 z.2.1 z.2.2=D)).card
          =Fintype.card U*(2^k)^2) ∧
        16^k*(∑ u : U,2^(k-(J u).card))≤11^k*Fintype.card U*2^k := by
  classical
  intro F
  let n:=2*m+2
  let b:=bankWidth d
  let a:=Stages k d
  let pad:=copies m k d
  let G:=labels s l t r
  let U:=Seed n k d s l t r
  letI : Fintype (Masks k b) := seedCount k d
  letI : Fintype U := inferInstanceAs (Fintype (G×(PairBits k×Masks k b)))
  have small : bankWidth d=128*d^4 := by unfold bankWidth;ring
  have nz : 0<bankWidth d := by unfold bankWidth;positivity
  have lens : (3*dist a+4)+2*pad=2*m+1 := by
    have h := fits m k d hk hd enough
    change 3*dist (stages k (bankWidth d))+4+2*copies m k d=2*m+1
    rw [small];omega
  obtain ⟨α,β,hs,hl,ht,hr⟩ :
      ∃ α β : FullPort a pad≃Fin n,α (firstL a pad)=s ∧ α (secondL a pad)=l ∧
        β (firstR a pad)=t ∧ β (secondR a pad)=r := by
    have found := nominalLabels m k d hk hd enough s l t r sl tr
    dsimp only at found
    rw [←small] at found
    exact found
  let F₀ := chartFamily ((3*dist a+4)+2*pad) s l t r
  have feq : F=F₀ := by dsimp only [F,F₀];rw [lens]
  let J (u : U) := menu α β A B u.1.val
  let flip (u : U) := signFlip α β A B u
  choose H P Q pa qb apart sets using (fun u : U => ownership nz α β A B u.1.val u.2.2 u.2.1.1 u.2.1.2)
  have inside (u : U) (x y : Finset (Fin k)) : rawSample nz α β A B u x y∈F₀ := by
    let v := evaluated nz α β A B u.1.val u.2.2 u.2.1.1 u.2.1.2 x y
    have chart := transport (namedChart α β s l t r hs hl ht hr v) u.1
    exact Finset.mem_filter.mpr ⟨mem_univ _,decide_eq_true ⟨chart⟩⟩
  have node : Nonempty U := ⟨(1,((∅,∅),fun _ => ⟨∅,by simp⟩))⟩
  refine ⟨U,inferInstance,Fintype.card_pos_iff.mpr node,J,flip,H,P,Q,fun u x => ⟨pa u x,qb u x,apart u x x⟩,?_,?_,?_⟩
  · intro u x y
    dsimp only
    rw [sets u x y,feq]
    exact ⟨inside u x y,sample_good nz α β s l t r hs hl ht hr tr A B u x y⟩
  · intro D hd'
    rw [feq] at hd' ⊢
    have htgt : Nonempty (Chart (Fin n) ((3*dist a+4)+2*pad) s l t r D) := by simpa [F₀,chartFamily] using hd'
    have eq : (univ.filter (fun z : U×PairBits k => H z.1∪P z.1 z.2.1∪Q z.1 z.2.2=D)) =
        univ.filter (fun z : U×PairBits k => rawSample nz α β A B z.1 z.2.1 z.2.2=D) := by
      ext z;simp only [mem_filter,mem_univ,true_and,sets];rfl
    rw [eq];exact sample_uniform nz α β s l t r hs hl ht hr A B D htgt.some
  · have h := labelMoment hk hd enough α β s l t r hs hl ht hr A B da db
    let copies := Fintype.card (PairBits k×Masks k b)
    have lifted := Nat.mul_le_mul_right copies h
    have sum : (∑ u : U,2^(k-(J u).card))=(∑ p : G,2^(k-(menu α β A B p.val).card))*copies := by
      change (∑ u : G×(PairBits k×Masks k b),2^(k-(J u).card))=_
      simp only [Fintype.sum_prod_type,J,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun _ _ => Nat.mul_comm ..)
    rw [sum]
    change _ ≤ 11^k*Fintype.card (G×(PairBits k×Masks k b))*2^k
    rw [Fintype.card_prod]
    dsimp [copies] at lifted ⊢
    simpa only [Nat.mul_assoc,Nat.mul_comm (2^k : ℕ),Nat.mul_left_comm] using lifted

end PEqualNP.Outside.L_lib_2957

namespace PEqualNP.Outside.L_lib_2957.Orbit
open Finset
variable {V : Type} [DecidableEq V] {L : ℕ} {s l t r : V} {D D' : Finset (V×V)}
variable (f : Chart V L s l t r D) (g : Chart V L s l t r D')

theorem adjacentIndex (z z' : Slot L) (e : V×V) (he : e∈D)
    (along : Along (f.walk z) (f.walk z') e) :
    z.1=z'.1 ∧ (z.2.val+1=z'.2.val ∨ z'.2.val+1=z.2.val) := by
  rw [←all_chosen f] at he
  obtain ⟨⟨j,i⟩,_,rfl⟩ := mem_image.mp he
  rcases endpoints along (chosen_along f (j,i)) with ⟨a,b⟩|⟨a,b⟩
  · have eq := f.walk.injective a
    have eq' := f.walk.injective b
    subst z;subst z'
    exact ⟨rfl,.inl rfl⟩
  · have eq := f.walk.injective a
    have eq' := f.walk.injective b
    subst z;subst z'
    exact ⟨rfl,.inr rfl⟩

theorem chartUnique (same : D=D') : f.walk=g.walk := by
  subst D'
  let σ := g.walk.trans f.walk.symm
  have track (j : Fin 2) (i : Fin (L+1)) : (σ (j,i)).1=j ∧ (σ (j,i)).2.val ≤ i.val := by
    induction i using Fin.induction with
    | zero =>
      have start : g.walk (j,0)=f.walk (j,0) := by
        fin_cases j
        · exact g.first.1.trans f.first.1.symm
        · exact g.first.2.trans f.first.2.symm
      have atZero : σ (j,0)=(j,0) := by simp [σ,start]
      simp [atZero]
    | succ i ih =>
      obtain ⟨e,he,a⟩ := g.step j i
      have edge : Along (f.walk (σ (j,i.castSucc))) (f.walk (σ (j,i.succ))) e := by simpa [σ] using a
      obtain ⟨row,steps⟩ := adjacentIndex f _ _ e he edge
      exact ⟨row.symm.trans ih.1,by have h := ih.2;rcases steps with u|u <;> simp only [Fin.val_castSucc,Fin.val_succ] at * <;> omega⟩
  let rec fixed (j : Fin 2) (i : Fin (L+1)) : σ (j,i)=(j,i) := by
    have ht := track j i
    by_cases eq : (σ (j,i)).2=i
    · exact Prod.ext ht.1 eq
    · let q := (σ (j,i)).2
      have prev : q.val < i.val := lt_of_le_of_ne ht.2 (fun e => eq (Fin.ext e))
      have hq := fixed j q
      have ident : σ (j,q)=σ (j,i) := hq.trans (Prod.ext ht.1.symm rfl)
      exact False.elim (eq (congrArg Prod.snd (σ.injective ident)))
    termination_by i.val
  ext ⟨j,i⟩
  exact (f.walk.symm_apply_eq.mp (fixed j i)).symm

include f in
theorem stabilizer (p : labels s l t r) (fixed : rename p.val D=D) : p=1 := by
  have e := chartUnique (transport f p) f fixed
  have all (v : V⊕V) : (p.val.1.sumCongr p.val.2) v=v := by
    obtain ⟨z,rfl⟩ := f.walk.surjective v
    exact DFunLike.congr_fun e z
  apply Subtype.ext
  apply Prod.ext
  · apply Equiv.ext;intro x
    exact Sum.inl.inj (all (.inl x))
  · apply Equiv.ext;intro x
    exact Sum.inr.inj (all (.inr x))

end PEqualNP.Outside.L_lib_2957.Orbit

namespace PEqualNP.Outside.L_lib_2957.Orbit
open Finset
variable {V : Type} [DecidableEq V]

private abbrev Fixed (s l : V) := {p : Equiv.Perm V // p s=s ∧ p l=l}
private abbrev PortMaps (t r : V) := {p : Equiv.Perm V // Ports p t r}
private abbrev Rest (s l : V) := {v : V // v≠s ∧ v≠l}

private def fixEquiv (s l : V) : Fixed s l ≃ Equiv.Perm (Rest s l) where
  toFun p := p.val.subtypePerm (fun x => by
    change (p.val x≠s ∧ p.val x≠l) ↔ (x≠s ∧ x≠l)
    have hs : p.val x=s ↔ x=s := ⟨fun h => p.val.injective (h.trans p.property.1.symm),fun h => (congrArg p.val h).trans p.property.1⟩
    have hl : p.val x=l ↔ x=l := ⟨fun h => p.val.injective (h.trans p.property.2.symm),fun h => (congrArg p.val h).trans p.property.2⟩
    exact and_congr hs.not hl.not)
  invFun f := ⟨Equiv.Perm.ofSubtype f,by
    constructor <;> apply Equiv.Perm.ofSubtype_apply_of_not_mem <;> simp⟩
  left_inv p := by
    apply Subtype.ext
    ext x
    by_cases h : x≠s ∧ x≠l
    · rw [Equiv.Perm.ofSubtype_apply_of_mem (p := fun v => v≠s ∧ v≠l) _ h]; rfl
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem (p := fun v => v≠s ∧ v≠l) _ h]
      by_cases hs : x=s
      · subst x; exact p.property.1.symm
      · have hl : x=l := by by_contra hl; exact h ⟨hs,hl⟩
        subst x; exact p.property.2.symm
  right_inv f := by
    ext x
    exact Equiv.Perm.ofSubtype_apply_of_mem f x.property

private def flipEnds (t r : V) (p : Equiv.Perm V) := p.trans (Equiv.swap t r)
private lemma flipTwice (t r : V) (p : Equiv.Perm V) : flipEnds t r (flipEnds t r p)=p := by
  ext v; simp [flipEnds]

private noncomputable def portEquiv (t r : V) (ne : t≠r) : PortMaps t r ≃ (Bool × Fixed t r) := by
  classical
  let encode (z : Bool × Fixed t r) : PortMaps t r := by
    rcases z with ⟨b,p⟩
    cases b with
    | false => exact ⟨p.val,Or.inl p.property⟩
    | true => exact ⟨flipEnds t r p.val,Or.inr (by simp [flipEnds,p.property.1,p.property.2])⟩
  apply Equiv.symm (Equiv.ofBijective encode _)
  constructor
  · rintro ⟨b,p⟩ ⟨c,q⟩ eq
    have he := congrArg Subtype.val eq
    cases b <;> cases c
    · exact Prod.ext rfl (Subtype.ext he)
    · have bad := congrArg (fun f : Equiv.Perm V => f t) he
      simp [encode,flipEnds,p.property.1,q.property.1,ne] at bad
    · have bad := congrArg (fun f : Equiv.Perm V => f t) he
      simp [encode,flipEnds,p.property.1,q.property.1,Ne.symm ne] at bad
    · exact Prod.ext rfl (Subtype.ext (by simpa [encode,flipTwice] using congrArg (flipEnds t r) he))
  · intro p
    rcases p.property with fixed|swapped
    · exact ⟨(false,⟨p.val,fixed⟩),Subtype.ext rfl⟩
    · let q : Fixed t r := ⟨flipEnds t r p.val,by simp [flipEnds,swapped.1,swapped.2]⟩
      exact ⟨(true,q),Subtype.ext (flipTwice t r _)⟩

theorem label_card [Fintype V] (s l t r : V) (sl : s≠l) (tr : t≠r) :
    Nat.card (labels s l t r) = 2*((Fintype.card V-2).factorial)^2 := by
  classical
  let e : ↥(labels s l t r) ≃ Fixed s l × PortMaps t r :=
    { toFun := fun z => (⟨z.val.1,z.property.1,z.property.2.1⟩,⟨z.val.2,z.property.2.2⟩)
      invFun := fun z => ⟨(z.1.val,z.2.val),z.1.property.1,z.1.property.2,z.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have count (a b : V) (ab : a≠b) : Fintype.card (Rest a b) = Fintype.card V-2 := by
    rw [Fintype.card_subtype]
    have eq : univ.filter (fun x : V => x≠a ∧ x≠b) = ({a,b} : Finset V)ᶜ := by
      ext x; simp [not_or]
    rw [eq,Finset.card_compl]; simp [ab]
  have fixed (a b : V) (ab : a≠b) : Nat.card (Fixed a b)=(Fintype.card V-2).factorial := by
    rw [Nat.card_congr (fixEquiv a b),Nat.card_eq_fintype_card,Fintype.card_perm,count _ _ ab]
  rw [Nat.card_congr e,Nat.card_prod,Nat.card_congr (portEquiv t r tr),Nat.card_prod,fixed _ _ sl,fixed _ _ tr]
  simp [pow_two,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm]

end PEqualNP.Outside.L_lib_2957.Orbit

namespace PEqualNP.Outside.L_lib_2957.Orbit
open Finset
theorem chartFamily_card {V : Type} [DecidableEq V] [Fintype V] {L : Nat} {s l t r : V}
    (sl : s≠l) (tr : t≠r) {D : Finset (V×V)} (f : Chart V L s l t r D) :
    (chartFamily L s l t r).card = 2*((Fintype.card V-2).factorial)^2 := by
  classical
  letI := Fintype.ofFinite (labels s l t r)
  have fiber : (univ.filter (fun p : labels s l t r => rename p.val D=D)) = {1} := by
    ext p
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    constructor
    · exact stabilizer f p
    · rintro rfl; exact rename_one D
  have eq := family_uniform D D f f
  rw [fiber,Finset.card_singleton,mul_one] at eq
  exact eq.trans ((Nat.card_eq_fintype_card (α:=↥(labels s l t r))).symm.trans (label_card s l t r sl tr))
end PEqualNP.Outside.L_lib_2957.Orbit

namespace PEqualNP.Outside.L_lib_2957
open Finset
def SamplePaths : Prop := letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
∀ m : ℕ,
  let len := 2*m+1
  let n := len+1
  let V := Fin n
  let E := V × V
  ∀ s l t r : V, s ≠ l → t ≠ r →
  let F := Orbit.chartFamily len s l t r
  let good := fun D : Finset E => Layout.Good D s t
  ∀ k d : ℕ, 0 < k → 2 ≤ d → 16384*d^5*k ≤ n →
  ∀ A B : Finset E, Disjoint A B → n*n ≤ d*A.card → n*n ≤ d*B.card →
    let W := Finset (Fin k)
    ∃ (U : Type) (inst : Fintype U), letI := inst
    0 < Fintype.card U ∧ ∃ (J : U → W) (flip : U → Bool)
      (H : U → Finset E) (P Q : U → W → Finset E),
      let graph := fun u x y => H u ∪ P u x ∪ Q u y
      (∀ u x, P u x ⊆ A ∧ Q u x ⊆ B ∧ Disjoint (H u) (P u x ∪ Q u x)) ∧
      (∀ u x y, graph u x y ∈ F ∧
        (good (graph u x y) ↔ ((x ∩ y ∩ J u).card + (flip u).toNat) % 2 = 0)) ∧
      (∀ D ∈ F, F.card*(Finset.univ.filter (fun z : U × (W × W) =>
        graph z.1 z.2.1 z.2.2 = D)).card = Fintype.card U*(2^k)^2) ∧
      16^k*(∑ u : U, 2^(k-(J u).card)) ≤ 11^k*(Fintype.card U)*2^k

theorem finishSamplePaths (sample : SamplePaths) : letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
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
      16^k*(∑ u : Fin R, 2^(k-(J u).card)) ≤ 11^k*R*2^k := by
  classical
  intro m len n V E s l t r sl tr F good k d kp dp enough A B dis da db W
  obtain ⟨U,inst,hU,J,flip,H,P,Q,owns,graphs,uniform,moment⟩ := sample m s l t r sl tr k d kp dp enough A B dis da db
  letI := inst
  have sets : F=Orbit.chartFamily len s l t r := by
    ext D
    simp only [F,Orbit.chartFamily,Finset.mem_filter,Finset.mem_univ,true_and,decide_eq_true_eq]
    constructor
    · rintro ⟨hc,f,hs,hl,last,steps⟩
      exact ⟨⟨f,⟨hs,hl⟩,last,steps,hc⟩⟩
    · rintro ⟨f⟩
      exact ⟨f.card,f.walk,f.first.1,f.first.2,f.last,f.step⟩
  let e := Fintype.equivFin U
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp hU
  have hD := (graphs u ∅ ∅).1
  have ch := (Finset.mem_filter.mp hD).2
  have c := Orbit.chartFamily_card sl tr (of_decide_eq_true ch).some
  refine ⟨?_,?_,Fintype.card U,hU,J ∘ e.symm,flip ∘ e.symm,H ∘ e.symm,P ∘ e.symm,Q ∘ e.symm,?_,?_,?_,?_⟩
  · rw [sets]; simpa [n,V] using c
  · rw [sets]; exact Orbit.balance len s l t r
  · exact fun i x => owns (e.symm i) x
  · intro i x y
    exact ⟨sets.symm ▸ (graphs (e.symm i) x y).1,(graphs (e.symm i) x y).2⟩
  · intro D hd
    have orig := uniform D (sets ▸ hd)
    let tr := Equiv.prodCongr e (Equiv.refl (W × W))
    have eqc : (univ.filter (fun z : Fin (Fintype.card U) × (W × W) => H (e.symm z.1) ∪ P (e.symm z.1) z.2.1 ∪ Q (e.symm z.1) z.2.2=D)).card =
        (univ.filter (fun z : U × (W × W) => H z.1 ∪ P z.1 z.2.1 ∪ Q z.1 z.2.2=D)).card := by
      apply Finset.card_bij (fun z _ => tr.symm z)
      · intro z hz; exact Finset.mem_filter.mpr ⟨mem_univ _,(Finset.mem_filter.mp hz).2⟩
      · exact fun a _ b _ he => tr.symm.injective he
      · intro z hz
        refine ⟨tr z,Finset.mem_filter.mpr ⟨mem_univ _,?_⟩,tr.symm_apply_apply z⟩
        simpa [tr] using (Finset.mem_filter.mp hz).2
    rw [sets]
    convert orig using 1
    congr 1
    convert! eqc using 2 <;> congr!
  · have sums := e.symm.sum_comp (fun u : U => 2^(k-(J u).card) : U → Nat)
    simp only [Function.comp_apply]
    rw [sums]
    exact moment

end PEqualNP.Outside.L_lib_2957




namespace PEqualNP.Outside.L_lib_2957.Tree
open Finset Relation

variable {N : ℕ} {E : Type*}
abbrev G (N : ℕ) := Fin (N+1)
def Uses (op : G N→E⊕(G N×G N)) (i j : G N) := ∃ p q,op j=.inr (p,q) ∧ (i=p ∨ i=q)
abbrev Reach (op : G N→E⊕(G N×G N)) := ReflTransGen (Uses op)
def Ordered (op : G N→E⊕(G N×G N)) := ∀ j p q,op j=.inr (p,q) → p.val<j.val ∧ q.val<j.val ∧ p≠q
def FanOut (op : G N→E⊕(G N×G N)) : Prop := by
  classical exact ∀ i,(univ.filter (Uses op i)).card=if i=Fin.last N then 0 else 1

theorem uses_lt {op : G N→E⊕(G N×G N)} (ord : Ordered op) {i j} (use : Uses op i j) : i.val<j.val := by
  rcases use with ⟨p,q,eq,rfl|rfl⟩
  · exact (ord _ _ _ eq).1
  · exact (ord _ _ _ eq).2.1

theorem unique {op : G N→E⊕(G N×G N)} (fan : FanOut op) {i j k} (a : Uses op i j) (b : Uses op i k) : j=k := by
  classical
  have one : (univ.filter (Uses op i)).card≤1 := by rw [fan i];split_ifs <;> decide
  exact Finset.card_le_one.mp one j (by simp [a]) k (by simp [b])

theorem rootReach (op : G N→E⊕(G N×G N)) (ord : Ordered op) (fan : FanOut op) (i : G N) :
    Reach op i (Fin.last N) := by
  classical
  by_cases top : i=Fin.last N
  · subst i;exact .refl
  have one : 0<(univ.filter (Uses op i)).card := by rw [fan i,if_neg top];decide
  obtain ⟨j,hj⟩ := Finset.card_pos.mp one
  have edge := (Finset.mem_filter.mp hj).2
  exact (rootReach op ord fan j).head edge
termination_by N-i.val
decreasing_by have := uses_lt ord edge;have := j.isLt;omega

theorem reach_le {op : G N→E⊕(G N×G N)} (ord : Ordered op) {i j} (path : Reach op i j) :
    i.val≤j.val := by
  induction path with
  | refl => rfl
  | tail _ h ih => exact ih.trans (uses_lt ord h).le

theorem comparable {op : G N→E⊕(G N×G N)} (fan : FanOut op) {i a b} (pa : Reach op i a) (pb : Reach op i b) :
    Reach op a b ∨ Reach op b a := by
  induction pa using ReflTransGen.head_induction_on generalizing b with
  | refl => exact Or.inl pb
  | head e p ih =>
    rcases pb.cases_head with eq|⟨k,ik,kb⟩
    · subst b;exact Or.inr (p.head e)
    · obtain rfl := unique fan ik e
      exact ih kb

theorem siblings {op : G N→E⊕(G N×G N)} (ord : Ordered op) (fan : FanOut op)
    {i j p q} (raw : op j=.inr (p,q)) : ¬(Reach op i p ∧ Reach op i q) := by
  have P : Uses op p j := ⟨p,q,raw,Or.inl rfl⟩
  have Q : Uses op q j := ⟨p,q,raw,Or.inr rfl⟩
  obtain ⟨pj,qj,pq⟩ := ord j p q raw
  rintro ⟨a,b⟩
  rcases comparable fan a b with c|c
  · rcases c.cases_head with eq|⟨k,pk,kq⟩
    · exact pq eq
    · have := unique fan pk P;subst k;exact qj.not_ge (reach_le ord kq)
  · rcases c.cases_head with eq|⟨k,qk,kp⟩
    · exact pq eq.symm
    · have := unique fan qk Q;subst k;exact pj.not_ge (reach_le ord kp)

theorem splitAt {op : G N→E⊕(G N×G N)} {i j p q} (raw : op j=.inr (p,q))
    (ne : i≠j) : Reach op i j ↔ Reach op i p ∨ Reach op i q := by
  constructor
  · intro reach
    rcases reach.cases_tail with eq|⟨k,ik,a,b,h,hk⟩
    · exact (ne eq.symm).elim
    · rw [raw] at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj h)
      rcases hk with rfl|rfl
      · exact Or.inl ik
      · exact Or.inr ik
  · rintro (a|a)
    · exact a.tail ⟨p,q,raw,Or.inl rfl⟩
    · exact a.tail ⟨p,q,raw,Or.inr rfl⟩

theorem crossing {op : G N→E⊕(G N×G N)} (fan : FanOut op) {a i j}
    (edge : Uses op i j) (cut : Reach op i a ↔ ¬Reach op j a) : i=a := by
  by_contra ne
  by_cases seen : Reach op i a
  · rcases seen.cases_head with eq|⟨k,ek,ka⟩
    · exact ne eq
    · obtain rfl := unique fan edge ek
      exact (cut.mp seen) ka
  · have later : ¬ Reach op j a := fun h => seen (h.head edge)
    exact seen (cut.mpr later)

noncomputable def region (op : G N→E⊕(G N×G N)) (a : G N) : Finset (G N) := by
  classical exact univ.filter fun i => Reach op i a

theorem region_iff (op : G N→E⊕(G N×G N)) (i a) : i∈region op a ↔ Reach op i a := by
  classical simp [region]

end PEqualNP.Outside.L_lib_2957.Tree


namespace PEqualNP.Outside.L_lib_2957
open Finset

theorem momentRatio (k : ℕ) : 2^(k/2)*11^k ≤ 16^k := by
  let t := k/2
  have pair : 2^t*11^(2*t) ≤ 16^(2*t) := by
    rw [pow_mul,pow_mul,←mul_pow]
    exact Nat.pow_le_pow_left (by decide : 2*11^2≤16^2) t
  have eq : k=2*t ∨ k=2*t+1 := by dsimp [t];omega
  change 2^t*11^k ≤ 16^k
  rcases eq with h|h
  · exact (congrArg (fun i => 2^t*11^i) h).le.trans (pair.trans (congrArg (fun i : ℕ => 16^i) h.symm).le)
  · calc
      2^t*11^k = (2^t*11^(2*t))*11 := by rw [h,pow_succ];ring
      _ ≤ 16^(2*t)*16 := Nat.mul_le_mul pair (by decide)
      _ = 16^k := by rw [h,pow_succ]

theorem smallCorrelation {k a w f hits : ℕ} (pos : 0<f)
    (bound : 16^k*(2*hits-f)^2 ≤ 2^(w+1)*11^k*f^2)
    (low : 8*a^2*2^w < 2^(k/2)) : 2*a*(2*hits-f) ≤ f := by
  have cut : (2*a)^2*2^(w+1)*11^k ≤ 16^k := by
    calc
      _ = (8*a^2*2^w)*11^k := by rw [pow_succ];ring
      _ ≤ 2^(k/2)*11^k := Nat.mul_le_mul_right _ low.le
      _ ≤ _ := momentRatio _
  have scale : 16^k*((2*a*(2*hits-f))^2) ≤ 16^k*(f^2) := by
    calc
      _ = (2*a)^2*(16^k*(2*hits-f)^2) := by ring
      _ ≤ (2*a)^2*(2^(w+1)*11^k*f^2) := Nat.mul_le_mul_left _ bound
      _ = ((2*a)^2*2^(w+1)*11^k)*f^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ cut
  have sq : (2*a*(2*hits-f))^2≤f^2 := Nat.le_of_mul_le_mul_left scale (by positivity)
  by_contra! h
  exact (Nat.pow_lt_pow_left h (by decide : 2≠0)).not_ge sq

theorem seedFraction {seeds a f : ℕ} (pos : 0<f) (hits : Fin seeds→ℕ)
    (heavy : Finset (Fin seeds)) (le : ∀ i,hits i≤f)
    (small : ∀ i,i∉heavy → 2*a*(2*hits i-f)≤f)
    (mean : (a+1)*(seeds*f)≤2*a*∑ i,hits i) : seeds≤2*a*heavy.card := by
  classical
  have per (i : Fin seeds) : 4*a*hits i ≤ (2*a+1)*f + if i∈heavy then 2*a*f else 0 := by
    by_cases h : i∈heavy
    · rw [if_pos h]
      have := Nat.mul_le_mul_left (4*a) (le i)
      nlinarith
    · rw [if_neg h,add_zero]
      have d := small i h
      by_cases big : f≤2*hits i
      · have sub := Nat.sub_add_cancel big
        have eq := congrArg (fun v : ℕ => 2*a*v) sub
        nlinarith
      · have mul := Nat.mul_le_mul_left (2*a) (Nat.le_of_lt (by omega : 2*hits i < f))
        nlinarith
  have sum := Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset (Fin seeds))) => per i)
  simp only [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Finset.sum_ite_mem,Finset.univ_inter] at sum
  have twice := Nat.mul_le_mul_left 2 mean
  have finish : seeds*f≤(2*a*heavy.card)*f := by nlinarith
  exact Nat.le_of_mul_le_mul_right finish pos

end PEqualNP.Outside.L_lib_2957

namespace PEqualNP.Outside.L_lib_2957.Tree
open Finset Relation
variable {N : ℕ} {E : Type} [Fintype E] [DecidableEq E]

def occ (op : G N→E⊕(G N×G N)) (e : E) := univ.filter (fun i => op i=.inl e)
def singles (op : G N→E⊕(G N×G N)) := univ.filter (fun e => (occ op e).card=1)
def unused (op : G N→E⊕(G N×G N)) := univ.filter (fun e => (occ op e).card=0)
def repeated (op : G N→E⊕(G N×G N)) := univ.filter (fun e => 1<(occ op e).card)
noncomputable def marks (op : G N→E⊕(G N×G N)) (a : G N) : Finset E := by
  classical exact (singles op).filter (fun e => ∃ i,op i=.inl e ∧ Reach op i a)

theorem mem_marks {op : G N→E⊕(G N×G N)} {a : G N} {e : E} :
    e∈marks op a ↔ e∈singles op ∧ ∃ i,op i=.inl e ∧ Reach op i a := by classical simp [marks]

theorem disj {op : G N→E⊕(G N×G N)} : Disjoint (singles op) (unused op) := by
  rw [Finset.disjoint_left];intro e s u
  simp only [singles,unused,mem_filter,mem_univ,true_and] at s u
  omega

theorem poolCard (op : G N→E⊕(G N×G N)) :
    Fintype.card E-(repeated op).card=(singles op).card+(unused op).card := by
  have nd : Disjoint (singles op∪unused op) (repeated op) := by
    rw [Finset.disjoint_left]
    intro e h r
    simp only [singles,unused,repeated,mem_union,mem_filter,mem_univ,true_and] at h r
    omega
  have all : singles op∪unused op∪repeated op=univ := by
    ext e
    simp only [singles,unused,repeated,mem_union,mem_filter,mem_univ,true_and,iff_true]
    omega
  have card := congrArg Finset.card all
  rw [Finset.card_union_of_disjoint nd,Finset.card_union_of_disjoint disj,card_univ] at card
  omega

theorem rootMarks (op : G N→E⊕(G N×G N)) (ord : Ordered op) (fan : FanOut op) :
    marks op (Fin.last N)=singles op := by
  ext e
  rw [mem_marks]
  refine and_iff_left_iff_imp.mpr ?_
  intro single
  have one : (occ op e).card=1 := (mem_filter.mp single).2
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0<(occ op e).card)
  exact ⟨i,(mem_filter.mp hi).2,rootReach op ord fan i⟩

theorem only {op : G N→E⊕(G N×G N)} {i k e} (single : e∈singles op)
    (a : op i=.inl e) (b : op k=.inl e) : i=k := by
  have one : (occ op e).card=1 := (mem_filter.mp single).2
  exact card_le_one.mp one.le i (by simp [occ,a]) k (by simp [occ,b])

theorem leafMark (op : G N→E⊕(G N×G N)) {a e} (val : op a=.inl e) : (marks op a).card≤1 := by
  apply le_trans (Finset.card_le_card (t:={e}) ?_) (by simp)
  intro z hz
  obtain ⟨_,i,hi,path⟩ := mem_marks.mp hz
  rcases path.cases_tail with eq|⟨i,_,p,q,bad,_⟩
  · subst a; rw [val] at hi; simpa using (Sum.inl.inj hi).symm
  · rw [val] at bad;contradiction

theorem splitMarks (op : G N→E⊕(G N×G N)) (ord : Ordered op) (fan : FanOut op)
    {a p q} (val : op a=.inr (p,q)) : (marks op a).card=(marks op p).card+(marks op q).card := by
  have union : marks op a=marks op p∪marks op q := by
    ext e
    simp only [mem_union,mem_marks]
    constructor
    · rintro ⟨s,i,leaf,path⟩
      have ne : i≠a := by rintro rfl;rw [val] at leaf;contradiction
      rcases (splitAt val ne).mp path with left|right
      · exact Or.inl ⟨s,i,leaf,left⟩
      · exact Or.inr ⟨s,i,leaf,right⟩
    · rintro (⟨s,i,leaf,path⟩|⟨s,i,leaf,path⟩)
      · exact ⟨s,i,leaf,path.tail ⟨p,q,val,Or.inl rfl⟩⟩
      · exact ⟨s,i,leaf,path.tail ⟨p,q,val,Or.inr rfl⟩⟩
  rw [union]
  apply Finset.card_union_of_disjoint
  rw [Finset.disjoint_left]
  intro e left right
  obtain ⟨s,i,leaf,pathP⟩ := mem_marks.mp left
  obtain ⟨_,k,leafK,pathQ⟩ := mem_marks.mp right
  obtain rfl := only s leafK leaf
  exact siblings ord fan val ⟨pathP,pathQ⟩

theorem descend (op : G N→E⊕(G N×G N)) (ord : Ordered op) (fan : FanOut op) (T : ℕ) (two : 2≤T)
    (a : G N) (big : 2*T<3*(marks op a).card) :
    ∃ i : G N,T≤3*(marks op i).card ∧ 3*(marks op i).card≤2*T := by
  cases val : op a with
  | inl e => have := leafMark op val;omega
  | inr pair =>
    obtain ⟨p,q⟩ := pair
    have parts := splitMarks op ord fan val
    obtain ⟨pa,qa,_⟩ := ord _ _ _ val
    by_cases larger : (marks op q).card ≤ (marks op p).card
    · by_cases more : 2*T<3*(marks op p).card
      · exact descend op ord fan T two p more
      · exact ⟨p,by omega,by omega⟩
    · by_cases more : 2*T<3*(marks op q).card
      · exact descend op ord fan T two q more
      · exact ⟨q,by omega,by omega⟩
termination_by a.val

end PEqualNP.Outside.L_lib_2957.Tree

namespace PEqualNP.Outside.L_lib_2957.Tree
open Finset Relation
variable {N : ℕ} {E : Type} [Fintype E] [DecidableEq E]

noncomputable def boundary (op : G N→E⊕(G N×G N)) (S : Finset (G N)) : Finset (G N) := by
  classical exact univ.filter (fun i => ∃ j p q,op j=.inr (p,q) ∧ (i=p ∨ i=q) ∧ (i∈S ↔ j∉S))

theorem oneBoundary (op : G N→E⊕(G N×G N)) (fan : FanOut op) (a : G N) :
    (boundary op (region op a)).card≤1 := by
  apply le_trans (Finset.card_le_card (t:={a}) ?_) (by simp)
  intro i hi
  obtain ⟨j,p,q,eq,choice,cut⟩ := (mem_filter.mp hi).2
  simp only [region_iff] at cut
  exact mem_singleton.mpr (crossing fan ⟨p,q,eq,choice⟩ cut)

def FitsCut (op : G N→E⊕(G N×G N)) (R : Finset (G N)) (A B : Finset E) : Prop :=
  ∀ j e,op j=.inl e → (e∈A → j∈R) ∧ (e∈B → j∉R)

theorem separated (op : G N→E⊕(G N×G N)) (ord : Ordered op) (fan : FanOut op)
    (T : ℕ) (size : T=(singles op).card+(unused op).card) (two : 2≤T) :
    ∃ (R : Finset (G N)) (A B : Finset E),Disjoint A B ∧
      T≤3*A.card ∧ T≤3*B.card ∧ FitsCut op R A B ∧ (boundary op R).card≤1 := by
  classical
  let P := singles op∪unused op
  have total : P.card=T := (Finset.card_union_of_disjoint disj).trans size.symm
  have atCut (i : G N) (low : T≤3*(marks op i).card) (high : 3*(marks op i).card≤2*T) :
      ∃ (R : Finset (G N)) (A B : Finset E),Disjoint A B ∧
        T≤3*A.card ∧ T≤3*B.card ∧ FitsCut op R A B ∧ (boundary op R).card≤1 := by
    let A := marks op i
    have sub : A⊆P := fun e he => mem_union_left _ (mem_marks.mp he).1
    have eq := Finset.card_sdiff_of_subset sub
    have lim := Finset.card_le_card sub
    rw [total] at eq lim
    refine ⟨region op i,A,P\A,Finset.disjoint_left.mpr (fun e ha hb => (mem_sdiff.mp hb).2 ha),low,?_,?_,oneBoundary op fan i⟩
    · change 3*A.card≤2*T at high
      omega
    · intro j e leaf
      constructor
      · intro ha
        obtain ⟨s,u,eu,path⟩ := mem_marks.mp ha
        obtain rfl := only s leaf eu
        exact (region_iff _ _ _).mpr path
      · intro hb hr
        obtain ⟨pool,out⟩ := mem_sdiff.mp hb
        rcases mem_union.mp pool with s|u
        · exact out (mem_marks.mpr ⟨s,j,leaf,(region_iff _ _ _).mp hr⟩)
        · have zero : (occ op e).card=0 := (mem_filter.mp u).2
          have pos : 0<(occ op e).card := Finset.card_pos.mpr ⟨j,by simp [occ,leaf]⟩
          omega
  by_cases large : 2*T < 3*(marks op (Fin.last N)).card
  · obtain ⟨i,lo,hi⟩ := descend op ord fan T two _ large
    exact atCut i lo hi
  by_cases some : T≤3*(marks op (Fin.last N)).card
  · exact atCut _ some (by omega)
  rw [rootMarks op ord fan] at some
  have small : (singles op).card≤T/2 := by omega
  have avail : T/2-(singles op).card≤(unused op).card := by omega
  obtain ⟨extra,within,nextra⟩ := Finset.exists_subset_card_eq avail
  let A := singles op∪extra
  have sub : A⊆P := Finset.union_subset_union_right within
  have length : A.card=T/2 := by
    rw [show A=singles op∪extra from rfl,card_union_of_disjoint (disj.mono_right within),nextra];omega
  have rem := Finset.card_sdiff_of_subset sub
  rw [length,total] at rem
  refine ⟨univ,A,P\A,Finset.disjoint_left.mpr (fun e ha hb => (mem_sdiff.mp hb).2 ha),by omega,by omega,?_,?_⟩
  · intro j e leaf
    refine ⟨fun _ => mem_univ j,?_⟩
    intro elsewhere _
    obtain ⟨pool,out⟩ := mem_sdiff.mp elsewhere
    rcases mem_union.mp pool with s|u
    · exact out (mem_union_left _ s)
    · have zero : (occ op e).card=0 := (mem_filter.mp u).2
      have pos : 0<(occ op e).card := Finset.card_pos.mpr ⟨j,by simp [occ,leaf]⟩
      omega
  · simp [boundary]

theorem circuitCut (op : G N→E⊕(G N×G N)) (ord : Ordered op) (fan : FanOut op)
    (d : ℕ) (two : 2≤Fintype.card E-(repeated op).card)
    (large : 3*Fintype.card E≤d*(Fintype.card E-(repeated op).card)) :
    ∃ (R : Finset (G N)) (A B : Finset E), Disjoint A B ∧
      Fintype.card E≤d*A.card ∧ Fintype.card E≤d*B.card ∧ FitsCut op R A B ∧ (boundary op R).card≤1 := by
  obtain ⟨R,A,B,dis,ca,cb,fit,cost⟩ := separated op ord fan _ (poolCard op) two
  have dense {x : ℕ} (h : Fintype.card E-(repeated op).card≤3*x) : Fintype.card E≤d*x := by
    have bound := large.trans (Nat.mul_le_mul_left d h)
    rw [show d*(3*x)=3*(d*x) by ring] at bound
    omega
  exact ⟨R,A,B,dis,dense ca,dense cb,fit,cost⟩

end PEqualNP.Outside.L_lib_2957.Tree

namespace PEqualNP.Outside.L_lib_2957
open Finset Tree
variable {E : Type} [Fintype E] [DecidableEq E]

section
open scoped Classical
noncomputable def correct {N : ℕ} (F : Finset (Finset E)) (good : Finset E→Prop)
    (out : ℕ→Bool) (v : Finset E→G N→ℕ) :=
  (F.filter (fun D => out (v D (Fin.last N))=true ↔ good D)).card

def deterministic (F : Finset (Finset E)) (good : Finset E→Prop) (k d : ℕ) : Prop :=
  ∀ A B : Finset E,Disjoint A B → Fintype.card E≤d*A.card → Fintype.card E≤d*B.card →
    ∀ N : ℕ,∀ (op : G N→E⊕(G N×G N)) (R : Finset (G N)) (w : G N→ℕ)
      (leaf : G N→Bool→ℕ) (join : G N→ℕ→ℕ→ℕ) (out : ℕ→Bool) (v : Finset E→G N→ℕ),
      (∀ j p q,op j=.inr (p,q) → p.val<j.val ∧ q.val<j.val) → FitsCut op R A B →
      (∀ D j,v D j<2^(w j) ∧ v D j=(op j).elim (fun e => leaf j (decide (e∈D)))
        (fun z => join j (v D z.1) (v D z.2))) →
      16^k*(2*correct F good out v-F.card)^2 ≤ 2^((∑ i∈boundary op R,w i)+1)*11^k*F.card^2

theorem tree_bound (F : Finset (Finset E)) (good : Finset E→Prop) {k d a seeds : ℕ}
    (base : deterministic F good k d) (positive : 0<F.card) (dle : d≤Fintype.card E) (epos : 0<Fintype.card E)
    (nodes w : Fin seeds→ℕ) (op : (u : Fin seeds)→G (nodes u)→E⊕(G (nodes u)×G (nodes u)))
    (leaf : (u : Fin seeds)→G (nodes u)→Bool→ℕ) (join : (u : Fin seeds)→G (nodes u)→ℕ→ℕ→ℕ)
    (out : Fin seeds→ℕ→Bool) (v : (u : Fin seeds)→Finset E→G (nodes u)→ℕ)
    (ord : ∀ u,Ordered (op u)) (fan : ∀ u,FanOut (op u))
    (val : ∀ u D j,v u D j<2^(w u) ∧ v u D j=(op u j).elim
      (fun e => leaf u j (decide (e∈D))) (fun z => join u j (v u D z.1) (v u D z.2)))
    (mean : (a+1)*(seeds*F.card)≤2*a*(∑ u,correct F good (out u) (v u))) :
    seeds ≤ 2*a*(univ.filter (fun u : Fin seeds => d*(Fintype.card E-(repeated (op u)).card)<3*Fintype.card E ∨
      2^(k/2)≤8*a^2*2^(w u))).card := by
  classical
  apply seedFraction positive (fun u => correct F good (out u) (v u)) _ (fun _ => Finset.card_filter_le ..) _ mean
  intro u inside
  simp only [mem_filter,mem_univ,true_and,not_or,not_lt,not_le] at inside
  obtain ⟨dense,low⟩ := inside
  have two : 2≤Fintype.card E-(repeated (op u)).card := by
    by_contra! small
    have up := Nat.mul_le_mul_left d (Nat.le_of_lt_succ small)
    rw [mul_one] at up
    omega
  obtain ⟨R,A,B,apart,dA,dB,split,cost⟩ := circuitCut (op u) (ord u) (fan u) d two dense
  have est := base A B apart dA dB (nodes u) (op u) R (fun _ => w u) (leaf u) (join u) (out u) (v u)
    (fun i p q eq => ⟨(ord u i p q eq).1,(ord u i p q eq).2.1⟩) split (val u)
  have bits : (∑ _ ∈ boundary (op u) R,w u)≤w u := by
    rw [Finset.sum_const,nsmul_eq_mul]
    simpa using Nat.mul_le_mul_right (w u) cost
  apply smallCorrelation positive _ low
  apply est.trans
  gcongr
end
end PEqualNP.Outside.L_lib_2957

namespace PEqualNP.Outside.L_lib_2957
noncomputable def canonicalFilter {α : Type*} (s : Finset α) (p : α→Prop) : Finset α := by classical exact s.filter p
theorem normalizeFilter {α : Type*} (p : α→Prop) [DecidablePred p] (s : Finset α) : s.filter p=canonicalFilter s p := by classical ext x;simp [canonicalFilter]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 7000 in
theorem lift_bound (bound : (letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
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
      16^k*(2*h-F.card)^2 ≤ 2^(cost+1)*11^k*F.card^2)) : (letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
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
  ∀ a seeds : ℕ, 0 < a → 0 < seeds →
    let U := Fin seeds
    ∀ (nodes w : U → ℕ), let G := fun u : U => Fin (nodes u+1)
    ∀ (op : (u : U) → G u → E ⊕ (G u × G u))
      (leaf : (u : U) → G u → Bool → ℕ) (join : (u : U) → G u → ℕ → ℕ → ℕ)
      (out : U → ℕ → Bool) (v : (u : U) → Finset E → G u → ℕ),
      (∀ u j p q, op u j = Sum.inr (p,q) → p.val < j.val ∧ q.val < j.val ∧ p ≠ q) →
      (∀ u i, (Finset.univ.filter (fun j : G u => ∃ p q,
        op u j = Sum.inr (p,q) ∧ (i=p ∨ i=q))).card =
          (if i = Fin.last (nodes u) then 0 else 1)) →
      (∀ u D j, v u D j < 2^(w u) ∧ v u D j = (op u j).elim
        (fun e => leaf u j (decide (e ∈ D))) (fun z => join u j (v u D z.1) (v u D z.2))) →
      let reread := fun u : U => (Finset.univ.filter (fun e : E =>
        1 < (Finset.univ.filter (fun j : G u => op u j = Sum.inl e)).card)).card
      let hits := ∑ u : U, (F.filter (fun D =>
        out u (v u D (Fin.last (nodes u))) = true ↔ good D)).card
      (a+1)*(seeds*F.card) ≤ 2*a*hits →
        seeds ≤ 2*a*(Finset.univ.filter (fun u : U =>
          d*(n*n-reread u) < 3*n*n ∨ 2^(k/2) ≤ 8*a^2*2^(w u))).card) := by
  intro m len n V E s l t r sl tr F good k d hk hd enough a seeds ha hs U nodes w G op leaf join out v ord fan val reread hits mean
  classical
  have cardE : Fintype.card E=n*n := by simp [E,V]
  have dn : d≤n := by
    have dp : d≤d^5 := Nat.le_self_pow (by decide) _
    have coef : d^5≤16384*d^5 := Nat.le_mul_of_pos_left _ (by decide)
    have times : 16384*d^5≤16384*d^5*k := Nat.le_mul_of_pos_right _ hk
    exact le_trans dp (le_trans coef (times.trans enough))
  have ep : 0<Fintype.card E := by rw [cardE];exact Nat.mul_pos (by omega) (by omega)
  have dE : d≤Fintype.card E := by
    rw [cardE];exact dn.trans (Nat.le_mul_of_pos_right _ (by omega))
  have sameF : F=Path.family m s l t r := by
    ext D
    dsimp only [F,Path.family]
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact Iff.rfl
  have fpos : 0<F.card := by rw [sameF];exact Path.inhabitedFamily m s l t r sl tr
  have sameBit (P : Prop) (a b : Decidable P) : @decide P a = @decide P b :=
    congrArg (fun x => @decide P x) (Subsingleton.elim _ _)
  have cert : deterministic F good k d := by
    intro A B dis da db N op reg width leaf join out v prior owns fits
    rw [cardE] at da db
    have h := bound m s l t r sl tr k d hk hd enough A B dis da db N op reg width leaf join out v prior owns (by
      intro D j
      refine ⟨(fits D j).1,(fits D j).2.trans ?_⟩
      cases op j with
      | inl e => exact congrArg (leaf j) (sameBit _ _ _)
      | inr z => rfl)
    simpa only [Tree.boundary,correct,F,good,len,n,V,E,normalizeFilter] using h
  have use_eq (u : U) (i : G u) : Tree.Uses (op u) i = (fun j => ∃ p q,op u j=.inr (p,q) ∧ (i=p ∨ i=q)) := rfl
  have fans : ∀ u,Tree.FanOut (op u) := by
    intro u i
    by_cases top : i=Fin.last (nodes u)
    · simpa only [use_eq,if_pos top,normalizeFilter] using fan u i
    · simpa only [use_eq,if_neg top,normalizeFilter] using fan u i
  have h := tree_bound F good cert fpos dE ep nodes w op leaf join out v ord fans (fun u D j => by
    refine ⟨(val u D j).1,(val u D j).2.trans ?_⟩
    cases op u j with
    | inl e => exact congrArg (leaf u j) (sameBit _ _ _)
    | inr z => rfl) (by simpa only [hits,correct,normalizeFilter] using mean)
  rw [cardE] at h
  simpa only [reread,Tree.repeated,Tree.occ,Nat.mul_assoc,normalizeFilter] using h

end PEqualNP.Outside.L_lib_2957

namespace PEqualNP.Outside.L_lib_2957.Walsh
open Finset
variable {k : ℕ}
abbrev W (k : ℕ) := Finset (Fin k)
def bitSign (a : W k) (i : Fin k) : ℤ := if i∈a then -1 else 1
def char (a y : W k) : ℤ := ∏ i∈y,bitSign a i

theorem char_eq (a y : W k) : char a y = (-1:ℤ)^(a∩y).card := by
  classical
  unfold char bitSign
  rw [←Finset.prod_filter]
  have inter : y.filter (fun i => i∈a)=a∩y := by ext i;simp [and_comm]
  simp [inter]

theorem orthogonal (a b : W k) : (∑ y : W k,char a y*char b y)=if a=b then (2:ℤ)^k else 0 := by
  classical
  let e (i : Fin k) := bitSign a i*bitSign b i
  have sum : (∑ y : W k,char a y*char b y)=∏ i : Fin k,(e i+1) := by
    have h := Finset.prod_add_one (f:=e) (Finset.univ : Finset (Fin k))
    simpa only [Finset.powerset_univ,e,Finset.prod_mul_distrib,char] using h.symm
  rw [sum]
  by_cases eq : a=b
  · subst b
    have entry (i : Fin k) : e i+1=2 := by dsimp [e,bitSign];split_ifs <;> decide
    simp [entry]
  · have d : ∃ i, ¬(i∈a ↔ i∈b) := by
      by_contra! h;exact eq (Finset.ext h)
    obtain ⟨i,hi⟩ := d
    rw [if_neg eq]
    apply Finset.prod_eq_zero (mem_univ i)
    dsimp [e,bitSign];split_ifs <;> simp_all

theorem fiberBound (J a : W k) : (univ.filter (fun x : W k => x∩J=a)).card ≤ 2^(k-J.card) := by
  classical
  let fiber := univ.filter fun x : W k => x∩J=a
  let outside : Finset (Fin k) := univ\J
  have bound : fiber.card≤outside.powerset.card := by
    apply Finset.card_le_card_of_injOn (fun x => x\J)
    · intro x _
      apply Finset.mem_powerset.mpr
      intro i hi
      exact Finset.mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hi).2⟩
    · intro x hx y hy same
      have ea := (mem_filter.mp hx).2
      have eb := (mem_filter.mp hy).2
      ext i
      by_cases mem : i∈J
      · have := congrArg (fun f : W k => i∈f) (ea.trans eb.symm)
        simpa [mem] using (iff_of_eq this)
      · have := congrArg (fun f : W k => i∈f) same
        simpa [mem] using (iff_of_eq this)
  simpa [outside,Finset.card_sdiff_of_subset (Finset.subset_univ J)] using bound

theorem blockEnergy (J : W k) (X : Finset (W k)) :
    (∑ y : W k,(∑ x∈X,char (x∩J) y)^2) ≤
      (2:ℤ)^k * (X.card:ℤ) * 2^(k-J.card) := by
  classical
  have expansion (y : W k) : (∑ x∈X,char (x∩J) y)^2 =
      ∑ x∈X,∑ z∈X,char (x∩J) y*char (z∩J) y := by
    rw [pow_two,Finset.sum_mul_sum]
  have row (x : W k) : (∑ z∈X, ∑ y : W k,char (x∩J) y*char (z∩J) y) ≤ (2:ℤ)^k*2^(k-J.card) := by
    simp_rw [orthogonal]
    let fiber := X.filter fun z => x∩J=z∩J
    have count : fiber.card ≤ 2^(k-J.card) := by
      apply le_trans (Finset.card_le_card (t:=univ.filter (fun z : W k => z∩J=x∩J)) ?_) (fiberBound J _)
      intro z hz;exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2.symm⟩
    rw [←Finset.sum_filter]
    change (∑ _ ∈ fiber,(2:ℤ)^k) ≤ _
    rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
    gcongr
    exact_mod_cast count
  simp_rw [expansion]
  rw [Finset.sum_comm]
  have reorder (x : W k) : (∑ y : W k,∑ z∈X,char (x∩J) y*char (z∩J) y)=
      ∑ z∈X,∑ y : W k,char (x∩J) y*char (z∩J) y := Finset.sum_comm
  simp_rw [reorder]
  calc
    _ ≤ ∑ _ ∈ X,((2:ℤ)^k*2^(k-J.card)) := Finset.sum_le_sum (fun x _ => row x)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul];ring

theorem oneWay {T : Type} [Fintype T] [DecidableEq T] (J : W k) (msg : W k → T)
    (answer : T → W k → ℤ) (unit : ∀ t y,(answer t y)^2=1) :
    (∑ t : T,∑ y : W k,answer t y*(∑ x ∈ univ.filter (fun x => msg x=t),char (x∩J) y))^2
      ≤ (Fintype.card T:ℤ) * (2:ℤ)^(3*k) * 2^(k-J.card) := by
  classical
  let box (t : T) := univ.filter (fun x => msg x=t)
  let wave (t : T) (y : W k) := ∑ x∈box t,char (x∩J) y
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (T×W k))
    (fun z => answer z.1 z.2) (fun z => wave z.1 z.2)
  simp only [Fintype.sum_prod_type] at cs
  have count : (∑ t : T,(box t).card)=2^k := by
    have m := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (W k)) (Finset.univ : Finset T) msg
    simpa [box] using m
  have countZ : (∑ t : T,((box t).card:ℤ))=(2:ℤ)^k := by exact_mod_cast count
  have energy : (∑ t : T,∑ y : W k,(wave t y)^2)≤(2:ℤ)^k*2^k*2^(k-J.card) := by
    calc
      _ ≤ ∑ t : T,((2:ℤ)^k*(box t).card*2^(k-J.card)) :=
        Finset.sum_le_sum (fun t _ => blockEnergy J _)
      _ = _ := by rw [←Finset.sum_mul,←Finset.mul_sum,countZ]
  have mag : (∑ t : T,∑ y : W k,(answer t y)^2)=(Fintype.card T:ℤ)*2^k := by
    simp [unit,Fintype.card_finset]
  rw [mag] at cs
  calc
    _ ≤ _ := cs
    _ ≤ ((Fintype.card T:ℤ)*2^k)*((2:ℤ)^k*2^k*2^(k-J.card)) := by gcongr
    _ = _ := by
      rw [show 3*k=k+k+k by omega,pow_add,pow_add];ring

end PEqualNP.Outside.L_lib_2957.Walsh
namespace PEqualNP.Outside.L_lib_2957.Walsh
open Finset
variable {k : ℕ}

def prediction (b flip : Bool) : ℤ := if b≠flip then 1 else -1

theorem prediction_sq (b flip : Bool) : (prediction b flip)^2=1 := by
  cases b <;> cases flip <;> decide

theorem sign_eval (b flip : Bool) (c : ℕ) :
    (if ((b=true) ↔ (c+flip.toNat) % 2=0) then (1:ℤ) else -1) =
      prediction b flip * (-1:ℤ)^c := by
  simp only [neg_one_pow_eq_ite,Nat.even_iff]
  by_cases even : c % 2=0 <;> cases b <;> cases flip <;> simp [prediction,even] <;> omega

theorem score_moment {T : Type} [Fintype T] [DecidableEq T]
    (J : W k) (flip : Bool) (msg : W k → T) (answer : T→W k→Bool) :
    (∑ x : W k,∑ y : W k,if (answer (msg x) y=true ↔ ((x∩y∩J).card+flip.toNat) % 2=0)
      then (1:ℤ) else -1)^2 ≤ (Fintype.card T:ℤ)*(2:ℤ)^(3*k)*2^(k-J.card) := by
  classical
  let term (x y : W k) := prediction (answer (msg x) y) flip * char (x∩J) y
  have charVal (x y : W k) : char (x∩J) y = (-1:ℤ)^(x∩y∩J).card := by
    rw [char_eq,Finset.inter_right_comm]
  simp_rw [sign_eval,←charVal]
  change (∑ x : W k,∑ y : W k,term x y)^2 ≤ _
  have regroup := Finset.sum_fiberwise_of_maps_to (s:=univ) (t:=univ) (g:=msg)
    (fun _ _ => mem_univ _) (fun x => ∑ y : W k,term x y)
  rw [←regroup]
  have group (t : T) : (∑ x ∈ univ.filter (fun x => msg x=t),∑ y : W k,term x y) =
      ∑ y : W k,prediction (answer t y) flip*(∑ x∈univ.filter (fun x => msg x=t),char (x∩J) y) := by
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro y _
    rw [mul_sum]
    apply sum_congr rfl
    intro x hx
    simp only [term,(mem_filter.mp hx).2]
  simp_rw [group]
  exact oneWay J msg (fun t y => prediction (answer t y) flip) (fun _ _ => prediction_sq ..)

end PEqualNP.Outside.L_lib_2957.Walsh
namespace PEqualNP.Outside.L_lib_2957.Walsh
open Finset
variable {k : ℕ}

theorem rectangleMoment (J : W k) (A B : Finset (W k)) :
    (∑ y∈B,∑ x∈A,char (x∩J) y)^2 ≤ (A.card:ℤ)*B.card*2^k*2^(k-J.card) := by
  classical
  let wave (y : W k) := ∑ x∈A,char (x∩J) y
  have cs := Finset.sum_mul_sq_le_sq_mul_sq B (fun _ => (1:ℤ)) wave
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at cs
  have subset : (∑ y∈B,(wave y)^2)≤∑ y : W k,(wave y)^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  calc
    _ ≤ (B.card:ℤ)*(∑ y∈B,(wave y)^2) := cs
    _ ≤ (B.card:ℤ)*((2:ℤ)^k*A.card*2^(k-J.card)) := by gcongr;exact subset.trans (blockEnergy J A)
    _ = _ := by ring

theorem partitionMoment {T : Type} [Fintype T] [DecidableEq T]
    (J : W k) (flip : Bool) (sign : W k→W k→T) (answer : T→Bool)
    (A B : T→Finset (W k))
    (rect : ∀ t,(univ.filter fun z : W k×W k => sign z.1 z.2=t)=A t×ˢB t) :
    (∑ x : W k,∑ y : W k,if (answer (sign x y)=true ↔ ((x∩y∩J).card+flip.toNat) % 2=0)
      then (1:ℤ) else -1)^2 ≤ (Fintype.card T:ℤ)*(2:ℤ)^(3*k)*2^(k-J.card) := by
  classical
  let vals (x y : W k) := prediction (answer (sign x y)) flip * char (x∩J) y
  let wave (t : T) := ∑ y∈B t,∑ x∈A t,char (x∩J) y
  let s (t : T) := prediction (answer t) flip
  have charVal (x y : W k) : char (x∩J) y = (-1:ℤ)^(x∩y∩J).card := by
    rw [char_eq,Finset.inter_right_comm]
  simp_rw [sign_eval,←charVal]
  change (∑ x : W k,∑ y : W k,vals x y)^2≤_
  have regroup := Finset.sum_fiberwise_of_maps_to (s:=univ) (t:=univ) (g:=fun z : W k×W k => sign z.1 z.2)
    (fun _ _ => mem_univ _) (fun z => vals z.1 z.2)
  have volume : ∑ t : T,((A t).card:ℤ)*(B t).card = ((2:ℤ)^k)^2 := by
    have h := Finset.sum_card_fiberwise_eq_card_filter (univ : Finset (W k×W k)) (univ : Finset T)
      (fun z => sign z.1 z.2)
    simp only [rect,Finset.card_product,Finset.mem_univ,Finset.filter_true,Finset.card_univ,
      Fintype.card_prod,Fintype.card_finset,Fintype.card_fin] at h
    rw [pow_two];exact_mod_cast h
  have group (t : T) : (∑ z ∈ univ.filter (fun z : W k×W k => sign z.1 z.2=t),vals z.1 z.2)=s t*wave t := by
    calc
      _ = ∑ z ∈ univ.filter (fun z : W k×W k => sign z.1 z.2=t),s t*char (z.1∩J) z.2 := by
        apply sum_congr rfl;intro z hz;simp only [vals,s,(mem_filter.mp hz).2]
      _ = _ := by rw [rect,←Finset.mul_sum,Finset.sum_product,Finset.sum_comm]
  have flat : (∑ z : W k×W k,vals z.1 z.2) = ∑ x : W k,∑ y : W k,vals x y := Fintype.sum_prod_type _
  rw [←flat,←regroup]
  simp_rw [group]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset T) s wave
  simp only [s,prediction_sq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at cs
  have bound : (∑ t : T,(wave t)^2)≤((2:ℤ)^k)^2*2^k*2^(k-J.card) := by
    calc
      _ ≤ ∑ t : T,((A t).card:ℤ)*(B t).card*2^k*2^(k-J.card) := sum_le_sum (fun t _ => rectangleMoment J _ _)
      _ = _ := by rw [←Finset.sum_mul,←Finset.sum_mul,volume]
  calc
    _ ≤ _ := cs
    _ ≤ (Fintype.card T:ℤ)*(((2:ℤ)^k)^2*2^k*2^(k-J.card)) := by gcongr
    _ = _ := by rw [show 3*k=k+k+k by omega,pow_add,pow_add];ring

end PEqualNP.Outside.L_lib_2957.Walsh

namespace PEqualNP.Outside.L_lib_2957.Protocol
open Finset
abbrev Gate (n : ℕ) := Fin (n+1)
variable {N w : ℕ} {E X Y : Type} [DecidableEq E]
variable (op : Gate N → E ⊕ (Gate N × Gate N)) (box : Finset (Gate N))
variable (value : X → Y → Gate N → ℕ)
variable (ord : ∀ i p q, op i=.inr (p,q) → p.val < i.val ∧ q.val < i.val)
variable (join_congr : ∀ i p q,op i=.inr (p,q) → ∀ x y x' y',
  value x y p=value x' y' p → value x y q=value x' y' q → value x y i=value x' y' i)

include ord join_congr

theorem left_independent
    (closed : ∀ i p q,op i=.inr (p,q) → i∈box → p∈box ∧ q∈box)
    (leaf : ∀ i e,op i=.inl e → i∈box → ∀ x y z,value x y i=value x z i)
    (i : Gate N) (hi : i∈box) (x : X) (y z : Y) : value x y i=value x z i := by
  cases eq : op i with
  | inl e => exact leaf i e eq hi x y z
  | inr pq =>
    obtain ⟨p,q⟩ := pq
    have mem := closed i p q eq hi
    exact join_congr i p q eq x y x z
      (left_independent closed leaf p mem.1 x y z)
      (left_independent closed leaf q mem.2 x y z)
termination_by i.val
decreasing_by all_goals first | exact (ord _ _ _ eq).1 | exact (ord _ _ _ eq).2

theorem right_independent {g : Gate N}
    (cross : ∀ i p q,op i=.inr (p,q) → i∉box → ∀ j,j=p ∨ j=q → j∈box → j=g)
    (leaf : ∀ i e,op i=.inl e → i∉box → ∀ x x' y,value x y i=value x' y i)
    (i : Gate N) (hi : i∉box) (x x' : X) (y : Y)
    (matchG : value x y g=value x' y g) : value x y i=value x' y i := by
  cases eq : op i with
  | inl e => exact leaf i e eq hi x x' y
  | inr pq =>
    obtain ⟨p,q⟩ := pq
    apply join_congr i p q eq x y x' y
    · by_cases inside : p∈box
      · rwa [cross i p q eq hi p (.inl rfl) inside]
      · exact right_independent cross leaf p inside x x' y matchG
    · by_cases inside : q∈box
      · rwa [cross i p q eq hi q (.inr rfl) inside]
      · exact right_independent cross leaf q inside x x' y matchG
termination_by i.val
decreasing_by all_goals first | exact (ord _ _ _ eq).1 | exact (ord _ _ _ eq).2

omit ord join_congr in
theorem factorize {width : ℕ} (x₀ : X) (y₀ : Y) (g i : Gate N)
    (bound : ∀ x,value x y₀ g < 2^width)
    (left : ∀ x y,value x y g=value x y₀ g)
    (right : ∀ x x' y,value x y g=value x' y g → value x y i=value x' y i) :
    ∃ (msg : X→Fin (2^width)) (answer : Fin (2^width)→Y→ℕ),
      ∀ x y,value x y i=answer (msg x) y := by
  classical
  let msg (x : X) : Fin (2^width) := ⟨value x y₀ g,bound x⟩
  let repr (t : Fin (2^width)) : X := if h : ∃ x,msg x=t then h.choose else x₀
  have select (x : X) : msg (repr (msg x))=msg x := by
    have hx : ∃ a,msg a=msg x := ⟨x,rfl⟩
    simpa only [repr,dif_pos hx] using hx.choose_spec
  refine ⟨msg,(fun t y => value (repr t) y i),?_⟩
  intro x y
  apply right
  rw [left x y,left (repr _) y]
  exact (congrArg Fin.val (select x)).symm

theorem framed {width : ℕ} (x₀ : X) (y₀ : Y) (g i : Gate N) (inside : g∈box)
    (bound : ∀ x y j,value x y j < 2^width)
    (cross : ∀ j p q,op j=.inr (p,q) → ∀ h,h=p ∨ h=q → (h∈box ↔ j∉box) → h=g)
    (left : ∀ h e,op h=.inl e → h∈box → ∀ x y z,value x y h=value x z h)
    (right : ∀ h e,op h=.inl e → h∉box → ∀ x x' y,value x y h=value x' y h) :
    ∃ (msg : X→Fin (2^width)) (answer : Fin (2^width)→Y→ℕ),
      ∀ x y,value x y i=answer (msg x) y := by
  classical
  have closed : ∀ j p q,op j=.inr (p,q) → j∈box → p∈box ∧ q∈box := by
    intro j p q eq hj
    have each (h : Gate N) (used : h=p ∨ h=q) : h∈box := by
      by_contra outside
      have same := cross j p q eq h used (by simp [outside,hj])
      exact outside (same.symm ▸ inside)
    exact ⟨each p (.inl rfl),each q (.inr rfl)⟩
  by_cases hi : i∈box
  · exact ⟨fun x => ⟨value x y₀ i,bound x y₀ i⟩,fun msg _ => msg.val,
      fun x y => left_independent op box value ord join_congr closed left i hi x y y₀⟩
  · apply factorize value x₀ y₀ g i (fun x => bound x y₀ g)
    · exact fun x y => left_independent op box value ord join_congr closed left g inside x y y₀
    · exact right_independent op box value ord join_congr
        (fun j p q eq hj h used hh => cross j p q eq h used (by simp [hh,hj])) right i hi

theorem either_direction {width : ℕ} (x₀ : X) (y₀ : Y) (g i : Gate N)
    (bound : ∀ x y j,value x y j < 2^width)
    (cross : ∀ j p q,op j=.inr (p,q) → ∀ h,h=p ∨ h=q → (h∈box ↔ j∉box) → h=g)
    (left : ∀ h e,op h=.inl e → h∈box → ∀ x y z,value x y h=value x z h)
    (right : ∀ h e,op h=.inl e → h∉box → ∀ x x' y,value x y h=value x' y h) :
    (∃ (msg : X→Fin (2^width)) (answer : Fin (2^width)→Y→ℕ),
      ∀ x y,value x y i=answer (msg x) y) ∨
    (∃ (msg : Y→Fin (2^width)) (answer : Fin (2^width)→X→ℕ),
      ∀ x y,value x y i=answer (msg y) x) := by
  classical
  by_cases inside : g∈box
  · exact .inl (framed op box value ord join_congr x₀ y₀ g i inside bound cross left right)
  · right
    let swap := fun y x j => value x y j
    obtain ⟨msg,ans,works⟩ := framed op boxᶜ swap ord
      (fun j p q eq y x y' x' hp hq => join_congr j p q eq x y x' y' hp hq)
      y₀ x₀ g i (by simpa using inside) (fun y x j => bound x y j)
      (fun j p q eq h used sep => cross j p q eq h used (by
        simp only [Finset.mem_compl,not_not] at sep
        tauto))
      (fun h e eq hh y x x' => right h e eq (by simpa using hh) x x' y)
      (fun h e eq hh y y' x => left h e eq (by simpa using hh) x y y')
    exact ⟨msg,ans,fun x y => works y x⟩

omit ord join_congr in
theorem ownedLeaves (A B H : Finset E) (P : X→Finset E) (Q : Y→Finset E)
    (owned : ∀ h e,op h=.inl e → (e∈A → h∈box) ∧ (e∈B → h∉box))
    (pa : ∀ x,P x⊆A) (qb : ∀ y,Q y⊆B)
    (input : ∀ h e,op h=.inl e → ∀ x y x' y',
      (e∈H∪P x∪Q y ↔ e∈H∪P x'∪Q y') → value x y h=value x' y' h) :
    (∀ h e,op h=.inl e → h∈box → ∀ x y z,value x y h=value x z h) ∧
    (∀ h e,op h=.inl e → h∉box → ∀ x x' y,value x y h=value x' y h) := by
  constructor
  · intro h e eq hh x y z
    apply input h e eq
    have ne (b : Y) : e∉Q b := fun he => (owned h e eq).2 (qb b he) hh
    simp [ne]
  · intro h e eq hh x x' y
    apply input h e eq
    have ne (a : X) : e∉P a := fun he => hh ((owned h e eq).1 (pa a he))
    simp [ne]

end PEqualNP.Outside.L_lib_2957.Protocol


namespace PEqualNP.Outside.L_lib_2957.Distribution
open Finset

theorem uniform {I D : Type} [Fintype I] [DecidableEq D]
    (F : Finset D) (f : I→D) (inside : ∀ i,f i∈F) (tot : ℕ)
    (equalWeight : ∀ d∈F,F.card*(univ.filter (fun i => f i=d)).card=tot)
    (s : D→ℤ) : (F.card:ℤ)*(∑ i,s (f i))=(tot:ℤ)*(∑ d∈F,s d) := by
  classical
  rw [←Finset.sum_fiberwise_of_maps_to' (s:=univ) (fun i _ => inside i) s]
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.mul_sum]
  apply sum_congr rfl
  intro d hd
  rw [←mul_assoc]
  have h : (F.card:ℤ)*((univ.filter fun i => f i=d).card:ℤ)=tot := by exact_mod_cast equalWeight d hd
  rw [h]

theorem signs {D : Type} (F : Finset D) (p : D→Prop) [DecidablePred p] :
    (∑ d∈F,if p d then (1:ℤ) else -1)=2*((F.filter p).card:ℤ)-(F.card:ℤ) := by
  classical
  have each (d : D) : (if p d then (1:ℤ) else -1)= (if p d then (2:ℤ) else 0)-1 := by
    by_cases hh : p d <;> simp [hh]
  simp_rw [each]
  rw [sum_sub_distrib,←Finset.sum_filter]
  simp [mul_comm]

theorem mix {R : ℕ} (k w : ℕ) (pos : 0<R) (F adv : ℤ)
    (score weight : Fin R→ℤ)
    (equalWeight : F*(∑ u,score u)=(R:ℤ)*((2:ℤ)^k)^2*adv)
    (moment : ∀ u,(score u)^2≤2^w*((2:ℤ)^k)^3*(weight u))
    (decay : (16:ℤ)^k*(∑ u,weight u)≤11^k*R*2^k) :
    (16:ℤ)^k*adv^2≤2^w*11^k*F^2 := by
  let P : ℤ := 2^k
  have pp : 0<P := by dsimp [P];positivity
  have rp : 0<(R:ℤ) := by exact_mod_cast pos
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin R)) (fun _ => (1:ℤ)) score
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at cs
  have sq : (∑ u,score u)^2 ≤ (R:ℤ)*(2^w*P^3*(∑ u,weight u)) := by
    apply cs.trans
    apply mul_le_mul_of_nonneg_left _ rp.le
    rw [Finset.mul_sum]
    exact sum_le_sum (fun u _ => moment u)
  apply (mul_le_mul_iff_right₀ (show 0<P^4*(R:ℤ)^2 by positivity)).mp
  calc
    _ = 16^k*((R:ℤ)*P^2*adv)^2 := by ring
    _ = F^2*(16^k*(∑ u,score u)^2) := by rw [←equalWeight];ring
    _ ≤ F^2*(16^k*((R:ℤ)*(2^w*P^3*(∑ u,weight u)))) := by gcongr
    _ = (F^2*R*2^w*P^3)*(16^k*(∑ u,weight u)) := by ring
    _ ≤ (F^2*R*2^w*P^3)*(11^k*R*P) := by gcongr
    _ = _ := by ring

end PEqualNP.Outside.L_lib_2957.Distribution

namespace PEqualNP.Outside.L_lib_2957.Transcript
open Finset
variable {E X Y : Type} {N : ℕ}
abbrev Gate (n : ℕ) := Fin (n+1)

theorem mixed (op : Gate N→E⊕(Gate N×Gate N)) (R boundary : Finset (Gate N))
    (val : X→Y→Gate N→ℕ) (ord : ∀ j p q,op j=.inr (p,q) → p.val<j.val ∧ q.val<j.val)
    (wire : ∀ j p q,op j=.inr (p,q) → ∀ i,i=p ∨ i=q → (i∈R ↔ j∉R) → i∈boundary)
    (join : ∀ j p q,op j=.inr (p,q) → ∀ x y x' y',
      val x y p=val x' y' p → val x y q=val x' y' q → val x y j=val x' y' j)
    (left : ∀ i e,op i=.inl e → i∈R → ∀ x y z,val x y i=val x z i)
    (right : ∀ i e,op i=.inl e → i∉R → ∀ x x' y,val x y i=val x' y i)
    (x x' : X) (y y' : Y) (eqv : ∀ j∈boundary,val x y j=val x' y' j) (j : Gate N) :
    val x y' j=if j∈R then val x y j else val x' y' j := by
  cases eq : op j with
  | inl e =>
    by_cases here : j∈R
    · simpa [here] using left j e eq here x y' y
    · simpa [here] using right j e eq here x x' y'
  | inr pq =>
    obtain ⟨p,q⟩ := pq
    have pull (i : Gate N) (used : i=p ∨ i=q) (prior : i.val<j.val) :
        val x y' i=if j∈R then val x y i else val x' y' i := by
      rw [mixed op R boundary val ord wire join left right x x' y y' eqv i]
      by_cases here : j∈R <;> by_cases there : i∈R <;> simp [here,there]
      · exact (eqv i (wire j p q eq i used (by simp [here,there]))).symm
      · exact eqv i (wire j p q eq i used (by simp [here,there]))
    have hp := pull p (.inl rfl) (ord j p q eq).1
    have hq := pull q (.inr rfl) (ord j p q eq).2
    by_cases here : j∈R
    · simp only [if_pos here] at hp hq ⊢
      exact join j p q eq _ _ _ _ hp hq
    · simp only [if_neg here] at hp hq ⊢
      exact join j p q eq _ _ _ _ hp hq
termination_by j.val

theorem rectangle {T : Type} [DecidableEq T] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (sign : X→Y→T) (closed : ∀ x y x' y',sign x y=sign x' y' → sign x y'=sign x y)
    (t : T) : ∃ A : Finset X,∃ B : Finset Y,
      (univ.filter (fun z : X×Y => sign z.1 z.2=t))=A×ˢB := by
  classical
  let S := univ.filter (fun z : X×Y => sign z.1 z.2=t)
  refine ⟨S.image Prod.fst,S.image Prod.snd,?_⟩
  ext ⟨x,y⟩
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_product,Finset.mem_image]
  constructor
  · intro eq
    exact ⟨⟨(x,y),mem_filter.mpr ⟨mem_univ _,eq⟩,rfl⟩,⟨(x,y),mem_filter.mpr ⟨mem_univ _,eq⟩,rfl⟩⟩
  · rintro ⟨⟨⟨xx,y₀⟩,hx,rfl⟩,⟨⟨x₀,yy⟩,hy,rfl⟩⟩
    have ex := (mem_filter.mp hx).2
    have ey := (mem_filter.mp hy).2
    exact (closed xx y₀ x₀ yy (ex.trans ey.symm)).trans ex

end PEqualNP.Outside.L_lib_2957.Transcript
namespace PEqualNP.Outside.L_lib_2957.Transcript
open Finset
variable {N : ℕ} {E X Y : Type}
abbrev Word (B : Finset (Gate N)) (width : Gate N→ℕ) := (i : B)→Fin (2^(width i))

theorem word_card (B : Finset (Gate N)) (width : Gate N→ℕ) :
    Fintype.card (Word B width × Bool)=2^((∑ i∈B,width i)+1) := by
  simp only [Word,Fintype.card_prod,Fintype.card_bool,Fintype.card_pi,Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum,Finset.sum_coe_sort,pow_succ]

theorem transcripts [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (op : Gate N→E⊕(Gate N×Gate N)) (R B : Finset (Gate N))
    (width : Gate N→ℕ) (v : X→Y→Gate N→ℕ) (out : ℕ→Bool)
    (bound : ∀ x y j,v x y j < 2^(width j))
    (ord : ∀ j p q,op j=.inr (p,q) → p.val<j.val ∧ q.val<j.val)
    (wire : ∀ j p q,op j=.inr (p,q) → ∀ i,i=p ∨ i=q → (i∈R ↔ j∉R) → i∈B)
    (join : ∀ j p q,op j=.inr (p,q) → ∀ x y x' y',
      v x y p=v x' y' p → v x y q=v x' y' q → v x y j=v x' y' j)
    (left : ∀ i e,op i=.inl e → i∈R → ∀ x y z,v x y i=v x z i)
    (right : ∀ i e,op i=.inl e → i∉R → ∀ x x' y,v x y i=v x' y i) :
    ∃ sig : X→Y→Word B width×Bool,
      (∀ x y,(sig x y).2=out (v x y (Fin.last N))) ∧
      ∀ t,∃ A : Finset X,∃ C : Finset Y,
        (univ.filter (fun z : X×Y => sig z.1 z.2=t))=A×ˢC := by
  classical
  let sig (x : X) (y : Y) : Word B width×Bool :=
    (fun i => ⟨v x y i,bound x y i⟩,out (v x y (Fin.last N)))
  refine ⟨sig,fun _ _ => rfl,fun t => rectangle sig ?_ t⟩
  intro x y x' y' eq
  have agree (i : Gate N) (hi : i∈B) : v x y i=v x' y' i :=
    congrArg (fun s : Word B width×Bool => ((s.1 ⟨i,hi⟩).val)) eq
  have middle := mixed op R B v ord wire join left right x x' y y' agree
  apply Prod.ext
  · funext i
    apply Fin.ext
    change v x y' i=v x y i
    rw [middle,←agree i i.property,ite_self]
  · change out (v x y' (Fin.last N))=out (v x y (Fin.last N))
    rw [middle]
    split_ifs
    · rfl
    · exact (congrArg Prod.snd eq).symm

end PEqualNP.Outside.L_lib_2957.Transcript
namespace PEqualNP.Outside.L_lib_2957.Distribution
open Finset Walsh
open scoped Classical
variable {k R w : ℕ} {D : Type} [DecidableEq D]

theorem accuracy (F : Finset D) (ok : D→Prop) (ans : D→Bool)
    (graph : Fin R→W k→W k→D) (J : Fin R→W k) (flip : Fin R→Bool) (rp : 0<R)
    (inside : ∀ u x y,graph u x y∈F)
    (semantic : ∀ u x y,ok (graph u x y) ↔ ((x∩y∩J u).card+(flip u).toNat) % 2=0)
    (freq : ∀ d∈F,F.card*(univ.filter (fun z : Fin R × (W k × W k) => graph z.1 z.2.1 z.2.2=d)).card=R*(2^k)^2)
    (decay : 16^k*(∑ u,2^(k-(J u).card))≤11^k*R*2^k)
    (moment : ∀ u,(∑ x : W k,∑ y : W k,if (ans (graph u x y)=true ↔ ((x∩y∩J u).card+(flip u).toNat) % 2=0)
      then (1:ℤ) else -1)^2≤2^w*(2:ℤ)^(3*k)*2^(k-(J u).card)) :
    16^k*(2*(F.filter (fun d => ans d=true ↔ ok d)).card-F.card)^2≤2^w*11^k*F.card^2 := by
  classical
  let hit := F.filter (fun d => ans d=true ↔ ok d)
  let z (d : D) : ℤ := if (ans d=true ↔ ok d) then 1 else -1
  let score (u : Fin R) := ∑ x : W k,∑ y : W k,z (graph u x y)
  let weight (u : Fin R) : ℤ := 2^(k-(J u).card)
  have signSum : (∑ d∈F,z d)=2*(hit.card:ℤ)-F.card := signs F _
  have mass := uniform F (fun z : Fin R×(W k×W k) => graph z.1 z.2.1 z.2.2)
    (fun i => inside ..) (R*(2^k)^2) freq z
  simp only [Fintype.sum_prod_type,signSum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at mass
  have point (u : Fin R) : (score u)^2≤2^w*((2:ℤ)^k)^3*weight u := by
    have h := moment u
    rw [Nat.mul_comm 3 k,pow_mul] at h
    simpa only [score,z,semantic,weight] using h
  have decZ : (16:ℤ)^k*(∑ u,weight u)≤11^k*R*2^k := by
    dsimp [weight];exact_mod_cast decay
  have calcZ := mix k w rp (F.card:ℤ) (2*(hit.card:ℤ)-F.card) score weight mass point decZ
  change 16^k*(2*hit.card-F.card)^2≤_
  by_cases pos : F.card≤2*hit.card
  · exact_mod_cast (show (16:ℤ)^k*((2*hit.card-F.card:ℕ):ℤ)^2≤2^w*11^k*(F.card:ℤ)^2 by
      simpa only [Nat.cast_sub pos,Nat.cast_mul,Nat.cast_ofNat] using calcZ)
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge pos)];simp

end PEqualNP.Outside.L_lib_2957.Distribution
namespace PEqualNP.Outside.L_lib_2957.Transcript
open Finset Walsh

theorem circuitMoment {E : Type} [DecidableEq E] {k N : ℕ}
    (A B H : Finset E) (P Q : W k→Finset E)
    (subP : ∀ x,P x⊆A) (subQ : ∀ y,Q y⊆B)
    (J : W k) (flip : Bool) (op : Gate N→E⊕(Gate N×Gate N))
    (reg cut : Finset (Gate N)) (width : Gate N→ℕ)
    (leaf : Gate N→Bool→ℕ) (join : Gate N→ℕ→ℕ→ℕ) (out : ℕ→Bool)
    (v : Finset E→Gate N→ℕ) (ord : ∀ j p q,op j=.inr (p,q) → p.val<j.val ∧ q.val<j.val)
    (wire : ∀ j p q,op j=.inr (p,q) → ∀ i,i=p ∨ i=q → (i∈reg ↔ j∉reg) → i∈cut)
    (owned : ∀ h e,op h=.inl e → (e∈A → h∈reg) ∧ (e∈B → h∉reg))
    (calcV : ∀ D j,v D j < 2^(width j) ∧ v D j=(op j).elim
      (fun e => leaf j (decide (e∈D))) (fun z => join j (v D z.1) (v D z.2))) :
    (∑ x : W k,∑ y : W k,if (out (v (H∪P x∪Q y) (Fin.last N))=true ↔ ((x∩y∩J).card+flip.toNat) % 2=0)
      then (1:ℤ) else -1)^2 ≤ 2^((∑ i∈cut,width i)+1)*(2:ℤ)^(3*k)*2^(k-J.card) := by
  classical
  let graph (x y : W k) := H∪P x∪Q y
  let val (x y : W k) (i : Gate N) := v (graph x y) i
  have gateEq (h p q : Gate N) (eq : op h=.inr (p,q)) (x y : W k) :
      val x y h=join h (val x y p) (val x y q) := by
    simpa only [val,eq,Sum.elim_inr] using (calcV (graph x y) h).2
  have atom (h : Gate N) (e : E) (eq : op h=.inl e) (x y : W k) :
      val x y h=leaf h (decide (e∈graph x y)) := by
    simpa only [val,eq,Sum.elim_inl] using (calcV (graph x y) h).2
  obtain ⟨left,right⟩ := Protocol.ownedLeaves op reg val A B H P Q owned subP subQ
    (fun h e eq x y x' y' he => by
      rw [atom h e eq,atom h e eq]
      have eqv : e∈graph x y ↔ e∈graph x' y' := he
      by_cases mem : e∈graph x y
      · simp [mem,eqv.mp mem]
      · have second : e∉graph x' y' := fun hy => mem (eqv.mpr hy)
        simp [mem,second])
  obtain ⟨sig,ends,rect⟩ := transcripts op reg cut width val out (fun x y i => (calcV (graph x y) i).1)
    ord wire (fun j p q eq x y x' y' hp hq => by rw [gateEq j p q eq,gateEq j p q eq,hp,hq]) left right
  choose blocksX blocksY boxes using rect
  have bound := partitionMoment J flip sig Prod.snd blocksX blocksY boxes
  simpa only [ends,word_card,Nat.cast_pow,Nat.cast_ofNat,val,graph] using bound

end PEqualNP.Outside.L_lib_2957.Transcript
namespace PEqualNP.Outside.L_lib_2957

noncomputable def canonicalJoin {α : Type*} (s t : Finset α) : Finset α := by classical exact s∪t
theorem normalizeJoin {α : Type*} [DecidableEq α] (s t : Finset α) : s∪t=canonicalJoin s t := by classical ext x;simp [canonicalJoin]
noncomputable def canonicalMeet {α : Type*} (s t : Finset α) : Finset α := by classical exact s∩t
theorem normalizeMeet {α : Type*} [DecidableEq α] (s t : Finset α) : s∩t=canonicalMeet s t := by classical ext x;simp [canonicalMeet]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 7000 in
theorem geometry_bound (geom : (letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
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
      16^k*(∑ u : Fin R, 2^(k-(J u).card)) ≤ 11^k*R*2^k)) : (letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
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
  intro m len n V E s l t r sl tr F good k d hk hd size A B dis da db N G op reg width leaf join out v ord owns fits cost h
  classical
  let cut := Finset.univ.filter fun i : G => ∃ j p q,op j=.inr (p,q) ∧ (i=p ∨ i=q) ∧ (i∈reg ↔ j∉reg)
  have wire : ∀ j p q,op j=.inr (p,q) → ∀ i,i=p ∨ i=q → (i∈reg ↔ j∉reg) → i∈cut :=
    fun j p q eq i use across => Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,p,q,eq,use,across⟩
  obtain ⟨_,_,R,rp,J,flip,H,P,Q,parts,semantic,freq,decay⟩ := geom m s l t r sl tr k d hk hd size A B dis da db
  let graph (u : Fin R) (x y : Walsh.W k) := H u ∪ P u x ∪ Q u y
  have exactFits : ∀ D j,v D j < 2^(width j) ∧ v D j=(op j).elim
      (fun e => leaf j (decide (e∈D))) (fun z => join j (v D z.1) (v D z.2)) := by
    intro D j
    refine ⟨(fits D j).1,(fits D j).2.trans ?_⟩
    cases op j with
    | inl e => exact congrArg (leaf j) (congrArg (fun a => @decide (e∈D) a) (Subsingleton.elim _ _))
    | inr z => rfl
  have est := Distribution.accuracy F good (fun D => out (v D (Fin.last N))) graph J flip rp
    (fun u x y => by simpa only [graph,F,normalizeFilter,normalizeJoin] using (semantic u x y).1)
    (fun u x y => by simpa only [graph,good,normalizeJoin,normalizeMeet] using (semantic u x y).2)
    (by simpa only [graph,F,normalizeFilter,normalizeJoin] using freq) decay (fun u =>
      Transcript.circuitMoment A B (H u) (P u) (Q u) (fun x => (parts u x).1)
        (fun y => (parts u y).2.1) (J u) (flip u) op reg cut width leaf join out v ord wire owns exactFits)
  simpa only [h,cost,cut,normalizeFilter] using est

set_option maxHeartbeats 2000000 in
theorem geometry_tree (geom : (letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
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
      16^k*(∑ u : Fin R, 2^(k-(J u).card)) ≤ 11^k*R*2^k)) : (letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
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
  ∀ a seeds : ℕ, 0 < a → 0 < seeds →
    let U := Fin seeds
    ∀ (nodes w : U → ℕ), let G := fun u : U => Fin (nodes u+1)
    ∀ (op : (u : U) → G u → E ⊕ (G u × G u))
      (leaf : (u : U) → G u → Bool → ℕ) (join : (u : U) → G u → ℕ → ℕ → ℕ)
      (out : U → ℕ → Bool) (v : (u : U) → Finset E → G u → ℕ),
      (∀ u j p q, op u j = Sum.inr (p,q) → p.val < j.val ∧ q.val < j.val ∧ p ≠ q) →
      (∀ u i, (Finset.univ.filter (fun j : G u => ∃ p q,
        op u j = Sum.inr (p,q) ∧ (i=p ∨ i=q))).card =
          (if i = Fin.last (nodes u) then 0 else 1)) →
      (∀ u D j, v u D j < 2^(w u) ∧ v u D j = (op u j).elim
        (fun e => leaf u j (decide (e ∈ D))) (fun z => join u j (v u D z.1) (v u D z.2))) →
      let reread := fun u : U => (Finset.univ.filter (fun e : E =>
        1 < (Finset.univ.filter (fun j : G u => op u j = Sum.inl e)).card)).card
      let hits := ∑ u : U, (F.filter (fun D =>
        out u (v u D (Fin.last (nodes u))) = true ↔ good D)).card
      (a+1)*(seeds*F.card) ≤ 2*a*hits →
        seeds ≤ 2*a*(Finset.univ.filter (fun u : U =>
          d*(n*n-reread u) < 3*n*n ∨ 2^(k/2) ≤ 8*a^2*2^(w u))).card) := lift_bound (geometry_bound geom)
end PEqualNP.Outside.L_lib_2957

namespace PEqualNP.Outside.L_lib_2957
open Finset Layout Orbit
open scoped Classical
theorem actualSampleFits (samp : ∀ (m : ℕ) (s l t r : Fin (2*m+2)) (sl : s≠l) (tr : t≠r)
    (k d : ℕ) (hk : 0<k) (hd : 2≤d) (enough : 16384*d^5*k≤2*m+2)
    (A B : Finset (Fin (2*m+2) × Fin (2*m+2))) (_dis : Disjoint A B)
    (da : (2*m+2)*(2*m+2)≤d*A.card) (db : (2*m+2)*(2*m+2)≤d*B.card),
    let F:=chartFamily (2*m+1) s l t r
    ∃ (U : Type) (inst : Fintype U),letI := inst
      0<Fintype.card U ∧ ∃ (J : U→Finset (Fin k)) (flip : U→Bool) (H : U→Finset (Fin (2*m+2) × Fin (2*m+2)))
        (P Q : U→Finset (Fin k)→Finset (Fin (2*m+2) × Fin (2*m+2))),
        let graph := fun u x y => H u∪P u x∪Q u y
        (∀ u x,P u x⊆A ∧ Q u x⊆B ∧ Disjoint (H u) (P u x∪Q u x)) ∧
        (∀ u x y,graph u x y∈F ∧ (Layout.Good (graph u x y) s t ↔ ((x∩y∩J u).card+(flip u).toNat) % 2=0)) ∧
        (∀ D∈F,F.card*(univ.filter (fun z : U×(Finset (Fin k)×Finset (Fin k)) => graph z.1 z.2.1 z.2.2=D)).card
          =Fintype.card U*(2^k)^2) ∧
        16^k*(∑ u : U,2^(k-(J u).card))≤11^k*Fintype.card U*2^k) : SamplePaths := by
  classical
  intro m len n V E s l t r sl tr F good k d hk hd enough A B dis da db W
  obtain ⟨U,inst,hU,J,flip,H,P,Q,h₁,h₂,h₃,h₄⟩ := samp m s l t r sl tr k d hk hd enough A B dis da db
  letI := inst
  refine ⟨U,inst,hU,J,flip,H,P,Q,?_,?_,?_,h₄⟩
  · intro u x
    convert! h₁ u x using 1 <;> congr!
  · intro u x y
    convert! h₂ u x y using 1 <;> congr!
  intro D hd
  convert! h₃ D hd using 2 <;> congr!
end PEqualNP.Outside.L_lib_2957

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 7000 in
theorem PEqualNP.Outside.L_lib_2957 : (letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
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
  ∀ a seeds : ℕ, 0 < a → 0 < seeds →
    let U := Fin seeds
    ∀ (nodes w : U → ℕ), let G := fun u : U => Fin (nodes u+1)
    ∀ (op : (u : U) → G u → E ⊕ (G u × G u))
      (leaf : (u : U) → G u → Bool → ℕ) (join : (u : U) → G u → ℕ → ℕ → ℕ)
      (out : U → ℕ → Bool) (v : (u : U) → Finset E → G u → ℕ),
      (∀ u j p q, op u j = Sum.inr (p,q) → p.val < j.val ∧ q.val < j.val ∧ p ≠ q) →
      (∀ u i, (Finset.univ.filter (fun j : G u => ∃ p q,
        op u j = Sum.inr (p,q) ∧ (i=p ∨ i=q))).card =
          (if i = Fin.last (nodes u) then 0 else 1)) →
      (∀ u D j, v u D j < 2^(w u) ∧ v u D j = (op u j).elim
        (fun e => leaf u j (decide (e ∈ D))) (fun z => join u j (v u D z.1) (v u D z.2))) →
      let reread := fun u : U => (Finset.univ.filter (fun e : E =>
        1 < (Finset.univ.filter (fun j : G u => op u j = Sum.inl e)).card)).card
      let hits := ∑ u : U, (F.filter (fun D =>
        out u (v u D (Fin.last (nodes u))) = true ↔ good D)).card
      (a+1)*(seeds*F.card) ≤ 2*a*hits →
        seeds ≤ 2*a*(Finset.univ.filter (fun u : U =>
          d*(n*n-reread u) < 3*n*n ∨ 2^(k/2) ≤ 8*a^2*2^(w u))).card) :=
  PEqualNP.Outside.L_lib_2957.geometry_tree (PEqualNP.Outside.L_lib_2957.finishSamplePaths (PEqualNP.Outside.L_lib_2957.actualSampleFits PEqualNP.Outside.L_lib_2957.samplePaths))
