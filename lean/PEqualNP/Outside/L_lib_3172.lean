import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3172.Layout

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
end PEqualNP.Outside.L_lib_3172.Layout

namespace PEqualNP.Outside.L_lib_3172.Layout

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

end PEqualNP.Outside.L_lib_3172.Layout

namespace PEqualNP.Outside.L_lib_3172.Layout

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

end PEqualNP.Outside.L_lib_3172.Layout

namespace PEqualNP.Outside.L_lib_3172.Layout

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

end PEqualNP.Outside.L_lib_3172.Layout

namespace PEqualNP.Outside.L_lib_3172.Layout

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

end PEqualNP.Outside.L_lib_3172.Layout

namespace PEqualNP.Outside.L_lib_3172.Layout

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

end PEqualNP.Outside.L_lib_3172.Layout

namespace PEqualNP.Outside.L_lib_3172.Orbit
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

end PEqualNP.Outside.L_lib_3172.Orbit
namespace PEqualNP.Outside.L_lib_3172.Orbit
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

end PEqualNP.Outside.L_lib_3172.Orbit
namespace PEqualNP.Outside.L_lib_3172.Orbit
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

end PEqualNP.Outside.L_lib_3172.Orbit
namespace PEqualNP.Outside.L_lib_3172.Orbit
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

end PEqualNP.Outside.L_lib_3172.Orbit
namespace PEqualNP.Outside.L_lib_3172.Orbit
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

end PEqualNP.Outside.L_lib_3172.Orbit
namespace PEqualNP.Outside.L_lib_3172.Orbit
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

end PEqualNP.Outside.L_lib_3172.Orbit
namespace PEqualNP.Outside.L_lib_3172.Orbit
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

end PEqualNP.Outside.L_lib_3172.Orbit
namespace PEqualNP.Outside.L_lib_3172.Layout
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

end PEqualNP.Outside.L_lib_3172.Layout

namespace PEqualNP.Outside.L_lib_3172.Path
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

end PEqualNP.Outside.L_lib_3172.Path
namespace PEqualNP.Outside.L_lib_3172.Layout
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

end PEqualNP.Outside.L_lib_3172.Layout
namespace PEqualNP.Outside.L_lib_3172.Layout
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

end PEqualNP.Outside.L_lib_3172.Layout
namespace PEqualNP.Outside.L_lib_3172.Layout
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

end PEqualNP.Outside.L_lib_3172.Layout
namespace PEqualNP.Outside.L_lib_3172.Orbit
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

end PEqualNP.Outside.L_lib_3172.Orbit
namespace PEqualNP.Outside.L_lib_3172.Orbit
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

end PEqualNP.Outside.L_lib_3172.Orbit

namespace PEqualNP.Outside.L_lib_3172.Layout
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

end PEqualNP.Outside.L_lib_3172.Layout

namespace PEqualNP.Outside.L_lib_3172.Build
open Finset PEqualNP.Outside.L_lib_3172.Layout PEqualNP.Outside.L_lib_3172.Orbit

theorem a_inv : Function.Involutive a := fun x => by revert x; decide
theorem b_inv : Function.Involutive b := fun x => by revert x; decide

def aP : Equiv.Perm Lane := Function.Involutive.toPerm a a_inv
def bP : Equiv.Perm Lane := Function.Involutive.toPerm b b_inv
def jP : Equiv.Perm Lane := Function.Involutive.toPerm j j_inv

def bitAt (k : ℕ) (x : Fin k → Bool) (i : ℕ) : Bool := if h : i < k then x ⟨i,h⟩ else false

def stage (k : ℕ) (x y : Fin k → Bool) (t : ℕ) : Equiv.Perm Lane :=
  if t < 4*k then
    (if t % 2 = 0 then (if bitAt k x (t/4) then aP else 1) else (if bitAt k y (t/4) then bP else 1))
  else jP

def cntF (k : ℕ) (x y : Fin k → Bool) (i : ℕ) : ℕ :=
  ∑ t ∈ Finset.range i, (if (bitAt k x t && bitAt k y t) then 1 else 0)

theorem selP (c : Bool) (σ : Equiv.Perm Lane) (f : Lane → Lane) (hf : ∀ q, σ q = f q) (q : Lane) :
    (if c then σ else 1) q = select c f q := by
  cases c <;> simp [select, hf]

theorem run_blocks (k : ℕ) (x y : Fin k → Bool) (i : ℕ) (hi : i ≤ k) (p : Lane) :
    run (stage k x y) (4*i) p = shift (cntF k x y i) p := by
  induction i with
  | zero => simp [run, cntF, shift]
  | succ i ih =>
    have hik : i < k := by omega
    have e4 : 4*(i+1) = 4*i+1+1+1+1 := by ring
    rw [e4]
    simp only [run]
    rw [ih (by omega)]
    have s0 : stage k x y (4*i) = if x ⟨i,hik⟩ then aP else 1 := by
      simp [stage, bitAt, show 4*i < 4*k by omega, show (4*i) % 2 = 0 by omega,
        show 4*i/4 = i by omega, hik]
    have s1 : stage k x y (4*i+1) = if y ⟨i,hik⟩ then bP else 1 := by
      simp [stage, bitAt, show 4*i+1 < 4*k by omega, show (4*i+1) % 2 = 1 by omega,
        show (4*i+1)/4 = i by omega, hik]
    have s2 : stage k x y (4*i+1+1) = if x ⟨i,hik⟩ then aP else 1 := by
      simp [stage, bitAt, show 4*i+1+1 < 4*k by omega, show (4*i+1+1) % 2 = 0 by omega,
        show (4*i+1+1)/4 = i by omega, hik]
    have s3 : stage k x y (4*i+1+1+1) = if y ⟨i,hik⟩ then bP else 1 := by
      simp [stage, bitAt, show 4*i+1+1+1 < 4*k by omega, show (4*i+1+1+1) % 2 = 1 by omega,
        show (4*i+1+1+1)/4 = i by omega, hik]
    rw [s0, s1, s2, s3]
    have ha : ∀ q, aP q = a q := fun q => rfl
    have hb : ∀ q, bP q = b q := fun q => rfl
    rw [selP _ _ _ ha, selP _ _ _ hb, selP _ _ _ ha, selP _ _ _ hb]
    have hblk := block_eq (x ⟨i,hik⟩) (y ⟨i,hik⟩) (shift (cntF k x y i) p)
    unfold block at hblk
    rw [hblk, select_eq_shift, shift_add]
    congr 1
    simp only [cntF, Finset.sum_range_succ, bitAt, dif_pos hik]
    cases x ⟨i,hik⟩ <;> cases y ⟨i,hik⟩ <;> simp <;> omega

theorem run_all (k : ℕ) (x y : Fin k → Bool) (p : Lane) :
    run (stage k x y) (4*k+1) p = shift (cntF k x y k + 1) p := by
  simp only [run]
  rw [run_blocks k x y k le_rfl p]
  have : stage k x y (4*k) = jP := by simp [stage]
  rw [this]
  change j (shift (cntF k x y k) p) = _
  have h1 : j (shift (cntF k x y k) p) = shift 1 (shift (cntF k x y k) p) := rfl
  rw [h1, shift_add, Nat.add_comm]

def inp (k : ℕ) (x y : Fin k → Bool) : Input (4*k) where
  perm := stage k x y
  count := cntF k x y k + 1
  endAt := run_all k x y

def lmF (k : ℕ) (σ : Equiv.Perm (Fin k)) (t : Fin (levels (4*k))) : Fin (levels (4*k)) :=
  if h : t.val < 4*k ∧ t.val % 2 = 1 then
    ⟨4*(σ ⟨t.val/4, by omega⟩).val + t.val % 4, by
      have := (σ ⟨t.val/4, by omega⟩).isLt; unfold levels; omega⟩
  else t

theorem lmF_inv (k : ℕ) (σ : Equiv.Perm (Fin k)) (t : Fin (levels (4*k))) :
    lmF k σ.symm (lmF k σ t) = t := by
  unfold lmF
  by_cases h : t.val < 4*k ∧ t.val % 2 = 1
  · rw [dif_pos h]
    have hl := (σ ⟨t.val/4, by omega⟩).isLt
    have h2 : (4*(σ ⟨t.val/4, by omega⟩).val + t.val % 4) < 4*k ∧
        (4*(σ ⟨t.val/4, by omega⟩).val + t.val % 4) % 2 = 1 := by omega
    rw [dif_pos h2]
    apply Fin.ext
    simp only
    have h3 : (⟨(4*(σ ⟨t.val/4, by omega⟩).val + t.val % 4)/4, by omega⟩ : Fin k) =
        σ ⟨t.val/4, by omega⟩ := by apply Fin.ext; simp only; omega
    rw [h3, Equiv.symm_apply_apply]
    simp only
    omega
  · rw [dif_neg h, dif_neg h]

def lm (k : ℕ) (σ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (levels (4*k))) where
  toFun := lmF k σ
  invFun := lmF k σ.symm
  left_inv := lmF_inv k σ
  right_inv := fun t => by simpa using lmF_inv k σ.symm t

theorem lm_val_lt (k : ℕ) (σ : Equiv.Perm (Fin k)) (t : Fin (levels (4*k))) :
    (t.val < 4*k ∧ t.val % 2 = 1) ↔ ((lm k σ t).val < 4*k ∧ (lm k σ t).val % 2 = 1) := by
  change _ ↔ ((lmF k σ t).val < 4*k ∧ (lmF k σ t).val % 2 = 1)
  unfold lmF
  by_cases h : t.val < 4*k ∧ t.val % 2 = 1
  · rw [dif_pos h]
    have hl := (σ ⟨t.val/4, by omega⟩).isLt
    simp only
    omega
  · rw [dif_neg h]

theorem lm_fix (k : ℕ) (σ : Equiv.Perm (Fin k)) (t : Fin (levels (4*k)))
    (h : ¬ (t.val < 4*k ∧ t.val % 2 = 1)) : lm k σ t = t := by
  change lmF k σ t = t
  unfold lmF; rw [dif_neg h]

def aLev (k : ℕ) (i : Fin k) (c : Fin 2) : Fin (levels (4*k)) :=
  ⟨4*i.val + 2*c.val, by have := i.isLt; have := c.isLt; unfold levels; omega⟩
def bLev (k : ℕ) (i : Fin k) (c : Fin 2) : Fin (levels (4*k)) :=
  ⟨4*i.val + 2*c.val + 1, by have := i.isLt; have := c.isLt; unfold levels; omega⟩
def jLev (k : ℕ) : Fin (levels (4*k)) := ⟨4*k, by unfold levels; omega⟩

theorem lm_bLev (k : ℕ) (σ : Equiv.Perm (Fin k)) (i : Fin k) (c : Fin 2) :
    lm k σ (bLev k i c) = bLev k (σ i) c := by
  change lmF k σ _ = _
  unfold lmF bLev
  have hi := i.isLt; have hc := c.isLt
  have h : (4*i.val + 2*c.val + 1) < 4*k ∧ (4*i.val + 2*c.val + 1) % 2 = 1 := by omega
  rw [dif_pos h]
  have h3 : (⟨(4*i.val + 2*c.val + 1)/4, by omega⟩ : Fin k) = i := by apply Fin.ext; simp only; omega
  apply Fin.ext
  simp only [h3]
  omega

theorem lm_aLev (k : ℕ) (σ : Equiv.Perm (Fin k)) (i : Fin k) (c : Fin 2) :
    lm k σ (aLev k i c) = aLev k i c := by
  apply lm_fix; unfold aLev; simp only; omega

theorem lm_jLev (k : ℕ) (σ : Equiv.Perm (Fin k)) : lm k σ (jLev k) = jLev k := by
  apply lm_fix; unfold jLev; simp only; omega

def rhoF (k : ℕ) (σ : Equiv.Perm (Fin k)) : Port (4*k) → Port (4*k)
  | .wire t p => .wire (lm k σ t) p
  | .terminal p => .terminal p
  | .cap => .cap
  | .tail i => .tail i

theorem rhoF_inv (k : ℕ) (σ : Equiv.Perm (Fin k)) (v : Port (4*k)) :
    rhoF k σ.symm (rhoF k σ v) = v := by
  cases v with
  | wire t p =>
    simp only [rhoF]
    have : lm k σ.symm (lm k σ t) = t := lmF_inv k σ t
    rw [this]
  | terminal p => rfl
  | cap => rfl
  | tail i => rfl

def rho (k : ℕ) (σ : Equiv.Perm (Fin k)) : Equiv.Perm (Port (4*k)) where
  toFun := rhoF k σ
  invFun := rhoF k σ.symm
  left_inv := rhoF_inv k σ
  right_inv := fun v => by simpa using rhoF_inv k σ.symm v

def rhoX (k pad : ℕ) (σ : Equiv.Perm (Fin k)) : Equiv.Perm (FullPort (4*k) pad) :=
  Equiv.sumCongr (rho k σ) (Equiv.refl _)

def Phi (k pad : ℕ) (σ : Equiv.Perm (Fin k)) :
    Equiv.Perm (FullPort (4*k) pad × FullPort (4*k) pad) :=
  (rhoX k pad σ).prodCongr (rhoX k pad σ)

theorem Phi_base (k pad : ℕ) (σ : Equiv.Perm (Fin k)) (u v : Port (4*k)) :
    Phi k pad σ (baseEdge pad (u,v)) = baseEdge pad (rho k σ u, rho k σ v) := rfl

end PEqualNP.Outside.L_lib_3172.Build

namespace PEqualNP.Outside.L_lib_3172.Build
open Finset PEqualNP.Outside.L_lib_3172.Layout PEqualNP.Outside.L_lib_3172.Orbit

def aCell (k : ℕ) (x : Fin k → Bool) (z : Fin k × Fin 2 × Lane) : Cell (4*k) :=
  (.wire (aLev k z.1 z.2.1) ((if x z.1 then aP else 1) z.2.2), .wire (aLev k z.1 z.2.1) z.2.2)
def bCell (k : ℕ) (y : Fin k → Bool) (z : Fin k × Fin 2 × Lane) : Cell (4*k) :=
  (.wire (bLev k z.1 z.2.1) ((if y z.1 then bP else 1) z.2.2), .wire (bLev k z.1 z.2.1) z.2.2)
def jCell (k : ℕ) (p : Lane) : Cell (4*k) := (.wire (jLev k) (jP p), .wire (jLev k) p)

theorem stage_a (k : ℕ) (x y : Fin k → Bool) (i : Fin k) (c : Fin 2) :
    stage k x y (aLev k i c).val = if x i then aP else 1 := by
  have hi := i.isLt; have hc := c.isLt
  have h1 : 4*i.val + 2*c.val < 4*k := by omega
  have h2 : (4*i.val + 2*c.val) % 2 = 0 := by omega
  have h3 : (4*i.val + 2*c.val)/4 = i.val := by omega
  simp only [stage, aLev, h1, h2, h3, if_true, bitAt, dif_pos hi]

theorem stage_b (k : ℕ) (x y : Fin k → Bool) (i : Fin k) (c : Fin 2) :
    stage k x y (bLev k i c).val = if y i then bP else 1 := by
  have hi := i.isLt; have hc := c.isLt
  have h1 : 4*i.val + 2*c.val + 1 < 4*k := by omega
  have h2 : ¬ (4*i.val + 2*c.val + 1) % 2 = 0 := by omega
  have h3 : (4*i.val + 2*c.val + 1)/4 = i.val := by omega
  simp only [stage, bLev, h1, h2, h3, if_true, if_false, bitAt, dif_pos hi]

theorem stage_j (k : ℕ) (x y : Fin k → Bool) : stage k x y (jLev k).val = jP := by
  simp [stage, jLev]

theorem level_cases (k : ℕ) (t : Fin (levels (4*k))) :
    (∃ i c, t = aLev k i c) ∨ (∃ i c, t = bLev k i c) ∨ t = jLev k := by
  have ht := t.isLt
  unfold levels at ht
  by_cases h : t.val < 4*k
  · have hi : t.val/4 < k := by omega
    have hc : (t.val % 4)/2 < 2 := by omega
    by_cases hp : t.val % 2 = 0
    · left
      exact ⟨⟨t.val/4,hi⟩, ⟨(t.val % 4)/2,hc⟩, Fin.ext (by simp only [aLev]; omega)⟩
    · right; left
      exact ⟨⟨t.val/4,hi⟩, ⟨(t.val % 4)/2,hc⟩, Fin.ext (by simp only [bLev]; omega)⟩
  · right; right
    exact Fin.ext (by simp only [jLev]; omega)

theorem dyn_a (k : ℕ) (x y : Fin k → Bool) (i : Fin k) (c : Fin 2) (p : Lane) :
    dynamic (inp k x y) (inp k x y) (aLev k i c, p) = aCell k x (i,c,p) := by
  change (Port.wire _ (stage k x y (aLev k i c).val p), _) = _
  rw [stage_a]; rfl

theorem dyn_b (k : ℕ) (x y : Fin k → Bool) (i : Fin k) (c : Fin 2) (p : Lane) :
    dynamic (inp k x y) (inp k x y) (bLev k i c, p) = bCell k y (i,c,p) := by
  change (Port.wire _ (stage k x y (bLev k i c).val p), _) = _
  rw [stage_b]; rfl

theorem dyn_j (k : ℕ) (x y : Fin k → Bool) (p : Lane) :
    dynamic (inp k x y) (inp k x y) (jLev k, p) = jCell k p := by
  change (Port.wire _ (stage k x y (jLev k).val p), _) = _
  rw [stage_j]; rfl

theorem dyn_eq (k : ℕ) (x y : Fin k → Bool) :
    univ.image (dynamic (inp k x y) (inp k x y)) =
      univ.image (aCell k x) ∪ univ.image (bCell k y) ∪ univ.image (jCell k) := by
  ext e
  simp only [mem_image, mem_univ, true_and, mem_union]
  constructor
  · rintro ⟨⟨t,p⟩, rfl⟩
    rcases level_cases k t with ⟨i,c,rfl⟩ | ⟨i,c,rfl⟩ | rfl
    · exact Or.inl (Or.inl ⟨(i,c,p), (dyn_a k x y i c p).symm⟩)
    · exact Or.inl (Or.inr ⟨(i,c,p), (dyn_b k x y i c p).symm⟩)
    · exact Or.inr ⟨p, (dyn_j k x y p).symm⟩
  · rintro ((⟨⟨i,c,p⟩, rfl⟩ | ⟨⟨i,c,p⟩, rfl⟩) | ⟨p, rfl⟩)
    · exact ⟨(aLev k i c, p), dyn_a k x y i c p⟩
    · exact ⟨(bLev k i c, p), dyn_b k x y i c p⟩
    · exact ⟨(jLev k, p), dyn_j k x y p⟩

def SA (k pad : ℕ) (x : Fin k → Bool) : Finset (FullPort (4*k) pad × FullPort (4*k) pad) :=
  univ.image (fun z => baseEdge pad (aCell k x z))
def SB (k pad : ℕ) (y : Fin k → Bool) : Finset (FullPort (4*k) pad × FullPort (4*k) pad) :=
  univ.image (fun z => baseEdge pad (bCell k y z))
def PadX (k pad : ℕ) : Finset (FullPort (4*k) pad × FullPort (4*k) pad) :=
  univ.image (inLink (baseTarget (4*k)) : Fresh pad → _) ∪ univ.image (outLink : Fresh pad → _)
def S0 (k pad : ℕ) : Finset (FullPort (4*k) pad × FullPort (4*k) pad) :=
  (fixed (4*k)).map (baseEdge pad) ∪ (univ.image (jCell k)).map (baseEdge pad) ∪ PadX k pad

theorem Phi_a (k pad : ℕ) (σ : Equiv.Perm (Fin k)) (x : Fin k → Bool) (z : Fin k × Fin 2 × Lane) :
    Phi k pad σ (baseEdge pad (aCell k x z)) = baseEdge pad (aCell k x z) := by
  unfold aCell
  rw [Phi_base]
  change baseEdge pad (Port.wire (lm k σ _) _, Port.wire (lm k σ _) _) = _
  rw [lm_aLev]

theorem Phi_b (k pad : ℕ) (σ : Equiv.Perm (Fin k)) (y : Fin k → Bool) (z : Fin k × Fin 2 × Lane) :
    Phi k pad σ (baseEdge pad (bCell k (fun i => y (σ i)) z)) =
      baseEdge pad (bCell k y (σ z.1, z.2)) := by
  unfold bCell
  rw [Phi_base]
  change baseEdge pad (Port.wire (lm k σ _) _, Port.wire (lm k σ _) _) = _
  rw [lm_bLev]

theorem decomp (k pad : ℕ) (σ : Equiv.Perm (Fin k)) (x y : Fin k → Bool) :
    (padGraph pad (baseTarget (4*k)) (raw (inp k x (fun i => y (σ i))) (inp k x (fun i => y (σ i))))).map
      (Phi k pad σ).toEmbedding = SA k pad x ∪ SB k pad y ∪ (S0 k pad).map (Phi k pad σ).toEmbedding := by
  rw [padGraph, raw_eq, dyn_eq]
  ext e
  simp only [mem_map, mem_union, mem_image, mem_univ, true_and, SA, SB, S0, PadX,
    Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨d, hd, rfl⟩
    rcases hd with ⟨c, hc, rfl⟩ | hd
    · rcases hc with hc | ((⟨z, rfl⟩ | ⟨z, rfl⟩) | ⟨p, rfl⟩)
      · exact Or.inr ⟨_, Or.inl (Or.inl ⟨c, hc, rfl⟩), rfl⟩
      · exact Or.inl (Or.inl ⟨z, (Phi_a k pad σ x z).symm⟩)
      · exact Or.inl (Or.inr ⟨(σ z.1, z.2), (Phi_b k pad σ y z).symm⟩)
      · exact Or.inr ⟨_, Or.inl (Or.inr ⟨jCell k p, ⟨p, rfl⟩, rfl⟩), rfl⟩
    · exact Or.inr ⟨d, Or.inr hd, rfl⟩
  · rintro ((⟨z, rfl⟩ | ⟨z, rfl⟩) | ⟨d, hd, rfl⟩)
    · exact ⟨_, Or.inl ⟨aCell k x z, Or.inr (Or.inl (Or.inl ⟨z, rfl⟩)), rfl⟩, Phi_a k pad σ x z⟩
    · refine ⟨_, Or.inl ⟨bCell k (fun i => y (σ i)) (σ.symm z.1, z.2),
        Or.inr (Or.inl (Or.inr ⟨(σ.symm z.1, z.2), rfl⟩)), rfl⟩, ?_⟩
      rw [Phi_b]; simp
    · rcases hd with (⟨c, hc, rfl⟩ | ⟨c, ⟨p, rfl⟩, rfl⟩) | hd
      · exact ⟨_, Or.inl ⟨c, Or.inl hc, rfl⟩, rfl⟩
      · exact ⟨_, Or.inl ⟨jCell k p, Or.inr (Or.inr ⟨p, rfl⟩), rfl⟩, rfl⟩
      · exact ⟨d, Or.inr hd, rfl⟩

end PEqualNP.Outside.L_lib_3172.Build

namespace PEqualNP.Outside.L_lib_3172.Build
open Finset PEqualNP.Outside.L_lib_3172.Layout PEqualNP.Outside.L_lib_3172.Orbit

def lv (k pad : ℕ) : FullPort (4*k) pad → ℕ
  | .inl (.wire t _) => t.val
  | _ => 4*k

theorem lv_aCell (k pad : ℕ) (x : Fin k → Bool) (z : Fin k × Fin 2 × Lane) :
    lv k pad (baseEdge pad (aCell k x z)).1 = 4*z.1.val + 2*z.2.1.val ∧
    lv k pad (baseEdge pad (aCell k x z)).2 = 4*z.1.val + 2*z.2.1.val := ⟨rfl, rfl⟩

theorem lv_bCell (k pad : ℕ) (y : Fin k → Bool) (z : Fin k × Fin 2 × Lane) :
    lv k pad (baseEdge pad (bCell k y z)).1 = 4*z.1.val + 2*z.2.1.val + 1 ∧
    lv k pad (baseEdge pad (bCell k y z)).2 = 4*z.1.val + 2*z.2.1.val + 1 := ⟨rfl, rfl⟩

theorem lm_ne (k : ℕ) (σ : Equiv.Perm (Fin k)) {t u : Fin (levels (4*k))} (h : t ≠ u) :
    (lm k σ t).val ≠ (lm k σ u).val := fun e => h ((lm k σ).injective (Fin.ext e))

theorem S0_lv (k pad : ℕ) (σ : Equiv.Perm (Fin k)) (e) (he : e ∈ S0 k pad) :
    lv k pad (Phi k pad σ e).1 = lv k pad (Phi k pad σ e).2 → 4*k ≤ lv k pad (Phi k pad σ e).1 := by
  simp only [S0, PadX, mem_union, mem_map, mem_image, mem_univ, true_and, fixed] at he
  rcases he with (⟨c, ⟨idx, rfl⟩, rfl⟩ | ⟨c, ⟨p, rfl⟩, rfl⟩) | (⟨z, rfl⟩ | ⟨z, rfl⟩)
  · rcases idx with p | (⟨t,p⟩ | (b | (u | (i | i))))
    · intro _; exact Nat.le_refl _
    · simp only [fixedEdge, Phi_base, exitPort]
      split_ifs with h
      · intro e
        exfalso
        exact lm_ne k σ (show t ≠ ⟨t.val+1, h⟩ from fun q => by
          have := congrArg Fin.val q; simp at this) e
      · intro e; exact Nat.le_of_eq e.symm
    · fin_cases b <;> (intro _; exact Nat.le_refl _)
    · intro _; exact Nat.le_refl _
    · intro _; exact Nat.le_refl _
    · intro _; exact Nat.le_refl _
  · intro _
    change 4*k ≤ (lm k σ (jLev k)).val
    rw [lm_jLev]; exact Nat.le_refl _
  · intro _
    change 4*k ≤ lv k pad (Sum.inr z)
    exact Nat.le_refl _
  · intro _
    change 4*k ≤ lv k pad (Sum.inr z)
    exact Nat.le_refl _

theorem disj_AB (k pad : ℕ) (x y : Fin k → Bool) : Disjoint (SA k pad x) (SB k pad y) := by
  rw [Finset.disjoint_left]
  intro e he he'
  simp only [SA, SB, mem_image, mem_univ, true_and] at he he'
  obtain ⟨z, rfl⟩ := he
  obtain ⟨z', h⟩ := he'
  have h1 := congrArg (fun e => lv k pad e.2) h
  simp only [(lv_aCell k pad x z).2, (lv_bCell k pad y z').2] at h1
  omega

theorem disj_A0 (k pad : ℕ) (σ : Equiv.Perm (Fin k)) (x : Fin k → Bool) :
    Disjoint (SA k pad x) ((S0 k pad).map (Phi k pad σ).toEmbedding) := by
  rw [Finset.disjoint_left]
  intro e he he'
  simp only [SA, mem_image, mem_univ, true_and] at he
  obtain ⟨z, rfl⟩ := he
  rw [mem_map] at he'
  obtain ⟨d, hd, hde⟩ := he'
  have key := S0_lv k pad σ d hd
  simp only [Equiv.coe_toEmbedding] at hde
  rw [hde, (lv_aCell k pad x z).1, (lv_aCell k pad x z).2] at key
  have := z.1.isLt; have := z.2.1.isLt
  have := key rfl
  omega

theorem disj_B0 (k pad : ℕ) (σ : Equiv.Perm (Fin k)) (y : Fin k → Bool) :
    Disjoint (SB k pad y) ((S0 k pad).map (Phi k pad σ).toEmbedding) := by
  rw [Finset.disjoint_left]
  intro e he he'
  simp only [SB, mem_image, mem_univ, true_and] at he
  obtain ⟨z, rfl⟩ := he
  rw [mem_map] at he'
  obtain ⟨d, hd, hde⟩ := he'
  have key := S0_lv k pad σ d hd
  simp only [Equiv.coe_toEmbedding] at hde
  rw [hde, (lv_bCell k pad y z).1, (lv_bCell k pad y z).2] at key
  have := z.1.isLt; have := z.2.1.isLt
  have := key rfl
  omega

def testA (k pad : ℕ) (i : Fin k) : FullPort (4*k) pad × FullPort (4*k) pad :=
  baseEdge pad (.wire (aLev k i 0) 3, .wire (aLev k i 0) 1)
def testB (k pad : ℕ) (i : Fin k) : FullPort (4*k) pad × FullPort (4*k) pad :=
  baseEdge pad (.wire (bLev k i 0) 1, .wire (bLev k i 0) 0)

def lane1 (k pad : ℕ) : FullPort (4*k) pad → Lane
  | .inl (.wire _ p) => p
  | _ => 0

theorem memA (k pad : ℕ) (x : Fin k → Bool) (i : Fin k) : testA k pad i ∈ SA k pad x ↔ x i = true := by
  simp only [SA, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨⟨i',c,p⟩, h⟩
    have h1 := congrArg (fun e => lv k pad e.2) h
    have h2 := congrArg (fun e => lane1 k pad e.2) h
    have h3 := congrArg (fun e => lane1 k pad e.1) h
    simp only [(lv_aCell k pad x _).2] at h1
    change 4*i'.val + 2*c.val = 4*i.val + 2*0 at h1
    change p = 1 at h2
    have hc := c.isLt
    have ei : i' = i := Fin.ext (by omega)
    subst ei; subst h2
    change (if x i' then aP else 1) 1 = 3 at h3
    cases hx : x i' <;> simp_all [aP] <;> revert h3 <;> decide
  · intro hx
    refine ⟨(i,0,1), ?_⟩
    simp only [aCell, hx, testA, ite_true]
    rfl

theorem memB (k pad : ℕ) (y : Fin k → Bool) (i : Fin k) : testB k pad i ∈ SB k pad y ↔ y i = true := by
  simp only [SB, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨⟨i',c,p⟩, h⟩
    have h1 := congrArg (fun e => lv k pad e.2) h
    have h2 := congrArg (fun e => lane1 k pad e.2) h
    have h3 := congrArg (fun e => lane1 k pad e.1) h
    simp only [(lv_bCell k pad y _).2] at h1
    change 4*i'.val + 2*c.val + 1 = 4*i.val + 2*0 + 1 at h1
    change p = 0 at h2
    have hc := c.isLt
    have ei : i' = i := Fin.ext (by omega)
    subst ei; subst h2
    change (if y i' then bP else 1) 0 = 1 at h3
    cases hy : y i' <;> simp_all [bP] <;> revert h3 <;> decide
  · intro hy
    refine ⟨(i,0,0), ?_⟩
    simp only [bCell, hy, testB, ite_true]
    rfl

theorem SA_inj (k pad : ℕ) : Function.Injective (SA k pad) := by
  intro x x' h
  funext i
  have := (memA k pad x i).symm.trans (h ▸ memA k pad x' i)
  cases hx : x i <;> cases hx' : x' i <;> simp_all

theorem SB_inj (k pad : ℕ) : Function.Injective (SB k pad) := by
  intro y y' h
  funext i
  have := (memB k pad y i).symm.trans (h ▸ memB k pad y' i)
  cases hy : y i <;> cases hy' : y' i <;> simp_all

end PEqualNP.Outside.L_lib_3172.Build

namespace PEqualNP.Outside.L_lib_3172.Build
open Finset PEqualNP.Outside.L_lib_3172.Layout PEqualNP.Outside.L_lib_3172.Orbit

theorem lm_one (k : ℕ) (t : Fin (levels (4*k))) : lm k 1 t = t := by
  change lmF k 1 t = t
  unfold lmF
  split_ifs with h
  · apply Fin.ext; simp only [Equiv.Perm.one_apply]; omega
  · rfl

theorem rho_one (k : ℕ) (v : Port (4*k)) : rho k 1 v = v := by
  cases v with
  | wire t p => change Port.wire (lm k 1 t) p = _; rw [lm_one]
  | terminal p => rfl
  | cap => rfl
  | tail i => rfl

theorem Phi_one (k pad : ℕ) (e : FullPort (4*k) pad × FullPort (4*k) pad) : Phi k pad 1 e = e := by
  rcases e with ⟨u | u, v | v⟩ <;> simp only [Phi, rhoX, Equiv.prodCongr_apply, Prod.map,
    Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply, rho_one]

def bl (k : ℕ) (i j : Fin k) (c : Fin 4) : ℕ :=
  4*(if c.val < 2 then i else j).val + 2*(c.val % 2) + 1

theorem moved_level (k : ℕ) (i j : Fin k) (u : Fin (levels (4*k)))
    (h : lm k (Equiv.swap i j) u ≠ u) : ∃ c : Fin 4, bl k i j c = u.val := by
  by_cases hu : u.val < 4*k ∧ u.val % 2 = 1
  · have hq : u.val/4 < k := by omega
    by_cases e1 : (⟨u.val/4, hq⟩ : Fin k) = i
    · refine ⟨⟨(u.val % 4)/2, by omega⟩, ?_⟩
      simp only [bl]
      rw [if_pos (by omega), ← e1]
      simp only
      omega
    · by_cases e2 : (⟨u.val/4, hq⟩ : Fin k) = j
      · refine ⟨⟨2 + (u.val % 4)/2, by omega⟩, ?_⟩
        simp only [bl]
        rw [if_neg (by omega), ← e2]
        simp only
        omega
      · exfalso
        apply h
        change lmF k _ u = u
        unfold lmF
        rw [dif_pos hu]
        apply Fin.ext
        simp only
        rw [Equiv.swap_apply_of_ne_of_ne e1 e2]
        simp only
        omega
  · exact absurd (lm_fix k _ u hu) h

def gB (k pad : ℕ) (i j : Fin k) (z : Fin 4 × Fin 2 × Lane) : FullPort (4*k) pad × FullPort (4*k) pad :=
  baseEdge pad (fixedEdge (.inr (.inl (⟨bl k i j z.1 - z.2.1.val, by
    have := i.isLt; have := j.isLt; have := z.1.isLt
    unfold bl levels; split_ifs <;> omega⟩, z.2.2))))

theorem rho_exit (k : ℕ) (σ : Equiv.Perm (Fin k)) (t : Fin (levels (4*k))) (p : Lane)
    (h : rho k σ (exitPort t p) ≠ exitPort t p) :
    ∃ h' : t.val + 1 < levels (4*k), lm k σ ⟨t.val+1, h'⟩ ≠ ⟨t.val+1, h'⟩ := by
  unfold exitPort at h
  split_ifs at h with h1
  · refine ⟨h1, fun e => h ?_⟩
    change Port.wire (lm k σ _) p = _
    rw [e]
  · exact absurd rfl h

theorem moved_sub (k pad : ℕ) (i j : Fin k) :
    (S0 k pad).filter (fun e => Phi k pad (Equiv.swap i j) e ≠ e) ⊆ univ.image (gB k pad i j) := by
  intro e he
  rw [mem_filter] at he
  obtain ⟨he, hmv⟩ := he
  simp only [S0, PadX, mem_union, mem_map, mem_image, mem_univ, true_and, fixed] at he
  rw [mem_image]
  rcases he with (⟨c, ⟨idx, rfl⟩, rfl⟩ | ⟨c, ⟨p, rfl⟩, rfl⟩) | (⟨z, rfl⟩ | ⟨z, rfl⟩)
  · rcases idx with p | (⟨t,p⟩ | (b | (u | (q | q))))
    · exfalso; apply hmv
      change baseEdge pad (Port.terminal p, Port.wire (lm k _ 0) p) = _
      rw [lm_fix k _ 0 (by simp)]; rfl
    · rw [Phi_base] at hmv
      by_cases h1 : rho k (Equiv.swap i j) (Port.wire t p) ≠ Port.wire t p
      · have h2 : lm k (Equiv.swap i j) t ≠ t := fun e => h1 (by
          change Port.wire (lm k _ t) p = _; rw [e])
        obtain ⟨c, hc⟩ := moved_level k i j t h2
        refine ⟨(c, 0, p), mem_univ _, ?_⟩
        simp only [gB]
        congr 4
        refine Prod.ext (Fin.ext ?_) rfl
        simp only [Fin.val_zero]; omega
      · have h1' : rho k (Equiv.swap i j) (Port.wire t p) = Port.wire t p := not_not.mp h1
        have h3 : rho k (Equiv.swap i j) (exitPort t p) ≠ exitPort t p := fun e => hmv (by
          change baseEdge pad (rho k _ (Port.wire t p), rho k _ (exitPort t p)) = _
          rw [h1', e]; rfl)
        obtain ⟨h4, h5⟩ := rho_exit k _ t p h3
        obtain ⟨c, hc⟩ := moved_level k i j _ h5
        refine ⟨(c, 1, p), mem_univ _, ?_⟩
        simp only [gB]
        congr 4
        refine Prod.ext (Fin.ext ?_) rfl
        simp only [Fin.val_one] at hc ⊢; omega
    · exfalso; apply hmv
      fin_cases b <;> rfl
    · exfalso; exact hmv rfl
    · exfalso; exact hmv rfl
    · exfalso; exact hmv rfl
  · exfalso; apply hmv
    change baseEdge pad (Port.wire (lm k _ (jLev k)) _, Port.wire (lm k _ (jLev k)) _) = _
    rw [lm_jLev]; rfl
  · exfalso; apply hmv
    simp only [inLink, priorName, baseTarget]
    split_ifs <;> rfl
  · exfalso; exact hmv rfl

theorem moved_card (k pad : ℕ) (i j : Fin k) :
    ((S0 k pad).filter (fun e => Phi k pad (Equiv.swap i j) e ≠ e)).card ≤ 32 := by
  refine (card_le_card (moved_sub k pad i j)).trans (card_image_le.trans ?_)
  simp [Lane]

theorem swap_bound (k pad n : ℕ) (α β : FullPort (4*k) pad ≃ Fin n) (i j : Fin k) :
    let C := fun σ => mapEdges α β ((S0 k pad).map (Phi k pad σ).toEmbedding)
    (C (Equiv.swap i j) \ C 1).card + (C 1 \ C (Equiv.swap i j)).card ≤ 64 := by
  intro C
  have one : (S0 k pad).map (Phi k pad 1).toEmbedding = S0 k pad := by
    ext e; simp only [mem_map, Equiv.coe_toEmbedding, Phi_one]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro h; exact ⟨e, h, rfl⟩
  simp only [C, mapEdges, one, ← Finset.map_sdiff, card_map]
  set Φ := Phi k pad (Equiv.swap i j)
  have c1 : ((S0 k pad).map Φ.toEmbedding \ S0 k pad).card ≤ 32 := by
    refine (card_le_card (t := ((S0 k pad).filter (fun e => Φ e ≠ e)).map Φ.toEmbedding) ?_).trans
      ((card_map _).le.trans (moved_card k pad i j))
    intro e he
    rw [mem_sdiff, mem_map] at he
    obtain ⟨⟨d, hd, rfl⟩, hn⟩ := he
    rw [mem_map]
    refine ⟨d, mem_filter.mpr ⟨hd, fun h => hn ?_⟩, rfl⟩
    simp only [Equiv.coe_toEmbedding] at h ⊢
    rw [h]; exact hd
  have c2 : (S0 k pad \ (S0 k pad).map Φ.toEmbedding).card ≤ 32 := by
    refine (card_le_card ?_).trans (moved_card k pad i j)
    intro e he
    rw [mem_sdiff] at he
    refine mem_filter.mpr ⟨he.1, fun h => he.2 ?_⟩
    rw [mem_map]; exact ⟨e, he.1, h⟩
  omega

end PEqualNP.Outside.L_lib_3172.Build

namespace PEqualNP.Outside.L_lib_3172.Build
open Finset PEqualNP.Outside.L_lib_3172.Layout PEqualNP.Outside.L_lib_3172.Orbit

theorem chart_F {V : Type} {L L0 : ℕ} {s l t r : V} {D : Finset (V × V)}
    (c : Chart V L s l t r D) (h : L = L0) :
    D.card = 2*L0 ∧ ∃ f : (Fin 2 × Fin (L0+1)) ≃ (V ⊕ V),
      f (0,0) = Sum.inl s ∧ f (1,0) = Sum.inl l ∧
      ((f (0,Fin.last L0) = Sum.inr t ∧ f (1,Fin.last L0) = Sum.inr r) ∨
       (f (0,Fin.last L0) = Sum.inr r ∧ f (1,Fin.last L0) = Sum.inr t)) ∧
      ∀ (j : Fin 2) (i : Fin L0), ∃ e ∈ D,
        (f (j,i.castSucc) = Sum.inl e.1 ∧ f (j,i.succ) = Sum.inr e.2) ∨
        (f (j,i.castSucc) = Sum.inr e.2 ∧ f (j,i.succ) = Sum.inl e.1) := by
  subst h
  exact ⟨c.card, c.walk, c.first.1, c.first.2, c.last, c.step⟩

theorem map_trans (k pad n : ℕ) (σ : Equiv.Perm (Fin k)) (α β : FullPort (4*k) pad ≃ Fin n)
    (D : Finset (FullPort (4*k) pad × FullPort (4*k) pad)) :
    mapEdges ((rhoX k pad σ).trans α) ((rhoX k pad σ).trans β) D =
      mapEdges α β (D.map (Phi k pad σ).toEmbedding) := by
  simp only [mapEdges, Finset.map_map]
  rfl

theorem rhoX_exit (k pad : ℕ) (σ : Equiv.Perm (Fin k)) (q : Fin 2) :
    rhoX k pad σ (exitName (baseTarget (4*k)) q) = exitName (baseTarget (4*k)) q := by
  simp only [exitName, baseTarget]
  split_ifs <;> rfl

theorem card_full (m k : ℕ) (hn : 24*k+16 ≤ 2*m+1+1) :
    Fintype.card (FullPort (4*k) ((2*m+1+1 - (24*k+14))/2)) = 2*m+1+1 := by
  have pc := port_card (inp k (fun _ => false) (fun _ => false))
  simp only [FullPort, Extended, Fresh, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, pc]
  unfold Layout.dist levels
  omega

theorem construct (m k : ℕ) (hn : 24*k+16 ≤ 2*m+1+1) (s l t r : Fin (2*m+1+1)) (sl : s ≠ l) (tr : t ≠ r) :
    ∃ (X Y : (Fin k → Bool) → Finset (Fin (2*m+1+1) × Fin (2*m+1+1)))
      (C : Equiv.Perm (Fin k) → Finset (Fin (2*m+1+1) × Fin (2*m+1+1))),
      Function.Injective X ∧ Function.Injective Y ∧
      (∀ x y π, Disjoint (X x) (Y y) ∧ Disjoint (X x) (C π) ∧ Disjoint (Y y) (C π)) ∧
      (∀ i j : Fin k, (C (Equiv.swap i j) \ C 1).card + (C 1 \ C (Equiv.swap i j)).card ≤ 64) ∧
      (∀ π x y, ((X x ∪ Y y ∪ C π).card = 2*(2*m+1) ∧ ∃ f : (Fin 2 × Fin (2*m+1+1)) ≃
          (Fin (2*m+1+1) ⊕ Fin (2*m+1+1)),
        f (0,0) = Sum.inl s ∧ f (1,0) = Sum.inl l ∧
        ((f (0,Fin.last (2*m+1)) = Sum.inr t ∧ f (1,Fin.last (2*m+1)) = Sum.inr r) ∨
         (f (0,Fin.last (2*m+1)) = Sum.inr r ∧ f (1,Fin.last (2*m+1)) = Sum.inr t)) ∧
        ∀ (j : Fin 2) (i : Fin (2*m+1)), ∃ e ∈ X x ∪ Y y ∪ C π,
          (f (j,i.castSucc) = Sum.inl e.1 ∧ f (j,i.succ) = Sum.inr e.2) ∨
          (f (j,i.castSucc) = Sum.inr e.2 ∧ f (j,i.succ) = Sum.inl e.1)) ∧
        (Good (X x ∪ Y y ∪ C π) s t ↔ (cntF k x (fun i => y (π i)) k) % 2 = 1)) := by
  set pad := (2*m+1+1 - (24*k+14))/2 with hpad
  have hc := card_full m k hn
  let e : FullPort (4*k) pad ≃ Fin (2*m+1+1) := Fintype.equivFinOfCardEq hc
  obtain ⟨α, hαs, hαl⟩ := Path.setPair e (distinctTerminals (4*k) pad).1 sl
  obtain ⟨β, hβt, hβr⟩ := Path.setPair e (distinctTerminals (4*k) pad).2 tr
  refine ⟨fun x => mapEdges α β (SA k pad x), fun y => mapEdges α β (SB k pad y),
    fun π => mapEdges α β ((S0 k pad).map (Phi k pad π).toEmbedding), ?_, ?_, ?_, ?_, ?_⟩
  · intro x x' h
    exact SA_inj k pad (Finset.map_injective _ h)
  · intro y y' h
    exact SB_inj k pad (Finset.map_injective _ h)
  · intro x y π
    simp only [mapEdges, Finset.disjoint_map]
    exact ⟨disj_AB k pad x y, disj_A0 k pad π x, disj_B0 k pad π y⟩
  · intro i j
    exact swap_bound k pad _ α β i j
  · intro π x y
    have eq : mapEdges α β (SA k pad x) ∪ mapEdges α β (SB k pad y) ∪
        mapEdges α β ((S0 k pad).map (Phi k pad π).toEmbedding) =
        mapEdges ((rhoX k pad π).trans α) ((rhoX k pad π).trans β)
          (padGraph pad (baseTarget (4*k)) (raw (inp k x (fun i => y (π i))) (inp k x (fun i => y (π i))))) := by
      rw [map_trans, decomp]
      simp only [mapEdges, Finset.map_union]
    rw [eq]
    have hs : ((rhoX k pad π).trans α) (firstL (4*k) pad) = s := hαs
    have hl : ((rhoX k pad π).trans α) (secondL (4*k) pad) = l := hαl
    have ht : ((rhoX k pad π).trans β) (firstR (4*k) pad) = t := by
      simp only [Equiv.trans_apply, firstR, rhoX_exit]; exact hβt
    have hr : ((rhoX k pad π).trans β) (secondR (4*k) pad) = r := by
      simp only [Equiv.trans_apply, secondR, rhoX_exit]; exact hβr
    have ch := namedChart ((rhoX k pad π).trans α) ((rhoX k pad π).trans β) s l t r hs hl ht hr
      (inp k x (fun i => y (π i)))
    have hL : (3*Layout.dist (4*k)+4)+2*pad = 2*m+1 := by
      unfold Layout.dist levels; omega
    refine ⟨chart_F ch hL, ?_⟩
    have cg := correctName ((rhoX k pad π).trans α) ((rhoX k pad π).trans β) s l t r hs hl ht hr
      1 tr (inp k x (fun i => y (π i)))
    simp only [graphName, OneMemClass.coe_one, rename_one, Prod.snd_one, Equiv.Perm.one_apply,
      ite_true] at cg
    rw [cg]
    change (cntF k x (fun i => y (π i)) k + 1 + 0) % 2 = 0 ↔ _
    omega

end PEqualNP.Outside.L_lib_3172.Build

namespace PEqualNP.Outside.L_lib_3172.Comm
open Finset

def z (b : Bool) : ZMod 2 := if b then 1 else 0

theorem z_xor (p q : Bool) : z (Bool.xor p q) = z p + z q := by
  cases p <;> cases q <;> decide

theorem z_inj {p q : Bool} (h : z p = z q) : p = q := by
  revert h; cases p <;> cases q <;> decide

theorem neg2 : ∀ a : ZMod 2, -a = a := by decide
theorem two0 : ∀ a : ZMod 2, a + a = 0 := by decide

def dz {k : ℕ} (x y : Fin k → Bool) : ZMod 2 := ∑ i, z (x i) * z (y i)

def dot {k : ℕ} (x y : Fin k → Bool) : Bool :=
  decide (((univ.filter (fun i : Fin k => x i = true ∧ y i = true)).card % 2) = 1)

theorem z_dec (c : ℕ) : z (decide (c % 2 = 1)) = (c : ZMod 2) := by
  rw [← ZMod.natCast_mod c 2]
  rcases Nat.mod_two_eq_zero_or_one c with h | h <;> simp [h, z]

theorem z_dot {k : ℕ} (x y : Fin k → Bool) : z (dot x y) = dz x y := by
  unfold dot dz
  rw [z_dec, Finset.natCast_card_filter]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  cases x i <;> cases y i <;> simp [z]

def vec {k : ℕ} (x : Fin k → Bool) : Fin k → ZMod 2 := fun i => z (x i)

theorem vec_inj {k : ℕ} : Function.Injective (@vec k) := by
  intro x x' h
  funext i
  exact z_inj (congrFun h i)

theorem rect {k : ℕ} (S T : Finset (Fin k → Bool))
    (h : ∀ x ∈ S, ∀ x' ∈ S, ∀ y ∈ T, ∀ y' ∈ T, dz x y + dz x y' + dz x' y + dz x' y' = 0) :
    S.card * T.card ≤ 2^k := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · simp
  rcases T.eq_empty_or_nonempty with rfl | ⟨y0, hy0⟩
  · simp
  let B := Matrix.toBilin' (1 : Matrix (Fin k) (Fin k) (ZMod 2))
  have hB : ∀ x y : Fin k → Bool, B (vec x) (vec y) = dz x y := by
    intro x y
    simp only [B, Matrix.toBilin'_apply', Matrix.one_mulVec, dz, vec, dotProduct]
  have hB4 : ∀ x ∈ S, ∀ y ∈ T, B (vec x - vec x0) (vec y - vec y0) = 0 := by
    intro x hx y hy
    have e : B (vec x - vec x0) (vec y - vec y0) =
        B (vec x) (vec y) - B (vec x) (vec y0) - (B (vec x0) (vec y) - B (vec x0) (vec y0)) := by
      rw [LinearMap.map_sub₂, LinearMap.map_sub, LinearMap.map_sub]
    rw [e, hB, hB, hB, hB]
    simp only [sub_eq_add_neg, neg_add, neg2]
    have := h x hx x0 hx0 y hy y0 hy0
    rw [← this]; ring
  have hnd : B.Nondegenerate :=
    Matrix.Nondegenerate.toBilin' (Matrix.nondegenerate_of_det_ne_zero (by simp))
  let GS := S.image (fun x => vec x - vec x0)
  let GT := T.image (fun y => vec y - vec y0)
  let U := Submodule.span (ZMod 2) (GS : Set (Fin k → ZMod 2))
  let Wd := Submodule.span (ZMod 2) (GT : Set (Fin k → ZMod 2))
  have hW : Wd ≤ B.orthogonal U := by
    rw [Submodule.span_le]
    intro w hw
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
    have hU : U ≤ LinearMap.ker (B.flip (vec y - vec y0)) := by
      rw [Submodule.span_le]
      intro u hu
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.flip_apply]
      exact hB4 x hx y hy
    rw [SetLike.mem_coe, LinearMap.BilinForm.mem_orthogonal_iff]
    intro u hu
    have := hU hu
    simpa [LinearMap.mem_ker, LinearMap.flip_apply] using this
  have d1 : Module.finrank (ZMod 2) Wd ≤ k - Module.finrank (ZMod 2) U := by
    have := Submodule.finrank_mono hW
    rw [LinearMap.BilinForm.finrank_orthogonal hnd, Module.finrank_fin_fun] at this
    exact this
  have d2 : Module.finrank (ZMod 2) U ≤ k := by
    have := Submodule.finrank_le U
    rwa [Module.finrank_fin_fun] at this
  have cS : S.card ≤ 2 ^ Module.finrank (ZMod 2) U := by
    have e1 : GS.card = S.card := Finset.card_image_of_injective _ (fun x x' hxx => vec_inj (by
      simpa using hxx))
    have e2 : (GS.subtype (· ∈ U)).card = GS.card := by
      rw [Finset.card_subtype, Finset.filter_true_of_mem]
      intro u hu; exact Submodule.subset_span hu
    have e3 := Finset.card_le_univ (GS.subtype (· ∈ U))
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := U), ZMod.card] at e3
    omega
  have cT : T.card ≤ 2 ^ Module.finrank (ZMod 2) Wd := by
    have e1 : GT.card = T.card := Finset.card_image_of_injective _ (fun y y' hyy => vec_inj (by
      simpa using hyy))
    have e2 : (GT.subtype (· ∈ Wd)).card = GT.card := by
      rw [Finset.card_subtype, Finset.filter_true_of_mem]
      intro u hu; exact Submodule.subset_span hu
    have e3 := Finset.card_le_univ (GT.subtype (· ∈ Wd))
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := Wd), ZMod.card] at e3
    omega
  calc S.card * T.card ≤ 2 ^ Module.finrank (ZMod 2) U * 2 ^ Module.finrank (ZMod 2) Wd :=
        Nat.mul_le_mul cS cT
    _ = 2 ^ (Module.finrank (ZMod 2) U + Module.finrank (ZMod 2) Wd) := (pow_add _ _ _).symm
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)

end PEqualNP.Outside.L_lib_3172.Comm

namespace PEqualNP.Outside.L_lib_3172.Comm
open Finset

def Exact (k a b : ℕ) (M : Equiv.Perm (Fin k) → Prop) : Prop :=
  ∃ (L : (Fin k → Bool) → Fin (2^a)) (R : (Fin k → Bool) → Fin (2^b))
    (A : Equiv.Perm (Fin k) → (Fin k → Bool) → Fin (2^b) → Bool)
    (B : Equiv.Perm (Fin k) → (Fin k → Bool) → Fin (2^a) → Bool),
    ∀ π, M π → ∀ x y, Bool.xor (A π x (R y)) (B π y (L x)) = dot x (fun i => y (π i))

theorem four (a1 a2 b1 b2 : ZMod 2) : (a1+b1)+(a1+b2)+(a2+b1)+(a2+b2) = 0 := by
  revert a1 a2 b1 b2; decide

theorem corner {k a b : ℕ} {L : (Fin k → Bool) → Fin (2^a)} {R : (Fin k → Bool) → Fin (2^b)}
    {A : Equiv.Perm (Fin k) → (Fin k → Bool) → Fin (2^b) → Bool}
    {B : Equiv.Perm (Fin k) → (Fin k → Bool) → Fin (2^a) → Bool} {π : Equiv.Perm (Fin k)}
    (h : ∀ x y, Bool.xor (A π x (R y)) (B π y (L x)) = dot x (fun i => y (π i)))
    {x x' y y' : Fin k → Bool} (hx : L x' = L x) (hy : R y' = R y) :
    dz x (fun i => y (π i)) + dz x (fun i => y' (π i)) + dz x' (fun i => y (π i)) +
      dz x' (fun i => y' (π i)) = 0 := by
  simp only [← z_dot, ← h, z_xor, hx, hy]
  exact four _ _ _ _

def bx {k : ℕ} (x x' : Fin k → Bool) : Fin k → Bool := fun i => Bool.xor (x i) (x' i)

theorem dz_four {k : ℕ} (x x' y y' : Fin k → Bool) :
    dz x y + dz x y' + dz x' y + dz x' y' = dz (bx x x') (bx y y') := by
  simp only [dz, bx, z_xor, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

theorem dz_swap {k : ℕ} (u w : Fin k → Bool) (i j : Fin k) (hij : i ≠ j) :
    dz u w + dz u (fun l => w (Equiv.swap i j l)) = (z (u i) + z (u j)) * (z (w i) + z (w j)) := by
  simp only [dz, ← Finset.sum_add_distrib]
  rw [← Finset.sum_subset (Finset.subset_univ {i, j})]
  · rw [Finset.sum_pair hij]
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring
  · intro l _ hl
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    rw [Equiv.swap_apply_of_ne_of_ne hl.1 hl.2, ← mul_add, two0, mul_zero]

theorem pair_bool : ∀ a b c d e f g h : Bool, a ≠ b → e ≠ f →
    (a ≠ g ∧ c ≠ e) ∨ (a ≠ h ∧ c ≠ f) ∨ (b ≠ g ∧ d ≠ e) ∨ (b ≠ h ∧ d ≠ f) ∨ (g ≠ h ∧ e ≠ f) := by
  intro a b c d e f g h
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> cases h <;> simp

theorem find_pair {k : ℕ} (u w : Fin k → Bool) (p q p' q' : Fin k) (hu : u p ≠ u q)
    (hw : w p' ≠ w q') : ∃ i j, u i ≠ u j ∧ w i ≠ w j := by
  rcases pair_bool (u p) (u q) (w p) (w q) (w p') (w q') (u p') (u q') hu hw with
    h | h | h | h | h
  · exact ⟨p, p', h.1, h.2⟩
  · exact ⟨p, q', h.1, h.2⟩
  · exact ⟨q, p', h.1, h.2⟩
  · exact ⟨q, q', h.1, h.2⟩
  · exact ⟨p', q', h.1, h.2⟩

theorem nc_bool : ∀ a b c d e f g : Bool, d ≠ e → f ≠ g →
    Bool.xor a b = Bool.xor d e → Bool.xor a c = Bool.xor f g → b = c := by decide

theorem nonconst {k : ℕ} (x0 x1 x2 : Fin k → Bool) (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h12 : x1 ≠ x2) :
    (∃ p q, bx x0 x1 p ≠ bx x0 x1 q) ∨ (∃ p q, bx x0 x2 p ≠ bx x0 x2 q) := by
  by_contra hc
  simp only [not_or, not_exists, not_not] at hc
  obtain ⟨c1, c2⟩ := hc
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h01
  obtain ⟨j, hj⟩ := Function.ne_iff.mp h02
  apply h12
  funext p
  exact nc_bool _ _ _ _ _ _ _ hi hj (c1 p i) (c2 p j)

theorem three {k : ℕ} (S : Finset (Fin k → Bool)) (hS : 2 < S.card) :
    ∃ x ∈ S, ∃ x' ∈ S, ∃ p q, bx x x' p ≠ bx x x' q := by
  obtain ⟨x0, x1, x2, h0, h1, h2, h01, h02, h12⟩ := Finset.two_lt_card_iff.mp hS
  rcases nonconst x0 x1 x2 h01 h02 h12 with h | h
  · exact ⟨x0, h0, x1, h1, h⟩
  · exact ⟨x0, h0, x2, h2, h⟩

theorem z_ne : ∀ p q : Bool, p ≠ q → z p + z q = 1 := by decide

theorem key33 {k a b : ℕ} {L : (Fin k → Bool) → Fin (2^a)} {R : (Fin k → Bool) → Fin (2^b)}
    {A : Equiv.Perm (Fin k) → (Fin k → Bool) → Fin (2^b) → Bool}
    {B : Equiv.Perm (Fin k) → (Fin k → Bool) → Fin (2^a) → Bool}
    (h : ∀ π : Equiv.Perm (Fin k), (π = 1 ∨ ∃ i j, π = Equiv.swap i j) →
      ∀ x y, Bool.xor (A π x (R y)) (B π y (L x)) = dot x (fun i => y (π i)))
    (α : Fin (2^a)) (β : Fin (2^b))
    (hS : 2 < (univ.filter (fun x => L x = α)).card)
    (hT : 2 < (univ.filter (fun y => R y = β)).card) : False := by
  obtain ⟨x, hx, x', hx', p, q, hpq⟩ := three _ hS
  obtain ⟨y, hy, y', hy', p', q', hpq'⟩ := three _ hT
  simp only [mem_filter, mem_univ, true_and] at hx hx' hy hy'
  obtain ⟨i, j, hu, hw⟩ := find_pair (bx x x') (bx y y') p q p' q' hpq hpq'
  have hij : i ≠ j := fun e => hu (by rw [e])
  have c1 := corner (h 1 (Or.inl rfl)) (hx'.trans hx.symm) (hy'.trans hy.symm)
  have c2 := corner (h (Equiv.swap i j) (Or.inr ⟨i, j, rfl⟩)) (hx'.trans hx.symm) (hy'.trans hy.symm)
  rw [dz_four] at c1 c2
  have e1 : (fun l => bx y y' l) = bx y y' := rfl
  have s := dz_swap (bx x x') (bx y y') i j hij
  rw [z_ne _ _ hu, z_ne _ _ hw, one_mul] at s
  have c1' : dz (bx x x') (bx y y') = 0 := c1
  have c2' : dz (bx x x') (fun l => bx y y' (Equiv.swap i j l)) = 0 := c2
  rw [c1', c2', add_zero] at s
  exact absurd s (by decide)

theorem card_W (k : ℕ) : (univ : Finset (Fin k → Bool)).card = 2^k := by simp

theorem fiber_sum {k a : ℕ} (L : (Fin k → Bool) → Fin (2^a)) :
    ∑ α : Fin (2^a), (univ.filter (fun x => L x = α)).card = 2^k := by
  rw [← card_W k]
  exact (Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (L x))).symm

theorem lower1 {k a b : ℕ} (M : Equiv.Perm (Fin k) → Prop) (h1 : M 1) (hE : Exact k a b M) :
    k ≤ a + b := by
  obtain ⟨L, R, A, B, h⟩ := hE
  have hr : ∀ α β, (univ.filter (fun x => L x = α)).card * (univ.filter (fun y => R y = β)).card ≤ 2^k := by
    intro α β
    apply rect
    intro x hx x' hx' y hy y' hy'
    simp only [mem_filter, mem_univ, true_and] at hx hx' hy hy'
    have := corner (h 1 h1) (x := x) (x' := x') (y := y) (y' := y') (hx'.trans hx.symm) (hy'.trans hy.symm)
    exact this
  have tot : 2^k * 2^k ≤ 2^a * 2^b * 2^k := by
    have e : 2^k * 2^k = (∑ α : Fin (2^a), (univ.filter (fun x => L x = α)).card) *
        (∑ β : Fin (2^b), (univ.filter (fun y => R y = β)).card) := by rw [fiber_sum L, fiber_sum R]
    rw [e, Finset.sum_mul_sum]
    calc ∑ α : Fin (2^a), ∑ β : Fin (2^b), (univ.filter (fun x => L x = α)).card *
          (univ.filter (fun y => R y = β)).card ≤ ∑ α : Fin (2^a), ∑ β : Fin (2^b), 2^k :=
          Finset.sum_le_sum (fun α _ => Finset.sum_le_sum (fun β _ => hr α β))
      _ = 2^a * 2^b * 2^k := by simp [Finset.sum_const, Finset.card_univ]; ring
  rw [← pow_add, ← pow_add, ← pow_add] at tot
  have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp tot
  omega

theorem lower2 {k a b : ℕ} (hE : Exact k a b (fun π => π = 1 ∨ ∃ i j, π = Equiv.swap i j)) :
    k ≤ a ∨ k ≤ b ∨ (k-1 ≤ a ∧ 1 ≤ b) ∨ (k-1 ≤ b ∧ 1 ≤ a) := by
  have hab := lower1 _ (Or.inl rfl) hE
  obtain ⟨L, R, A, B, h⟩ := hE
  by_cases hS : ∃ α, 2 < (univ.filter (fun x => L x = α)).card
  · obtain ⟨α, hα⟩ := hS
    have hT : ∀ β, (univ.filter (fun y => R y = β)).card ≤ 2 := fun β => by
      by_contra hc; exact key33 h α β hα (by omega)
    have tot : 2^k ≤ 2^b * 2 := by
      calc 2^k = ∑ β : Fin (2^b), (univ.filter (fun y => R y = β)).card := (fiber_sum R).symm
        _ ≤ ∑ β : Fin (2^b), 2 :=
            Finset.sum_le_sum (fun β _ => hT β)
        _ = 2^b * 2 := by simp
    rw [← pow_succ] at tot
    have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp tot
    omega
  · simp only [not_exists, not_lt] at hS
    have tot : 2^k ≤ 2^a * 2 := by
      calc 2^k = ∑ α : Fin (2^a), (univ.filter (fun x => L x = α)).card := (fiber_sum L).symm
        _ ≤ ∑ α : Fin (2^a), 2 :=
            Finset.sum_le_sum (fun α _ => hS α)
        _ = 2^a * 2 := by simp
    rw [← pow_succ] at tot
    have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp tot
    omega

end PEqualNP.Outside.L_lib_3172.Comm

namespace PEqualNP.Outside.L_lib_3172.Comm
open Finset

def Enc (a : ℕ) : (Fin a → Bool) ≃ Fin (2^a) :=
  ((Equiv.refl (Fin a)).arrowCongr finTwoEquiv.symm).trans finFunctionFinEquiv

def preOff {k : ℕ} (o b : ℕ) (x : Fin k → Bool) : Fin b → Bool :=
  fun c => if h : o + c.val < k then x ⟨o + c.val, h⟩ else false

def getOff (k o b : ℕ) (β : Fin (2^b)) (i : Fin k) : Bool :=
  if h : i.val - o < b then (Enc b).symm β ⟨i.val - o, h⟩ else false

theorem getOff_pre {k o b : ℕ} (x : Fin k → Bool) (i : Fin k) (h1 : o ≤ i.val) (h2 : i.val - o < b) :
    getOff k o b (Enc b (preOff o b x)) i = x i := by
  unfold getOff
  rw [dif_pos h2, Equiv.symm_apply_apply]
  unfold preOff
  have h3 : o + (i.val - o) < k := by have := i.isLt; omega
  rw [dif_pos h3]
  congr 1
  apply Fin.ext; simp only; omega

def par {k : ℕ} (y : Fin k → Bool) : Bool := decide ((univ.filter (fun i => y i = true)).card % 2 = 1)

theorem z_par {k : ℕ} (y : Fin k → Bool) : z (par y) = ∑ i, z (y i) := by
  unfold par
  rw [z_dec, Finset.natCast_card_filter]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  cases y i <;> simp [z]

theorem z_and (p q : Bool) : z (p && q) = z p * z q := by cases p <;> cases q <;> decide

theorem zsum {k : ℕ} (P : Fin k → Prop) [DecidablePred P] :
    z (decide ((univ.filter P).card % 2 = 1)) = ∑ i, if P i then (1 : ZMod 2) else 0 := by
  rw [z_dec, Finset.natCast_card_filter]

theorem upper1 {k a b : ℕ} (hab : k ≤ a + b) : Exact k a b (fun π => π = 1) := by
  refine ⟨fun x => Enc a (preOff 0 a x), fun y => Enc b (preOff a b y),
    fun _ x β => decide ((univ.filter (fun i : Fin k => ¬ i.val < a ∧ x i = true ∧ getOff k a b β i = true)).card % 2 = 1),
    fun _ y α => decide ((univ.filter (fun i : Fin k => i.val < a ∧ getOff k 0 a α i = true ∧ y i = true)).card % 2 = 1),
    ?_⟩
  rintro π rfl x y
  apply z_inj
  rw [z_xor, zsum, zsum, z_dot, dz, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Equiv.Perm.one_apply]
  by_cases hi : i.val < a
  · rw [getOff_pre x i (by omega) (by omega)]
    cases x i <;> cases y i <;> simp [z, hi]
  · rw [getOff_pre y i (by omega) (by have := i.isLt; omega)]
    cases x i <;> cases y i <;> simp [z, hi]

theorem upperA {k a b : ℕ} (h : k ≤ a) : Exact k a b (fun _ => True) := by
  refine ⟨fun x => Enc a (preOff 0 a x), fun _ => ⟨0, by positivity⟩,
    fun _ _ _ => false, fun π y α => dot (getOff k 0 a α) (fun i => y (π i)), ?_⟩
  intro π _ x y
  beta_reduce
  have e : getOff k 0 a (Enc a (preOff 0 a x)) = x := by
    funext i; exact getOff_pre x i (by omega) (by have := i.isLt; omega)
  rw [e, Bool.false_xor]

theorem upperB {k a b : ℕ} (h : k ≤ b) : Exact k a b (fun _ => True) := by
  refine ⟨fun _ => ⟨0, by positivity⟩, fun y => Enc b (preOff 0 b y),
    fun π x β => dot x (fun i => getOff k 0 b β (π i)), fun _ _ _ => false, ?_⟩
  intro π _ x y
  beta_reduce
  have e : getOff k 0 b (Enc b (preOff 0 b y)) = y := by
    funext i; exact getOff_pre y i (by omega) (by have := i.isLt; omega)
  rw [e, Bool.xor_false]

def gN (k a : ℕ) (α : Fin (2^a)) (i : Fin k) : Bool := if i.val = 0 then false else getOff k 1 a α i

theorem gN_pre {k a : ℕ} (hk : 0 < k) (h : k - 1 ≤ a) (x : Fin k → Bool) :
    gN k a (Enc a (preOff 1 a (fun i => Bool.xor (x i) (x ⟨0, hk⟩)))) =
      (fun i => Bool.xor (x i) (x ⟨0, hk⟩)) := by
  funext i
  unfold gN
  by_cases hi : i.val = 0
  · rw [if_pos hi]
    have : i = ⟨0, hk⟩ := Fin.ext hi
    rw [this]; simp
  · rw [if_neg hi]
    exact getOff_pre (fun i => Bool.xor (x i) (x ⟨0, hk⟩)) i (by omega) (by have := i.isLt; omega)

def bit0 (b : ℕ) (hb : 1 ≤ b) (v : Bool) : Fin (2^b) := Enc b (fun c => if c.val = 0 then v else false)
def rd0 (b : ℕ) (hb : 1 ≤ b) (β : Fin (2^b)) : Bool := (Enc b).symm β ⟨0, by omega⟩

theorem rd_bit (b : ℕ) (hb : 1 ≤ b) (v : Bool) : rd0 b hb (bit0 b hb v) = v := by
  unfold rd0 bit0; rw [Equiv.symm_apply_apply]; simp

theorem upperC {k a b : ℕ} (hk : 0 < k) (h : k - 1 ≤ a) (hb : 1 ≤ b) : Exact k a b (fun _ => True) := by
  refine ⟨fun x => Enc a (preOff 1 a (fun i => Bool.xor (x i) (x ⟨0, hk⟩))),
    fun y => bit0 b hb (par y),
    fun _ x β => x ⟨0, hk⟩ && rd0 b hb β, fun π y α => dot (gN k a α) (fun i => y (π i)), ?_⟩
  intro π _ x y
  beta_reduce
  rw [rd_bit, gN_pre hk h]
  apply z_inj
  rw [z_xor, z_and, z_dot, z_dot, z_par, dz, dz]
  simp only [z_xor, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Equiv.sum_comp π (fun i => z (y i))]
  have := two0 (z (x ⟨0, hk⟩) * ∑ i, z (y i))
  linear_combination this

theorem upperD {k a b : ℕ} (hk : 0 < k) (h : k - 1 ≤ b) (ha : 1 ≤ a) : Exact k a b (fun _ => True) := by
  refine ⟨fun x => bit0 a ha (par x),
    fun y => Enc b (preOff 1 b (fun i => Bool.xor (y i) (y ⟨0, hk⟩))),
    fun π x β => dot x (fun i => gN k b β (π i)), fun _ y α => y ⟨0, hk⟩ && rd0 a ha α, ?_⟩
  intro π _ x y
  beta_reduce
  rw [rd_bit, gN_pre hk h]
  apply z_inj
  rw [z_xor, z_and, z_dot, z_dot, z_par, dz, dz]
  simp only [z_xor, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  have := two0 (z (y ⟨0, hk⟩) * ∑ i, z (x i))
  linear_combination this

theorem exact_mono {k a b : ℕ} {M M' : Equiv.Perm (Fin k) → Prop} (hM : ∀ π, M' π → M π)
    (h : Exact k a b M) : Exact k a b M' := by
  obtain ⟨L, R, A, B, h⟩ := h
  exact ⟨L, R, A, B, fun π hπ => h π (hM π hπ)⟩

theorem T1 {k a b : ℕ} : Exact k a b (fun π => π = 1) ↔ k ≤ a + b :=
  ⟨lower1 _ rfl, upper1⟩

theorem T2 {k a b : ℕ} (hk : 0 < k) : Exact k a b (fun π => π = 1 ∨ ∃ i j, π = Equiv.swap i j) ↔
    k ≤ a ∨ k ≤ b ∨ (k-1 ≤ a ∧ 1 ≤ b) ∨ (k-1 ≤ b ∧ 1 ≤ a) := by
  refine ⟨lower2, ?_⟩
  rintro (h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact exact_mono (fun _ _ => trivial) (upperA h)
  · exact exact_mono (fun _ _ => trivial) (upperB h)
  · exact exact_mono (fun _ _ => trivial) (upperC hk h1 h2)
  · exact exact_mono (fun _ _ => trivial) (upperD hk h1 h2)

end PEqualNP.Outside.L_lib_3172.Comm

namespace PEqualNP.Outside.L_lib_3172.Final
open Finset

theorem union_c {α : Type} {d : DecidableEq α} [DecidableEq α] (s t : Finset α) :
    @max _ (@Finset.instMax _ d) s t = s ∪ t := by
  obtain rfl : d = (inferInstance : DecidableEq α) := Subsingleton.elim _ _; rfl

theorem sdiff_c {α : Type} {d : DecidableEq α} [DecidableEq α] (s t : Finset α) :
    @SDiff.sdiff _ (@Finset.instSDiff _ d) s t = s \ t := by
  obtain rfl : d = (inferInstance : DecidableEq α) := Subsingleton.elim _ _; rfl

theorem swap_c {α : Type} {d : DecidableEq α} [DecidableEq α] (i j : α) :
    @Equiv.swap _ d i j = Equiv.swap i j := by
  obtain rfl : d = (inferInstance : DecidableEq α) := Subsingleton.elim _ _; rfl

theorem mem_filter_g {α : Type} {p : α → Prop} {d : DecidablePred p} {s : Finset α} {a : α} :
    a ∈ @Finset.filter α p d s ↔ a ∈ s ∧ p a := Finset.mem_filter

theorem cnt_card {k : ℕ} (x y : Fin k → Bool) {d : DecidablePred (fun i : Fin k => x i = true ∧ y i = true)} :
    (@Finset.filter (Fin k) (fun i => x i = true ∧ y i = true) d univ).card = Build.cntF k x y k := by
  rw [Finset.card_filter, Build.cntF, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Build.bitAt, dif_pos i.isLt, Fin.eta]
  by_cases h1 : x i = true <;> by_cases h2 : y i = true <;> simp [h1, h2]

theorem exact_iff {k a b : ℕ} {E' : Type} (X Y : (Fin k → Bool) → Finset E')
    (hX : Function.Injective X) (hY : Function.Injective Y)
    (G : Equiv.Perm (Fin k) → (Fin k → Bool) → (Fin k → Bool) → Prop)
    (hG : ∀ π x y, G π x y ↔ Comm.dot x (fun i => y (π i)) = true) (M : Equiv.Perm (Fin k) → Prop) :
    (∃ (L : Finset E' → Fin (2^a)) (R : Finset E' → Fin (2^b))
      (outL : Equiv.Perm (Fin k) → Finset E' → Fin (2^b) → Bool)
      (outR : Equiv.Perm (Fin k) → Finset E' → Fin (2^a) → Bool),
      ∀ π, M π → ∀ x y, (Bool.xor (outL π (X x) (R (Y y))) (outR π (Y y) (L (X x))) = true ↔
        G π x y)) ↔ Comm.Exact k a b M := by
  constructor
  · rintro ⟨L, R, oL, oR, h⟩
    refine ⟨fun x => L (X x), fun y => R (Y y), fun π x β => oL π (X x) β, fun π y α => oR π (Y y) α, ?_⟩
    intro π hπ x y
    exact Bool.eq_iff_iff.mpr ((h π hπ x y).trans (hG π x y))
  · rintro ⟨L, R, A, B, h⟩
    refine ⟨fun D => L (Function.invFun X D), fun D => R (Function.invFun Y D),
      fun π D β => A π (Function.invFun X D) β, fun π D α => B π (Function.invFun Y D) α, ?_⟩
    intro π hπ x y
    simp only [Function.leftInverse_invFun hX x, Function.leftInverse_invFun hY y]
    rw [h π hπ x y, hG]

end PEqualNP.Outside.L_lib_3172.Final

theorem PEqualNP.Outside.L_lib_3172 : (letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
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
  ∀ k : ℕ, 2 ≤ k → 24*k+16 ≤ n →
    let I := Fin k
    let W := I → Bool
    let dot := fun (x y : W) => decide
      (((Finset.univ.filter (fun i : I => x i = true ∧ y i = true)).card % 2) = 1)
    ∃ (X Y : W → Finset E) (C : Equiv.Perm I → Finset E),
      Function.Injective X ∧ Function.Injective Y ∧
      (∀ x y π, Disjoint (X x) (Y y) ∧ Disjoint (X x) (C π) ∧ Disjoint (Y y) (C π)) ∧
      (∀ i j : I, let D := C (Equiv.swap i j)
                  (D \ C 1).card + (C 1 \ D).card ≤ 64) ∧
      (∀ π x y, let D := X x ∪ Y y ∪ C π
                D ∈ F ∧ (good D ↔ dot x (fun i => y (π i)) = true)) ∧
      ∀ a b : ℕ,
        let exact := fun (menu : Equiv.Perm I → Prop) =>
          ∃ (L : Finset E → Fin (2^a)) (R : Finset E → Fin (2^b))
            (outL : Equiv.Perm I → Finset E → Fin (2^b) → Bool)
            (outR : Equiv.Perm I → Finset E → Fin (2^a) → Bool),
            ∀ π, menu π → ∀ x y,
              (Bool.xor (outL π (X x) (R (Y y))) (outR π (Y y) (L (X x))) = true ↔
                good (X x ∪ Y y ∪ C π))
        (exact (fun π => π = 1) ↔ k ≤ a+b) ∧
        (exact (fun π => π = 1 ∨ ∃ i j, π = Equiv.swap i j) ↔
          k ≤ a ∨ k ≤ b ∨ (k-1 ≤ a ∧ 1 ≤ b) ∨ (k-1 ≤ b ∧ 1 ≤ a))) := by
  intro m
  dsimp only
  intro s l t r hsl htr k hk hn
  obtain ⟨X, Y, C, hX, hY, hD, hS, hM⟩ := PEqualNP.Outside.L_lib_3172.Build.construct m k hn s l t r hsl htr
  have hG : ∀ π x y, (PEqualNP.Outside.L_lib_3172.Layout.Good (X x ∪ Y y ∪ C π) s t ↔
      PEqualNP.Outside.L_lib_3172.Comm.dot x (fun i => y (π i)) = true) := by
    intro π x y
    rw [(hM π x y).2, PEqualNP.Outside.L_lib_3172.Comm.dot, decide_eq_true_iff,
      PEqualNP.Outside.L_lib_3172.Final.cnt_card]
  refine ⟨X, Y, C, hX, hY, hD, ?_, ?_, ?_⟩
  · intro i j
    rw [PEqualNP.Outside.L_lib_3172.Final.swap_c,
      PEqualNP.Outside.L_lib_3172.Final.sdiff_c (C (Equiv.swap i j)) (C 1),
      PEqualNP.Outside.L_lib_3172.Final.sdiff_c (C 1) (C (Equiv.swap i j))]
    exact hS i j
  · intro π x y
    rw [PEqualNP.Outside.L_lib_3172.Final.union_c (X x) (Y y),
      PEqualNP.Outside.L_lib_3172.Final.union_c (X x ∪ Y y) (C π)]
    refine ⟨PEqualNP.Outside.L_lib_3172.Final.mem_filter_g.mpr ⟨Finset.mem_univ _, (hM π x y).1⟩,
      (hM π x y).2.trans ?_⟩
    rw [@decide_eq_true_iff _ (Classical.propDecidable _), PEqualNP.Outside.L_lib_3172.Final.cnt_card]
  · intro a b
    have hm : (fun π : Equiv.Perm (Fin k) => π = 1 ∨ ∃ i j, π = @Equiv.swap _ (fun a b => Classical.propDecidable (a = b)) i j) =
        (fun π => π = 1 ∨ ∃ i j, π = Equiv.swap i j) := by
      funext π
      apply propext
      constructor
      · rintro (h | ⟨i, j, h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨i, j, h.trans (PEqualNP.Outside.L_lib_3172.Final.swap_c i j)⟩
      · rintro (h | ⟨i, j, h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨i, j, h.trans (PEqualNP.Outside.L_lib_3172.Final.swap_c i j).symm⟩
    have hG' : ∀ π x y, ((∃ (c p : Fin 3) (left right : Fin (2*m+1+1) → Fin 3), c ≠ p ∧ left s ≠ p ∧
        right t ≠ p ∧ (∀ i, left i ≠ c ∧ right i ≠ c) ∧
        ∀ e ∈ @max _ (@Finset.instMax _ (fun a b => Classical.propDecidable (a = b)))
          (@max _ (@Finset.instMax _ (fun a b => Classical.propDecidable (a = b))) (X x) (Y y)) (C π),
          left e.1 ≠ right e.2) ↔
        PEqualNP.Outside.L_lib_3172.Comm.dot x (fun i => y (π i)) = true) := by
      intro π x y
      rw [PEqualNP.Outside.L_lib_3172.Final.union_c (X x) (Y y),
        PEqualNP.Outside.L_lib_3172.Final.union_c (X x ∪ Y y) (C π)]
      exact hG π x y
    refine ⟨(PEqualNP.Outside.L_lib_3172.Final.exact_iff X Y hX hY _ hG' _).trans
      PEqualNP.Outside.L_lib_3172.Comm.T1, ?_⟩
    have T2' : PEqualNP.Outside.L_lib_3172.Comm.Exact k a b
        (fun π : Equiv.Perm (Fin k) => π = 1 ∨ ∃ i j, π = @Equiv.swap _ (fun a b => Classical.propDecidable (a = b)) i j) ↔
        (k ≤ a ∨ k ≤ b ∨ (k-1 ≤ a ∧ 1 ≤ b) ∨ (k-1 ≤ b ∧ 1 ≤ a)) := by
      rw [hm]; exact PEqualNP.Outside.L_lib_3172.Comm.T2 (by omega)
    exact (PEqualNP.Outside.L_lib_3172.Final.exact_iff X Y hX hY _ hG' _).trans T2'
