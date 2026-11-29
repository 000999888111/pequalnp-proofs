import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2934_aux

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

section Program

abbrev Input (k : ℕ) := Bool × Finset (Fin k)

def bit {k : ℕ} (S : Finset (Fin k)) (q : ℕ) : Bool :=
  if h : q < k then decide (⟨q,h⟩ ∈ S) else false

def switch {k : ℕ} (x y : Input k) (t : ℕ) (p : Lane) : Lane :=
  if t < 4*k then
    if t % 2 = 0 then select (bit x.2 (t/4)) a p else select (bit y.2 (t/4)) b p
  else if t % 2 = 0 then select x.1 j p else select y.1 j p

def travel {k : ℕ} (x y : Input k) : ℕ → Lane → Lane
  | 0, p => p
  | t+1, p => switch x y t (travel x y t p)

theorem switch_injective {k : ℕ} (x y : Input k) (t : ℕ) :
    Function.Injective (switch x y t) := by
  have ha : Function.Injective a := by decide
  have hb : Function.Injective b := by decide
  have hj : Function.Injective j := by decide
  have pick {f : Lane → Lane} (h : Function.Injective f) (c : Bool) :
      Function.Injective (select c f) := by cases c <;> first | exact h | exact Function.injective_id
  unfold switch
  split <;> split <;> apply pick <;> assumption

theorem travel_bijective {k : ℕ} (x y : Input k) (t : ℕ) :
    Function.Bijective (travel x y t) := by
  apply Finite.injective_iff_bijective.mp
  induction t with
  | zero => exact Function.injective_id
  | succ t ih => exact (switch_injective x y t).comp ih

theorem travel_four {k : ℕ} (x y : Input k) (q : ℕ) (hq : q < k) (p : Lane) :
    travel x y (4*(q+1)) p =
      block (bit x.2 q) (bit y.2 q) (travel x y (4*q) p) := by
  have h0 : 4*q < 4*k := by omega
  have h1 : 4*q+1 < 4*k := by omega
  have h2 : 4*q+2 < 4*k := by omega
  have h3 : 4*q+3 < 4*k := by omega
  have d0 : 4*q/4 = q := by omega
  have d1 : (4*q+1)/4 = q := by omega
  have d2 : (4*q+2)/4 = q := by omega
  have d3 : (4*q+3)/4 = q := by omega
  have m0 : 4*q % 2=0 := by omega
  have m1 : (4*q+1)%2≠0 := by omega
  have m2 : (4*q+2)%2=0 := by omega
  have m3 : (4*q+3)%2≠0 := by omega
  rw [Nat.mul_succ]
  simp only [travel, switch, h0,h1,h2,h3,m0,m1,m2,m3,d0,d1,d2,d3,ite_true,ite_false,block]

def hits {k : ℕ} (x y : Input k) (q : ℕ) : Finset (Fin k) :=
  (x.2 ∩ y.2).filter fun i => i.val < q

theorem hits_succ {k : ℕ} (x y : Input k) (q : ℕ) (hq : q < k) :
    (hits x y (q+1)).card =
      (hits x y q).card + (bit x.2 q && bit y.2 q).toNat := by
  let i : Fin k := ⟨q,hq⟩
  by_cases h : i ∈ x.2 ∩ y.2
  · have eq : hits x y (q+1) = insert i (hits x y q) := by
      ext z
      simp only [hits,Finset.mem_filter,Finset.mem_insert]
      constructor
      · rintro ⟨hz, hq'⟩
        by_cases he : z.val = q
        · exact Or.inl (Fin.ext he)
        · exact Or.inr ⟨hz,by omega⟩
      · rintro (rfl | ⟨hz,hle⟩)
        · exact ⟨h, by dsimp [i]; omega⟩
        · exact ⟨hz,by omega⟩
    have hi : i ∉ hits x y q := by simp [hits,i]
    rw [eq, Finset.card_insert_of_notMem hi]
    rcases Finset.mem_inter.mp h with ⟨ha,hb⟩
    dsimp [i] at ha hb
    simp [bit,hq,ha,hb]
  · have eq : hits x y (q+1) = hits x y q := by
      ext z
      simp only [hits,Finset.mem_filter]
      constructor
      · rintro ⟨hz,hq'⟩
        have ne : z.val ≠ q := fun he => h ((Fin.ext he : z=i) ▸ hz)
        exact ⟨hz,by omega⟩
      · rintro ⟨hz,hle⟩
        exact ⟨hz,by omega⟩
    rw [eq]
    by_cases ha : i ∈ x.2
    · have hb : i ∉ y.2 := fun hb => h (Finset.mem_inter.mpr ⟨ha,hb⟩)
      dsimp [i] at hb
      simp [bit,hq,hb]
    · dsimp [i] at ha
      simp [bit,hq,ha]

theorem travel_blocks {k : ℕ} (x y : Input k) (q : ℕ) (hq : q ≤ k) (p : Lane) :
    travel x y (4*q) p = shift (hits x y q).card p := by
  induction q with
  | zero => simp [travel,hits,shift]
  | succ q ih =>
    have lt : q < k := by omega
    rw [travel_four x y q lt,block_eq,select_eq_shift,ih (by omega),shift_add,hits_succ x y q lt]
    rw [Nat.add_comm]

theorem travel_all {k : ℕ} (x y : Input k) (p : Lane) :
    travel x y (4*k+2) p = shift ((x.2 ∩ y.2).card + x.1.toNat + y.1.toNat) p := by
  have eq : hits x y k = x.2 ∩ y.2 := Finset.filter_true_of_mem fun i _ => i.isLt
  have m0 : (4*k)%2=0 := by omega
  have m1 : (4*k+1)%2≠0 := by omega
  have big : ¬4*k+1 < 4*k := by omega
  simp only [travel,switch,lt_irrefl,big,m0,m1,ite_false,ite_true]
  rw [travel_blocks x y k (by omega),eq,select_eq_shift,select_eq_shift,shift_add,shift_add]
  congr 1
  omega

end Program

end PEqualNP.Outside.L_lib_2934_aux

namespace PEqualNP.Outside.L_lib_2934_aux

abbrev levels (k : ℕ) := 4*k+2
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
  shift ((x.2 ∩ y.2).card + x.1.toNat + y.1.toNat)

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
  simp [gridNode,moved,unrank,travel]

end PEqualNP.Outside.L_lib_2934_aux

namespace PEqualNP.Outside.L_lib_2934_aux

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

def selected {k : ℕ} (which : Bool) (x : Input k) : Finset (Cell k) :=
  (Finset.univ.filter fun z : Fin (levels k) × Lane => decide (z.1.val % 2=0) = which).image (dynamic x x)

def raw {k : ℕ} (x y : Input k) : Finset (Cell k) := fixed k ∪ selected true x ∪ selected false y

def probe {k : ℕ} : Cell k → Option (Fin (levels k) × Lane × Lane)
  | (.wire t p,.wire r q) => if t=r then some (t,p,q) else none
  | _ => none

theorem probe_dynamic {k : ℕ} (x y : Input k) (z : Fin (levels k) × Lane) :
    probe (dynamic x y z) = some (z.1,switch x y z.1.val z.2,z.2) := by simp [dynamic,probe]

theorem probe_fixed {k : ℕ} (u : FixedIndex k) : probe (fixedEdge u) = none := by
  rcases u with p | (⟨t,p⟩ | (b | (u | (t | t))))
  · rfl
  · simp only [fixedEdge,exitPort]
    split
    · simp only [probe,ite_eq_right_iff,reduceCtorEq,imp_false]
      intro eq
      have h := congrArg Fin.val eq
      change t.val = t.val+1 at h
      omega
    · rfl
  · fin_cases b <;> rfl
  · rfl
  · rfl
  · rfl

theorem fixed_disjoint {k : ℕ} (which : Bool) (x : Input k) : Disjoint (fixed k) (selected which x) := by
  rw [Finset.disjoint_left]
  intro e h g
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨z,_,eq⟩ := Finset.mem_image.mp g
  have := congrArg probe eq
  rw [probe_dynamic,probe_fixed] at this
  contradiction

theorem dynamic_source {k : ℕ} (x y : Input k) (z : Fin (levels k) × Lane) :
    dynamic x y z = if z.1.val % 2=0 then dynamic x x z else dynamic y y z := by
  unfold dynamic switch
  by_cases h : z.1.val % 2=0 <;> simp [h]

theorem dyn_mem {k : ℕ} (which : Bool) (x : Input k) (z : Fin (levels k) × Lane)
    (h : decide (z.1.val % 2=0) = which) : dynamic x x z ∈ selected which x :=
  Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)

theorem raw_eq {k : ℕ} (x y : Input k) : raw x y = fixed k ∪ Finset.univ.image (dynamic x y) := by
  ext e
  simp only [raw, selected,Finset.mem_union,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ((h | ⟨z,h,rfl⟩) | ⟨z,h,rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨z, by simp [dynamic_source x y z, of_decide_eq_true h]⟩
    · exact Or.inr ⟨z, by simp [dynamic_source x y z, of_decide_eq_false h]⟩
  · rintro (h | ⟨z,rfl⟩)
    · exact Or.inl (Or.inl h)
    · by_cases hz : z.1.val % 2=0
      · exact Or.inl (Or.inr ⟨z,by simp [hz],by simp [dynamic_source x y z,hz]⟩)
      · exact Or.inr ⟨z,by simp [hz],by simp [dynamic_source x y z,hz]⟩

theorem raw_card_le {k : ℕ} (x y : Input k) : (raw x y).card ≤ 2*(3*dist k+4) := by
  rw [raw_eq]
  have bound := Finset.card_union_le (fixed k) (Finset.univ.image (dynamic x y))
  have left := Finset.card_image_le (s := (Finset.univ : Finset (FixedIndex k))) (f := fixedEdge)
  have right := Finset.card_image_le (s := Finset.univ) (f := dynamic x y)
  change (fixed k).card ≤ _ at left
  simp only [FixedIndex,Lane,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,Finset.card_univ] at left right
  unfold dist at *
  omega

theorem switch_eq_of_selected_eq {k : ℕ} (which : Bool) {x y : Input k} (eq : selected which x = selected which y)
    (t : Fin (levels k)) (p : Lane) (ht : decide (t.val % 2=0)=which) :
    switch x x t.val p = switch y y t.val p := by
  have he := dyn_mem which x (t,p) ht
  rw [eq] at he
  obtain ⟨⟨r,q⟩,_,h⟩ := Finset.mem_image.mp he
  have hp := congrArg probe h
  simp only [probe_dynamic,Option.some.injEq,Prod.mk.injEq] at hp
  obtain ⟨rfl,h,rfl⟩ := hp
  exact h.symm

theorem selected_injective {k : ℕ} (which : Bool) : Function.Injective (selected (k := k) which) := by
  intro x y eq
  have offset (p : Lane) :
      select x.1 j p = select y.1 j p := by
    let t : Fin (levels k) := ⟨if which then 4*k else 4*k+1, by cases which <;> simp [levels]⟩
    have ht : decide (t.val % 2=0)=which := by cases which <;> simp [t] <;> omega
    have e := switch_eq_of_selected_eq which eq t p ht
    have large : ¬t.val < 4*k := by cases which <;> simp [t]
    simpa [switch,large] using e
  have choose (i : Fin k) (p : Lane) :
      select (decide (i ∈ x.2)) (if which then a else b) p =
      select (decide (i ∈ y.2)) (if which then a else b) p := by
    let t : Fin (levels k) := ⟨if which then 4*i.val else 4*i.val+1, by cases which <;> simp [levels] ; omega⟩
    have ht : decide (t.val % 2=0)=which := by cases which <;> simp [t] <;> omega
    have e := switch_eq_of_selected_eq which eq t p ht
    have small : t.val < 4*k := by cases which <;> simp [t] ; omega
    have div : t.val/4 = i.val := by cases which <;> simp [t] ; omega
    cases which <;> simp_all [switch,bit]
  apply Prod.ext
  · have e := offset 0
    cases hx : x.1 <;> cases hy : y.1 <;> simp [hx,hy,select,j] at *
  · ext i
    by_cases hx : i ∈ x.2 <;> by_cases hy : i ∈ y.2
    all_goals try tauto
    all_goals have e := choose i (if which then 1 else 0)
    all_goals cases which <;> simp [hx,hy,select,a,b] at *

end PEqualNP.Outside.L_lib_2934_aux

namespace PEqualNP.Outside.L_lib_2934_aux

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

end PEqualNP.Outside.L_lib_2934_aux

namespace PEqualNP.Outside.L_lib_2934_aux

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
    by_cases par : ((x.2 ∩ y.2).card + x.1.toNat + y.1.toNat)%2=0
    · simp only [startLane,shift,par,ite_true]; exact (touch_fixed x y (.inr (.inr (.inl 2))))
    · simp only [startLane,shift,par,ite_false]; exact (touch_fixed x y (.inr (.inr (.inl 3))))
  · rw [moved_first]
    by_cases par : ((x.2 ∩ y.2).card + x.1.toNat + y.1.toNat)%2=0
    · simp only [startLane,shift,par,ite_true]; exact (touch_fixed x y (.inr (.inr (.inl 3))))
    · simp only [startLane,shift,par,ite_false]; exact (touch_fixed x y (.inr (.inr (.inl 2))))
  · rw [moved_last,tail_left x y _ 0 (by rfl)]
    exact touch_sym (touch_fixed x y (.inr (.inr (.inr (.inl ())))))
  · exact touch_tail x y

end PEqualNP.Outside.L_lib_2934_aux

namespace PEqualNP.Outside.L_lib_2934_aux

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
  by_cases h : ((x.2 ∩ y.2).card + x.1.toNat + y.1.toNat)%2=0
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
      ((x.2 ∩ y.2).card + x.1.toNat + y.1.toNat)%2=0 := by
  rw [← grid_edges]
  by_cases h : ((x.2 ∩ y.2).card + x.1.toNat + y.1.toNat)%2=0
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
      ((x.2 ∩ y.2).card+x.1.toNat+y.1.toNat)%2=0) :=
  ⟨gridPaths x y,grid_edges x y,grid_degree x y,grid_good x y⟩

end PEqualNP.Outside.L_lib_2934_aux

namespace PEqualNP.Outside.L_lib_2934_aux

open Finset

private theorem rowColCount {n : ℕ} (D : Finset (Fin n × Fin n)) (T : Finset (Fin n)) :
    (∑ y ∈ T, (univ.filter (fun x : Fin n => (x,y) ∈ D)).card) =
      ∑ x : Fin n, (T.filter (fun y => (x,y) ∈ D)).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

private theorem allColCount {n : ℕ} (D : Finset (Fin n × Fin n)) :
    (∑ y : Fin n, (univ.filter (fun x : Fin n => (x,y) ∈ D)).card) = D.card := by
  rw [rowColCount]
  simp only [Finset.card_filter]
  rw [← Finset.sum_product _ _ (fun xy => if xy ∈ D then 1 else 0)]
  simp

private theorem dense_fresh_rectangle {n : ℕ} (hn : 1024 ≤ n)
    (D : Finset (Fin n × Fin n)) (hd : n*n ≤ 3*D.card)
    (L R : Finset (Fin n)) (hLR : 8*(L.card+R.card) ≤ n) :
    ∃ u v j k : Fin n, u ≠ v ∧ j ≠ k ∧ u ∉ L ∧ v ∉ L ∧ j ∉ R ∧ k ∉ R ∧
      (u,j) ∈ D ∧ (u,k) ∈ D ∧ (v,j) ∈ D ∧ (v,k) ∈ D := by
  classical
  let bad := (L ×ˢ univ) ∪ (univ ×ˢ R)
  let E := D \ bad
  have hbad : bad.card ≤ n*(L.card+R.card) := by
    dsimp [bad]
    calc
      _ ≤ _ := Finset.card_union_le _ _
      _ = _ := by simp [Nat.mul_add, Nat.mul_comm]
  have hleft : D.card ≤ E.card + n*(L.card+R.card) :=
    (Finset.card_le_card_sdiff_add_card (s:=D) (t:=bad)).trans (Nat.add_le_add_left hbad _)
  let col := fun y : Fin n => (univ.filter (fun x : Fin n => (x,y) ∈ E)).card
  let hot := univ.filter (fun y => n/8 < col y)
  have heq : (∑ y : Fin n, col y) = E.card := allColCount E
  have hcold : (∑ y ∈ univ \ hot, col y) ≤ n*(n/8) := by
    calc
      _ ≤ ∑ _y ∈ univ \ hot, n/8 := Finset.sum_le_sum fun y hy => by
        have := (Finset.mem_sdiff.mp hy).2
        simpa [hot] using this
      _ ≤ _ := by
        simp only [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (by simpa using Finset.card_le_univ (univ \ hot))
  have hsplit := Finset.sum_sdiff (s₁:=hot) (s₂:=univ) (Finset.subset_univ hot) (f:=col)
  have hhot : n*16 < ∑ y ∈ hot, col y := by
    rw [heq] at hsplit
    have h₁ := Nat.mul_le_mul_left n hLR
    have h₂ := Nat.mul_le_mul_left n (Nat.div_mul_le_self n 8)
    have h₃ := Nat.mul_le_mul_left n hn
    nlinarith
  rw [show (∑ y ∈ hot, col y) = _ from rowColCount E hot] at hhot
  obtain ⟨u, hu⟩ : ∃ u : Fin n, 16 ≤ (hot.filter (fun y => (u,y) ∈ E)).card := by
    by_contra! nope
    have hle := Finset.sum_le_sum (s:=univ) (g:=fun (_ : Fin n) => 16) (fun u _ => (nope u).le)
    simp at hle
    omega
  obtain ⟨T, hT, h16⟩ := Finset.exists_subset_card_eq hu
  have hTcol : ∀ y ∈ T, n/8 < col y := by
    intro y hy
    exact (mem_filter.mp (mem_filter.mp (hT hy)).1).2
  have hTedge : ∀ y ∈ T, (u,y) ∈ E := fun _ hy => (mem_filter.mp (hT hy)).2
  have hTsum : 16*(n/8+1) ≤ ∑ y ∈ T, col y := by
    simpa [h16] using (Finset.sum_le_sum (s:=T) (f:=fun _ => n/8+1) (fun y hy => hTcol y hy))
  rw [show (∑ y ∈ T, col y) = _ from rowColCount E T] at hTsum
  let row := fun x : Fin n => (T.filter (fun y => (x,y) ∈ E)).card
  have hurow : row u ≤ 16 := h16 ▸ Finset.card_filter_le _ _
  obtain ⟨v, huv, hv⟩ : ∃ v : Fin n, v ≠ u ∧ 1 < row v := by
    by_contra! nope
    have hle := Finset.sum_le_sum (s:=univ.erase u) (g:=fun (_ : Fin n) => 1) (fun v hv => nope v (Finset.mem_erase.mp hv).1)
    have he := Finset.sum_erase_add univ row (Finset.mem_univ u)
    have hcard := Finset.card_le_univ (univ.erase u)
    simp at hle hcard
    change _ ≤ ∑ x, row x at hTsum
    omega
  obtain ⟨j, hj, k, hk, hjk⟩ := Finset.one_lt_card.mp hv
  obtain ⟨hjT, hvj⟩ := mem_filter.mp hj
  obtain ⟨hkT, hvk⟩ := mem_filter.mp hk
  have clean : ∀ {x y : Fin n}, (x,y) ∈ E → x ∉ L ∧ y ∉ R ∧ (x,y) ∈ D := by
    intro x y h
    simpa [E,bad, and_assoc,and_left_comm,and_comm] using h
  obtain ⟨huL,hjR,huj⟩ := clean (hTedge j hjT)
  obtain ⟨_,hkR,huk⟩ := clean (hTedge k hkT)
  obtain ⟨hvL,_,hvj'⟩ := clean hvj
  exact ⟨u,v,j,k,huv.symm,hjk,huL,hvL,hjR,hkR,huj,huk,hvj',(clean hvk).2.2⟩

private theorem packing_cons {n m : ℕ} {S : Finset (Fin n)}
    {a : Fin 2 → Fin n} {p : Fin m → Fin 2 → Fin n}
    (ha : Function.Injective a) (haS : ∀ i, a i ∉ S)
    (hp : ∀ i x j y, p i x = p j y → i = j ∧ x = y)
    (hfree : ∀ i x, p i x ∉ S ∪ Finset.univ.image a) :
    (∀ i x j y, Fin.cons (α:=fun _ : Fin (m+1) => Fin 2 → Fin n) a p i x = Fin.cons (α:=fun _ : Fin (m+1) => Fin 2 → Fin n) a p j y → i = j ∧ x = y) ∧
    (∀ i x, Fin.cons (α:=fun _ : Fin (m+1) => Fin 2 → Fin n) a p i x ∉ S) := by
  classical
  constructor
  · intro i x j y
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp [ha.eq_iff]
    · intro h
      exact False.elim (hfree j y (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, by simpa using h⟩)))
    · intro h
      exact False.elim (hfree i x (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, Finset.mem_univ _, by simpa using h.symm⟩)))
    · simpa using hp i x j y
  · intro i x
    refine Fin.cases (by simpa using haS x) (fun k => ?_) i
    simpa using (fun h => hfree k x (Finset.mem_union_left _ h) : p k x ∉ S)

private theorem pack_dense_rectangles {n : ℕ} (hn : 1024 ≤ n)
    (m : ℕ) (D : Fin m → Finset (Fin n × Fin n)) (hd : ∀ i, n*n ≤ 3*(D i).card)
    (L R : Finset (Fin n)) (hLR : 8*(4*m + L.card + R.card) ≤ n) :
    ∃ l r : Fin m → Fin 2 → Fin n,
      (∀ i a j b, l i a = l j b → i = j ∧ a = b) ∧
      (∀ i a j b, r i a = r j b → i = j ∧ a = b) ∧
      (∀ i a, l i a ∉ L) ∧ (∀ i a, r i a ∉ R) ∧
      ∀ i a b, (l i a, r i b) ∈ D i := by
  classical
  induction m generalizing L R with
  | zero =>
    exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ m ih =>
    obtain ⟨u,v,j,k,huv,hjk,hu,hv,hj,hk,huj,huk,hvj,hvk⟩ :=
      dense_fresh_rectangle hn (D 0) (hd 0) L R (by omega)
    let a : Fin 2 → Fin n := ![u,v]
    let b : Fin 2 → Fin n := ![j,k]
    have ai : Function.Injective a := by intro x y; fin_cases x <;> fin_cases y <;> simp [a, huv, huv.symm]
    have bi : Function.Injective b := by intro x y; fin_cases x <;> fin_cases y <;> simp [b, hjk, hjk.symm]
    have an : ∀ x, a x ∉ L := by intro x; fin_cases x <;> assumption
    have bn : ∀ x, b x ∉ R := by intro x; fin_cases x <;> assumption
    have ae : ∀ x y, (a x, b y) ∈ D 0 := by intro x y; fin_cases x <;> fin_cases y <;> assumption
    let L' := L ∪ Finset.univ.image a
    let R' := R ∪ Finset.univ.image b
    have lim {S : Finset (Fin n)} (f : Fin 2 → Fin n) : (S ∪ Finset.univ.image f).card ≤ S.card + 2 := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
      simpa using Finset.card_image_le (s:=Finset.univ) (f:=f)
    obtain ⟨l,r,li,ri,ln,rn,edges⟩ :=
      ih (fun i => D i.succ) (fun i => hd i.succ) L' R' (by
        have hl : L'.card ≤ L.card + 2 := lim a
        have hr : R'.card ≤ R.card + 2 := lim b
        omega)
    obtain ⟨lin,lout⟩ := packing_cons ai an li ln
    obtain ⟨rin,rout⟩ := packing_cons bi bn ri rn
    refine ⟨Fin.cons a l, Fin.cons b r, lin, rin, lout, rout, ?_⟩
    intro i x y
    exact Fin.cases (by simpa using ae x y) (fun t => by simpa using edges t x y) i

private theorem spare_wires {n m q : ℕ} (l : Fin m → Fin 2 → Fin n) (L : Finset (Fin n))
    (bound : q + 2*m + L.card ≤ n) :
    ∃ f : Fin q ↪ Fin n, (∀ i, f i ∉ L) ∧ ∀ i j b, f i ≠ l j b := by
  classical
  let used := L ∪ (univ.image fun p : Fin m × Fin 2 => l p.1 p.2)
  have hused : used.card ≤ L.card + m*2 := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
    simpa using (Finset.card_image_le (s:=univ) (f:=fun p : Fin m × Fin 2 => l p.1 p.2))
  have hcard : Fintype.card (Fin q) ≤ Fintype.card ↥(usedᶜ) := by
    simp
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_iff_card_le.mpr hcard
  refine ⟨e.trans (Function.Embedding.subtype _), ?_, ?_⟩
  · intro i hi
    exact (Finset.mem_compl.mp (e i).property) (mem_union_left _ hi)
  · intro i j b hi
    exact (Finset.mem_compl.mp (e i).property) (mem_union_right _ (mem_image.mpr ⟨(j,b),mem_univ _,hi.symm⟩))

private def gridIdx {h : ℕ} (i : Fin h) (a : Fin 4) : Fin (2*h) :=
  ⟨2*i.val+a.val/2, by omega⟩

private def gridSide (a : Fin 4) : Fin 2 := ⟨a.val % 2, by omega⟩

private theorem gridIdx_inj {h : ℕ} {i j : Fin h} {a b : Fin 4}
    (hg : gridIdx i a = gridIdx j b) (hs : gridSide a = gridSide b) : i = j ∧ a = b := by
  have ig := congrArg Fin.val hg
  have iside := congrArg Fin.val hs
  change 2*i.val + a.val/2 = 2*j.val + b.val/2 at ig
  change a.val % 2 = b.val % 2 at iside
  constructor <;> apply Fin.ext <;> omega

private theorem packed_grid {n h q : ℕ} (hn : 1024 ≤ n)
    (D : Fin h → Finset (Fin n × Fin n)) (hd : ∀ i, n*n ≤ 3*(D i).card)
    (s t : Fin n) (bound : 8*(8*h+2) ≤ n) (extra : q+4*h+1 ≤ n) :
    ∃ row col : Fin h → Fin 4 → Fin n, ∃ freeRow freeCol : Fin q ↪ Fin n,
      (∀ i a j b, row i a = row j b → i = j ∧ a = b) ∧
      (∀ i a j b, col i a = col j b → i = j ∧ a = b) ∧
      (∀ i a, row i a ≠ s ∧ col i a ≠ t) ∧
      (∀ e, freeRow e ≠ s ∧ freeCol e ≠ t) ∧
      (∀ e i a, freeRow e ≠ row i a ∧ freeCol e ≠ col i a) ∧
      ∀ i a b, a.val/2 = b.val/2 → (row i a, col i b) ∈ D i := by
  classical
  let grp := fun j : Fin (2*h) => (⟨j.val/2,by omega⟩ : Fin h)
  obtain ⟨l,r,li,ri,ln,rn,edges⟩ := pack_dense_rectangles hn (2*h) (fun j => D (grp j))
    (fun j => hd _) {s} {t} (by simp; omega)
  have spare : q + 2*(2*h) + 1 ≤ n := by omega
  obtain ⟨fl,fls,fln⟩ := spare_wires l {s} (by simpa using spare)
  obtain ⟨fr,frs,frn⟩ := spare_wires r {t} (by simpa using spare)
  refine ⟨fun i a => l (gridIdx i a) (gridSide a), fun i a => r (gridIdx i a) (gridSide a),
    fl, fr, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i a j b eq
    exact (li _ _ _ _ eq).elim (fun p q => gridIdx_inj p q)
  · intro i a j b eq
    exact (ri _ _ _ _ eq).elim (fun p q => gridIdx_inj p q)
  · intro i a
    simpa using And.intro (ln (gridIdx i a) (gridSide a)) (rn (gridIdx i a) (gridSide a))
  · intro e
    simpa using And.intro (fls e) (frs e)
  · intro e i a
    exact ⟨fln e _ _, frn e _ _⟩
  · intro i a b hab
    have hi : grp (gridIdx i a) = i := by
      apply Fin.ext
      change (2*i.val+a.val/2)/2 = i.val
      omega
    have hj : gridIdx i b = gridIdx i a := by
      apply Fin.ext
      change 2*i.val+b.val/2 = 2*i.val+a.val/2
      omega
    change (l (gridIdx i a) (gridSide a),r (gridIdx i b) (gridSide b)) ∈ D i
    rw [hj]
    simpa [hi] using edges (gridIdx i a) (gridSide a) (gridSide b)

private theorem switch_grid {k n : ℕ} (hk : 0 < k) (hn : 1024*k ≤ n)
    (s t : Fin n) (A B : Finset (Fin n × Fin n)) (ha : n*n ≤ 3*A.card) (hb : n*n ≤ 3*B.card) :
    let m := 4*k+2
    let d := 2*m+1
    ∃ row col : Fin m → Fin 4 → Fin n, ∃ fr fc : Fin (d+7) ↪ Fin n,
      (∀ i a j b, row i a = row j b → i = j ∧ a = b) ∧
      (∀ i a j b, col i a = col j b → i = j ∧ a = b) ∧
      (∀ i a, row i a ≠ s ∧ col i a ≠ t) ∧
      (∀ e, fr e ≠ s ∧ fc e ≠ t) ∧
      (∀ e i a, fr e ≠ row i a ∧ fc e ≠ col i a) ∧
      ∀ i a b, (if i.val % 2 = 0 ∨ i.val+1=m then a.val % 2=b.val % 2 else a.val/2=b.val/2) →
        (row i a, col i b) ∈ (if i.val % 2=0 then A else B) := by
  classical
  dsimp only
  let m := 4*k+2
  let q := 2*m+1+7
  let D := fun i : Fin m => if i.val % 2=0 then A else B
  have hd : ∀ i, n*n ≤ 3*(D i).card := by intro i; dsimp [D]; split <;> assumption
  obtain ⟨l,r,fl,fr,li,ri,ln,fn,havoid,hedge⟩ :=
    packed_grid (q:=q) (by omega) D hd s t (by dsimp [m]; omega) (by dsimp [q,m]; omega)
  let sw := fun i : Fin m => if i.val % 2=0 ∨ i.val+1=m then Equiv.swap (1 : Fin 4) 2 else Equiv.refl _
  refine ⟨fun i a => l i (sw i a),fun i a => r i (sw i a),fl,fr,?_,?_,?_,fn,?_,?_⟩
  · intro i a j b h
    obtain ⟨rfl,h'⟩ := li _ _ _ _ h
    exact ⟨rfl,(sw i).injective h'⟩
  · intro i a j b h
    obtain ⟨rfl,h'⟩ := ri _ _ _ _ h
    exact ⟨rfl,(sw i).injective h'⟩
  · exact fun i a => ln i _
  · exact fun e i a => havoid e i _
  · intro i a b h
    apply hedge i (sw i a) (sw i b)
    change (if i.val % 2=0 ∨ i.val+1=m then _ else _) at h
    by_cases hh : i.val % 2=0 ∨ i.val+1=m
    · simp [sw, hh] at h ⊢
      fin_cases a <;> fin_cases b <;> first | decide | contradiction
    · simpa [sw,hh] using h

end PEqualNP.Outside.L_lib_2934_aux

namespace PEqualNP.Outside.L_lib_2934_aux

private def installPort {k : ℕ} : Port k → (Fin (levels k) × Lane) ⊕ Fin (dist k+7)
  | .wire i a => .inl (i,a)
  | .terminal a => .inr ⟨a.val, by omega⟩
  | .cap => .inr ⟨4,by omega⟩
  | .tail i => .inr ⟨5+i.val,by omega⟩

private theorem installPort_inj {k : ℕ} : Function.Injective (installPort (k:=k)) := by
  intro x y eq
  cases x <;> cases y <;>
    simp_all [installPort,Fin.ext_iff] <;> omega

private def installWire {k n : ℕ} (row : Fin (levels k) → Lane → Fin n)
    (free : Fin (dist k+7) ↪ Fin n) : Port k → Fin n :=
  Sum.elim (fun p => row p.1 p.2) free ∘ installPort

private theorem installWire_inj {k n : ℕ} {row : Fin (levels k) → Lane → Fin n}
    {free : Fin (dist k+7) ↪ Fin n}
    (rows : ∀ i a j b, row i a = row j b → i=j ∧ a=b)
    (apart : ∀ e i a, free e ≠ row i a) : Function.Injective (installWire row free) := by
  apply Function.Injective.comp _ installPort_inj
  rintro (⟨i,a⟩ | e) (⟨j,b⟩ | f) eq <;> simp only [Sum.elim_inl,Sum.elim_inr] at eq
  · obtain ⟨rfl,rfl⟩ := rows _ _ _ _ eq
    rfl
  · exact False.elim (apart _ _ _ eq.symm)
  · exact False.elim (apart _ _ _ eq)
  · exact congrArg Sum.inr (free.injective eq)

private theorem anchoredPorts {k n : ℕ} (hk : 0 < k) (hn : 1024*k ≤ n)
    (s t : Fin n) (A B : Finset (Fin n × Fin n)) (ha : n*n ≤ 3*A.card) (hb : n*n ≤ 3*B.card) :
    ∃ left right : Port k ↪ Fin n,
      left (.terminal 0) = s ∧ right (.tail (Fin.last (dist k+1))) = t ∧
      ∀ (i : Fin (levels k)) (a b : Lane),
        (if i.val % 2=0 ∨ i.val+1=levels k then a.val % 2=b.val % 2 else a.val/2=b.val/2) →
        (left (.wire i a), right (.wire i b)) ∈ (if i.val % 2=0 then A else B) := by
  classical
  obtain ⟨row,col,fl,fr,li,ri,lavoid,_,favoid,cell⟩ := switch_grid hk hn s t A B ha hb
  let preL : Port k ↪ Fin n := ⟨installWire row fl, installWire_inj li (fun e i a => (favoid e i a).1)⟩
  let preR : Port k ↪ Fin n := ⟨installWire col fr, installWire_inj ri (fun e i a => (favoid e i a).2)⟩
  let last : Port k := .tail (Fin.last (dist k+1))
  refine ⟨preL.trans (Equiv.swap (preL (.terminal 0)) s).toEmbedding,
    preR.trans (Equiv.swap (preR last) t).toEmbedding, ?_, ?_, ?_⟩
  · simp
  · change Equiv.swap (preR last) t (preR last) = _
    simp
  · intro i a b pair
    have rowAnchor : preL (.wire i a) ≠ preL (.terminal 0) := fun h => by cases preL.injective h
    have colAnchor : preR (.wire i b) ≠ preR last := by
      intro h
      have he : Port.wire i b = Port.tail (Fin.last (dist k+1)) := preR.injective h
      cases he
    have rowS : preL (.wire i a) ≠ s := (lavoid i a).1
    have colT : preR (.wire i b) ≠ t := (lavoid i b).2
    change (Equiv.swap _ s (preL (.wire i a)),Equiv.swap _ t (preR (.wire i b))) ∈ _
    rw [Equiv.swap_apply_of_ne_of_ne rowAnchor rowS,Equiv.swap_apply_of_ne_of_ne colAnchor colT]
    exact cell i a b pair

end PEqualNP.Outside.L_lib_2934_aux

namespace PEqualNP.Outside.L_lib_2934_aux

private theorem mappedGood {V W : Type*} [Nonempty V] (l r : V ↪ W)
    (D : Finset (V × V)) (s t : V) :
    Good (D.map (l.prodMap r)) (l s) (r t) ↔ Good D s t := by
  classical
  constructor
  · rintro ⟨c,p,f,g,cp,hs,ht,havoid,hD⟩
    refine ⟨c,p,f ∘ l,g ∘ r,cp,hs,ht,fun i => ⟨(havoid _).1,(havoid _).2⟩,?_⟩
    exact fun e he => hD _ (Finset.mem_map_of_mem _ he)
  · rintro ⟨c,p,f,g,cp,hs,ht,havoid,hD⟩
    let il := Function.invFun l
    let ir := Function.invFun r
    have hl : Function.LeftInverse il l := Function.leftInverse_invFun l.injective
    have hr : Function.LeftInverse ir r := Function.leftInverse_invFun r.injective
    refine ⟨c,p,f ∘ il,g ∘ ir,cp,by simpa [Function.comp_def,hl s] using hs,
      by simpa [Function.comp_def,hr t] using ht,fun i => ⟨(havoid _).1,(havoid _).2⟩,?_⟩
    intro z hz
    obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hz
    change f (il (l e.1)) ≠ g (ir (r e.2))
    simpa [hl e.1, hr e.2] using hD e he

private theorem mappedDegree {V W : Type*} (l r : V ↪ W) (D : Finset (V × V)) (v : V ⊕ V) :
    Paths.degree (D.map (l.prodMap r)) ((l.sumMap r) v) = Paths.degree D v := by
  classical
  simp only [Paths.degree, Finset.filter_map, Finset.card_map]
  congr 1
  apply Finset.filter_congr
  rintro ⟨a,b⟩ _
  cases v <;> simp [Function.Embedding.prodMap,Function.Embedding.sumMap]

private theorem mappedDegree_off {V W : Type*} (l r : V ↪ W) (D : Finset (V × V)) (z : W ⊕ W)
    (hz : z ∉ Set.range (l.sumMap r)) : Paths.degree (D.map (l.prodMap r)) z = 0 := by
  classical
  simp only [Paths.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro e he
  obtain ⟨hh,h | h⟩ := Finset.mem_filter.mp he <;> obtain ⟨⟨u,v⟩,_,rfl⟩ := Finset.mem_map.mp hh
  · exact hz ⟨.inl u,h⟩
  · exact hz ⟨.inr v,h⟩

private theorem mappedDegrees_eq {V W : Type*} (l r : V ↪ W) {C D : Finset (V × V)}
    (h : ∀ v, Paths.degree C v = Paths.degree D v) :
    Paths.degree (C.map (l.prodMap r)) = Paths.degree (D.map (l.prodMap r)) := by
  funext v
  by_cases hv : v ∈ Set.range (l.sumMap r)
  · obtain ⟨u,rfl⟩ := hv
    exact (mappedDegree l r C u).trans ((h u).trans (mappedDegree l r D u).symm)
  · rw [mappedDegree_off l r C v hv,mappedDegree_off l r D v hv]

private theorem mappedPair {V W : Type*} (l r : V ↪ W) {L : ℕ} (paths : Paths V L) :
    let D := paths.edges.map (l.prodMap r)
    D.card = 2*L ∧ ∃ f : Fin 2 × Fin (L+1) → W ⊕ W, Function.Injective f ∧
      ∀ j (i : Fin L), ∃ e ∈ D, Along (f (j,i.castSucc)) (f (j,i.succ)) e := by
  refine ⟨by simpa using paths.card_edges, (l.sumMap r) ∘ paths.walk,
    (l.sumMap r).injective.comp paths.unique, ?_⟩
  intro j i
  let e := paths.step (j,i)
  refine ⟨(l.prodMap r) e, Finset.mem_map_of_mem _ (paths.step_mem j i), ?_⟩
  obtain ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ := paths.joins j i
  · exact Or.inl ⟨congrArg (l.sumMap r) h₁,congrArg (l.sumMap r) h₂⟩
  · exact Or.inr ⟨congrArg (l.sumMap r) h₁,congrArg (l.sumMap r) h₂⟩

private theorem layerGroup {k : ℕ} (x : Input k) (i : Fin (levels k)) (p : Lane) :
    (if i.val % 2=0 ∨ i.val+1=levels k then (switch x x i.val p).val % 2=p.val % 2
     else (switch x x i.val p).val/2=p.val/2) := by
  have pa : ∀ (w : Bool) (p : Lane), (select w a p).val % 2=p.val % 2 := by decide
  have pb : ∀ (w : Bool) (p : Lane), (select w b p).val/2=p.val/2 := by decide
  have pj : ∀ (w : Bool) (p : Lane), (select w j p).val % 2=p.val % 2 := by decide
  by_cases h : i.val < 4*k
  · have notLast : i.val+1 ≠ levels k := by unfold levels; omega
    by_cases e : i.val % 2=0
    · rw [ite_eq_left (Or.inl e)]
      simpa only [switch, ite_eq_left h, ite_eq_left e] using pa (bit x.2 (i.val/4)) p
    · rw [ite_eq_right (not_or_intro e notLast)]
      simpa only [switch, ite_eq_left h, ite_eq_right e] using pb (bit x.2 (i.val/4)) p
  · have ends : i.val % 2=0 ∨ i.val+1=levels k := by
      have := i.isLt
      unfold levels at *
      omega
    rw [ite_eq_left ends]
    by_cases e : i.val % 2=0 <;> simpa only [switch, ite_eq_right h, ite_eq_left, ite_eq_right, e, not_false_eq_true] using pj x.1 p

private theorem ownerCells {k n : ℕ} (l r : Port k ↪ Fin n) (A B : Finset (Fin n × Fin n))
    (h : ∀ (i : Fin (levels k)) (a b : Lane),
      (if i.val % 2=0 ∨ i.val+1=levels k then a.val % 2=b.val % 2 else a.val/2=b.val/2) →
      (l (.wire i a), r (.wire i b)) ∈ (if i.val % 2=0 then A else B)) (which : Bool) (x : Input k) :
    (selected which x).map (l.prodMap r) ⊆ (if which then A else B) := by
  intro e he
  obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp he
  obtain ⟨⟨i,p⟩,hi,rfl⟩ := Finset.mem_image.mp hd
  have whichEq := (Finset.mem_filter.mp hi).2
  have cell := h i _ _ (layerGroup x i p)
  cases which
  · have hi' : ¬i.val % 2=0 := of_decide_eq_false whichEq
    simpa [hi',dynamic] using cell
  · have hi' : i.val % 2=0 := of_decide_eq_true whichEq
    simpa [hi',dynamic] using cell

private theorem mappedDisjoint {V W : Type*} (e : V ↪ W) {D H : Finset V} (h : Disjoint D H) :
    Disjoint (D.map e) (H.map e) := by
  classical
  apply Finset.disjoint_left.mpr
  intro z hz h'z
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hz
  obtain ⟨i,hi,eq⟩ := Finset.mem_map.mp h'z
  exact (Finset.disjoint_left.mp h hj) (e.injective eq ▸ hi)

end PEqualNP.Outside.L_lib_2934_aux

namespace PEqualNP.Outside.L_lib_2934_aux

private theorem finish2934
    (abstr : ∀ {k : ℕ} (x y : Input k), ∃ paths : Paths (Port k) (3*dist k+4),
      paths.edges = raw x y ∧ (∀ v, Paths.degree (raw x y) v = bankDegree v) ∧
      (Good (raw x y) (.terminal 0) (.tail (Fin.last (dist k+1))) ↔
      ((x.2 ∩ y.2).card+x.1.toNat+y.1.toNat)%2=0)) :
(letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : ℕ,
  let V := Fin n
  let E := V × V
  ∀ s t : V,
  let good := fun D : Finset E =>
    ∃ (c p : Fin 3) (l r : V → Fin 3), c ≠ p ∧ l s ≠ p ∧ r t ≠ p ∧
      (∀ i, l i ≠ c ∧ r i ≠ c) ∧ ∀ e ∈ D, l e.1 ≠ r e.2
  ∀ (k : ℕ) (A B : Finset E), 0 < k → 1024*k ≤ n → Disjoint A B →
    n*n ≤ 3*A.card → n*n ≤ 3*B.card →
    let len := 24*k+19
    let pair := fun D : Finset E =>
      D.card = 2*len ∧ ∃ f : Fin 2 × Fin (len+1) → V ⊕ V, Function.Injective f ∧
        ∀ (j : Fin 2) (i : Fin len), ∃ e ∈ D,
          (f (j,i.castSucc) = Sum.inl e.1 ∧ f (j,i.succ) = Sum.inr e.2) ∨
          (f (j,i.castSucc) = Sum.inr e.2 ∧ f (j,i.succ) = Sum.inl e.1)
    let deg := fun (D : Finset E) (v : V ⊕ V) =>
      (D.filter (fun e => Sum.inl e.1 = v ∨ Sum.inr e.2 = v)).card
    let I := Bool × Finset (Fin k)
    ∃ (H : Finset E) (P Q : I → Finset E) (d : V ⊕ V → ℕ),
      Function.Injective P ∧ Function.Injective Q ∧ d (Sum.inl s) = 1 ∧
      d (Sum.inr t) = 1 ∧ (∀ x, P x ⊆ A ∧ Disjoint H (P x)) ∧
      (∀ y, Q y ⊆ B ∧ Disjoint H (Q y)) ∧
      ∀ x y, let D := H ∪ P x ∪ Q y
             pair D ∧ deg D = d ∧
             (good D ↔ ((x.2 ∩ y.2).card + x.1.toNat + y.1.toNat) % 2 = 0)) := by
  classical
  dsimp only
  intro n s t k A B hk hn _ ha hb
  obtain ⟨l,r,hls,hrt,own⟩ := anchoredPorts hk hn s t A B ha hb
  let f := l.prodMap r
  let o : Input k := (false,∅)
  let d := Paths.degree ((raw o o).map f)
  obtain ⟨_,_,do',_⟩ := abstr o o
  have inj (which : Bool) : Function.Injective (fun x : Input k => (selected which x).map f) :=
    (Finset.map_injective _).comp (selected_injective _)
  letI : Nonempty (Port k) := ⟨.cap⟩
  have dl : d (.inl s) = 1 := by
    change Paths.degree _ _ = 1
    rw [← hls]
    exact (mappedDegree l r (raw o o) (.inl (.terminal 0))).trans ((do' _).trans (by simp [bankDegree]))
  have dr : d (.inr t) = 1 := by
    change Paths.degree _ _ = 1
    rw [← hrt]
    exact (mappedDegree l r (raw o o) (.inr (.tail (Fin.last _)))).trans ((do' _).trans (by simp [bankDegree]))
  refine ⟨(fixed k).map f,fun x => (selected true x).map f, fun x => (selected false x).map f,
    d, inj true, inj false, dl, dr, ?_, ?_, ?_⟩
  · intro x
    exact ⟨ownerCells l r A B own true x, mappedDisjoint f (fixed_disjoint true x)⟩
  · intro y
    exact ⟨ownerCells l r A B own false y, mappedDisjoint f (fixed_disjoint false y)⟩
  · intro x y
    obtain ⟨paths,hpath,hdeg,hgood⟩ := abstr x y
    have hlen : 3*dist k+4 = 24*k+19 := by unfold dist levels; omega
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    have hset : (fixed k).map f ∪ (selected true x).map f ∪ (selected false y).map f =
        (raw x y).map f := by simp only [raw,Finset.map_union]
    dsimp only
    first | rw [hset] | simp only [← Finset.map_union]
    rw [← hlen]
    refine ⟨?_,?_,?_⟩
    · rw [← hpath]
      exact mappedPair l r paths
    · refine Eq.trans ?_ (mappedDegrees_eq l r (fun v => (hdeg v).trans (do' v).symm))
      funext v
      unfold Paths.degree
      apply congrArg Finset.card
      ext e
      simp [f]
    · rw [← hls, ← hrt]
      refine ((mappedGood l r (raw x y) _ _).trans hgood).trans ?_
      have he : (fun a b : Fin k => Classical.propDecidable (a=b)) = instDecidableEqFin k := Subsingleton.elim _ _
      rw [he]

end PEqualNP.Outside.L_lib_2934_aux

theorem PEqualNP.Outside.L_lib_2934 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : ℕ,
  let V := Fin n
  let E := V × V
  ∀ s t : V,
  let good := fun D : Finset E =>
    ∃ (c p : Fin 3) (l r : V → Fin 3), c ≠ p ∧ l s ≠ p ∧ r t ≠ p ∧
      (∀ i, l i ≠ c ∧ r i ≠ c) ∧ ∀ e ∈ D, l e.1 ≠ r e.2
  ∀ (k : ℕ) (A B : Finset E), 0 < k → 1024*k ≤ n → Disjoint A B →
    n*n ≤ 3*A.card → n*n ≤ 3*B.card →
    let len := 24*k+19
    let pair := fun D : Finset E =>
      D.card = 2*len ∧ ∃ f : Fin 2 × Fin (len+1) → V ⊕ V, Function.Injective f ∧
        ∀ (j : Fin 2) (i : Fin len), ∃ e ∈ D,
          (f (j,i.castSucc) = Sum.inl e.1 ∧ f (j,i.succ) = Sum.inr e.2) ∨
          (f (j,i.castSucc) = Sum.inr e.2 ∧ f (j,i.succ) = Sum.inl e.1)
    let deg := fun (D : Finset E) (v : V ⊕ V) =>
      (D.filter (fun e => Sum.inl e.1 = v ∨ Sum.inr e.2 = v)).card
    let I := Bool × Finset (Fin k)
    ∃ (H : Finset E) (P Q : I → Finset E) (d : V ⊕ V → ℕ),
      Function.Injective P ∧ Function.Injective Q ∧ d (Sum.inl s) = 1 ∧
      d (Sum.inr t) = 1 ∧ (∀ x, P x ⊆ A ∧ Disjoint H (P x)) ∧
      (∀ y, Q y ⊆ B ∧ Disjoint H (Q y)) ∧
      ∀ x y, let D := H ∪ P x ∪ Q y
             pair D ∧ deg D = d ∧
             (good D ↔ ((x.2 ∩ y.2).card + x.1.toNat + y.1.toNat) % 2 = 0)) := by
  exact PEqualNP.Outside.L_lib_2934_aux.finish2934 PEqualNP.Outside.L_lib_2934_aux.abstract_graph
