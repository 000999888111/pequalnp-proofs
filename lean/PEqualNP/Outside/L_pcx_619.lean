import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.OfFn
import Mathlib.Tactic

namespace PEqualNP.Outside.L_pcx_619

namespace Moves
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]

def displacement (w : List (V × Bool)) (i : V) : ℤ :=
  (w.map (fun e => if e.1 = i then (if e.2 then (1 : ℤ) else -1) else 0)).sum

lemma append_displacement (u w : List (V × Bool)) (i : V) :
    displacement (u++w) i = displacement u i + displacement w i := by
  simp [displacement]

end Moves

namespace Raise
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]

def height (H x : V → ℤ) (i : V) := H i + 2*x i
def tight (G : SimpleGraph V) (H x : V → ℤ) :=
  ∀ i j, G.Adj i j → |height H x i - height H x j| = 1
def bump (x : V → ℤ) (v i : V) := x i + if i = v then 1 else 0
def remaining (x y : V → ℤ) := ∑ i, (y i-x i).toNat
def route (G : SimpleGraph V) (H : V → ℤ) (x y : V → ℤ) : List V → Prop
  | [] => x = y ∧ tight G H x
  | v::w => tight G H x ∧ route G H (bump x v) y w

lemma legal_mod {G : SimpleGraph V} {H x : V → ℤ} (valid : tight G H x) :
    ∀ i j, G.Adj i j → height H x i % 3 ≠ height H x j % 3 := by
  intro i j adj
  have h := valid i j adj
  rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp h with h | h <;> omega

lemma amount (x y : V → ℤ) (v : V) (less : x v < y v) :
    remaining (bump x v) y + 1 = remaining x y := by
  have counts (i : V) : (y i-bump x v i).toNat + (if i=v then 1 else 0) = (y i-x i).toNat := by
    by_cases eq : i = v
    · subst i; simp [bump]; omega
    · simp [bump,eq]
  calc
    remaining (bump x v) y + 1 =
        ∑ i, ((y i-bump x v i).toNat + (if i=v then 1 else 0)) := by
          simp [remaining,Finset.sum_add_distrib]
    _ = _ := Finset.sum_congr rfl (fun i _ => counts i)

theorem choose_raise (G : SimpleGraph V) (H x y : V → ℤ) (a : tight G H x) (b : tight G H y)
    (le : ∀ i, x i ≤ y i) (ne : x ≠ y) :
    ∃ v, x v < y v ∧ (∀ i, bump x v i ≤ y i) ∧ tight G H (bump x v) := by
  classical
  let S : Set V := {i | x i < y i}
  have nonempty : S.Nonempty := by
    apply Classical.byContradiction
    intro no
    apply ne
    funext i
    have hi := le i
    have hn : ¬ x i < y i := fun h => no ⟨i,h⟩
    omega
  obtain ⟨v,hv,small⟩ := Set.exists_min_image S (height H x) (Set.toFinite _) nonempty
  change x v < y v at hv
  have low (j : V) (edge : G.Adj v j) : height H x j = height H x v + 1 := by
    have e := a v j edge
    have f := b v j edge
    have ex := (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp e
    have fy := (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp f
    have dv : height H x v + 2 ≤ height H y v := by unfold height; omega
    have dj := le j
    by_contra h
    have smaller : height H x j < height H x v := by omega
    have deficient : x j < y j := by unfold height at *; omega
    have hm := small j deficient
    omega
  refine ⟨v,hv,?_,?_⟩
  · intro j
    by_cases eq : j=v
    · subst j; simp [bump]; omega
    · simpa [bump,eq] using le j
  · intro i j edge
    have diff : i ≠ j := G.ne_of_adj edge
    by_cases ei : i=v
    · subst i
      have eq := low j edge
      apply (abs_eq (by decide : (0 : ℤ) ≤ 1)).mpr
      left
      simp [height,bump,Ne.symm diff] at eq ⊢
      omega
    by_cases ej : j=v
    · subst j
      have eq := low i edge.symm
      apply (abs_eq (by decide : (0 : ℤ) ≤ 1)).mpr
      right
      simp [height,bump,ei] at eq ⊢
      omega
    simpa [height,bump,ei,ej] using a i j edge

theorem shortest_raise (G : SimpleGraph V) (H x y : V → ℤ) (a : tight G H x) (b : tight G H y)
    (le : ∀ i, x i ≤ y i) : ∃ w, w.length = remaining x y ∧ route G H x y w := by
  classical
  generalize eq : remaining x y = n
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases same : x=y
    · subst x
      exact ⟨[],by simpa [remaining] using eq, rfl,a⟩
    obtain ⟨v,less,le',valid⟩ := choose_raise G H x y a b le same
    have count := amount x y v less
    have smaller : remaining (bump x v) y < n := by omega
    obtain ⟨w,len,rest⟩ := ih _ smaller _ valid le' rfl
    exact ⟨v::w,by simp only [List.length_cons]; omega,a,rest⟩

end Raise

namespace Physical
open Moves Raise
variable {V : Type} [Fintype V] [DecidableEq V]

def sample (H : V → ℤ) (w : List (V × Bool)) (j : Nat) :=
  height H (displacement (w.take j))

def legal (G : SimpleGraph V) (H : V → ℤ) (w : List (V × Bool)) :=
  ∀ j ≤ w.length, ∀ v z, G.Adj v z → sample H w j v % 3 ≠ sample H w j z % 3

lemma next (H : V → ℤ) (w : List (V × Bool)) (j : Nat) (hj : j < w.length) (i : V) :
    sample H w (j+1) i = sample H w j i +
      (if w[j].1=i then (if w[j].2 then (2 : ℤ) else -2) else 0) := by
  unfold sample height displacement
  rw [List.take_succ_eq_append_getElem hj,List.map_append,List.sum_append]
  by_cases he : w[j].1=i <;> cases h : w[j].2 <;> simp [he,h] <;> omega

lemma prefix_tight (G : SimpleGraph V) (H : V → ℤ) (w : List (V × Bool))
    (initial : ∀ v z, G.Adj v z → |H v-H z|=1) (ok : legal G H w) (j : Nat) (hj : j ≤ w.length) :
    tight G H (displacement (w.take j)) := by
  induction j with
  | zero => simpa [tight,height,displacement] using initial
  | succ j ih =>
    intro v z edge
    have prev := ih (by omega) v z edge
    change |sample H w j v - sample H w j z|=1 at prev
    have d := (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp prev
    have diff := ok (j+1) hj v z edge
    have hlt : j < w.length := by omega
    change |sample H w (j+1) v - sample H w (j+1) z|=1
    rw [next H w j hlt v,next H w j hlt z] at diff ⊢
    have ne : v ≠ z := G.ne_of_adj edge
    apply (abs_eq (by decide : (0 : ℤ) ≤ 1)).mpr
    by_cases ev : w[j].1=v <;> by_cases ez : w[j].1=z <;> cases sign : w[j].2 <;>
      simp [ev,ez,sign] at diff ⊢ <;> omega

end Physical

namespace Trips
open Raise Moves
variable {V : Type} [Fintype V] [DecidableEq V]

def shifted (x : V → ℤ) (w : List (V × Bool)) (i : V) := x i + displacement w i

structure Trip (G : SimpleGraph V) (H x y : V → ℤ) (w : List (V × Bool)) : Prop where
  finish : shifted x w = y
  every : ∀ k, tight G H (shifted x (w.take k))

lemma shift_nil (x : V → ℤ) : shifted x [] = x := by funext i; simp [shifted,displacement]

lemma shift_cons (x : V → ℤ) (v : V) (w : List (V × Bool)) :
    shifted x ((v,true)::w) = shifted (bump x v) w := by
  funext i
  by_cases eq : v=i <;> simp [shifted,displacement,bump,eq,Ne.symm,add_assoc]

theorem from_route (G : SimpleGraph V) (H x y : V → ℤ) (w : List V) (h : route G H x y w) :
    Trip G H x y (w.map (fun v => (v,true))) := by
  induction w generalizing x with
  | nil =>
    exact ⟨(shift_nil _).trans h.1,fun k => by simpa [shift_nil] using h.2⟩
  | cons v w ih =>
    have r := ih (bump x v) h.2
    constructor
    · exact (shift_cons _ _ _).trans r.finish
    · intro k
      cases k with
      | zero => simpa [shift_nil] using h.1
      | succ j =>
        simp only [List.map_cons,List.take_succ_cons,shift_cons]
        exact r.every j

def flip (e : V × Bool) := (e.1,!e.2)

lemma flipped (w : List (V × Bool)) (i : V) : displacement (w.map flip) i = -displacement w i := by
  induction w with
  | nil => simp [displacement]
  | cons e w ih =>
    change (if e.1=i then (if !e.2 then (1 : ℤ) else -1) else 0) + displacement (w.map flip) i =
      -((if e.1=i then (if e.2 then (1 : ℤ) else -1) else 0) + displacement w i)
    rw [ih]
    by_cases h : e.1=i <;> cases v : e.2 <;> simp [h,v] <;> ring

lemma neg_tight (G : SimpleGraph V) (H x : V → ℤ) :
    tight G (fun i => -H i) (fun i => -x i) ↔ tight G H x := by
  have eq (i j : V) : |height (fun i => -H i) (fun i => -x i) i -
        height (fun i => -H i) (fun i => -x i) j| = |height H x i-height H x j| := by
    rw [show height (fun i => -H i) (fun i => -x i) i - height (fun i => -H i) (fun i => -x i) j =
      -(height H x i-height H x j) by unfold height; ring,abs_neg]
  simp only [tight,eq]

theorem flip_trip {G : SimpleGraph V} {H x y : V → ℤ} {w : List (V × Bool)}
    (h : Trip G (fun i => -H i) (fun i => -x i) (fun i => -y i) w) :
    Trip G H x y (w.map flip) := by
  constructor
  · funext i
    have eq := congrFun h.finish i
    change -x i + displacement w i = -y i at eq
    simp only [shifted,flipped]; omega
  · intro k
    apply (neg_tight _ _ _).mp
    have eq : (fun i => -shifted x ((List.map flip w).take k) i) =
        shifted (fun i => -x i) (w.take k) := by
      funext i
      simp only [shifted,← List.map_take,flipped]
      ring
    rw [eq]; exact h.every k

lemma shift_join (x : V → ℤ) (u w : List (V × Bool)) :
    shifted x (u++w) = shifted (shifted x u) w := by
  funext i; simp [shifted,append_displacement,add_assoc]

theorem concatenate {G : SimpleGraph V} {H x y z : V → ℤ} {u w : List (V × Bool)}
    (a : Trip G H x y u) (b : Trip G H y z w) : Trip G H x z (u++w) := by
  constructor
  · rw [shift_join,a.finish,b.finish]
  · intro k
    by_cases early : k ≤ u.length
    · rw [List.take_append_of_le_length early]; exact a.every k
    · rw [List.take_append,List.take_of_length_le (by omega : u.length ≤ k),shift_join,a.finish]
      exact b.every _

end Trips


namespace Clamp
open Finset
variable {V P : Type} [Fintype P] [Nonempty P]

noncomputable def lo (G : SimpleGraph V) (p : P → V) (h : P → ℤ) (v : V) :=
  univ.sup' univ_nonempty (fun i => h i - (G.dist (p i) v : ℤ))
noncomputable def hi (G : SimpleGraph V) (p : P → V) (h : P → ℤ) (v : V) :=
  univ.inf' univ_nonempty (fun i => h i + (G.dist (p i) v : ℤ))
noncomputable def clip (G : SimpleGraph V) (p : P → V) (h : P → ℤ) (Y : V → ℤ) (v : V) :=
  min (hi G p h v) (max (lo G p h v) (Y v))
def fits (G : SimpleGraph V) (p : P → V) (h : P → ℤ) :=
  ∀ i j, |h i - h j| ≤ (G.dist (p i) (p j) : ℤ)
def unit (G : SimpleGraph V) (Y : V → ℤ) :=
  ∀ v z, G.Adj v z → |Y v - Y z| = 1

lemma low_le (G : SimpleGraph V) (p : P → V) (h : P → ℤ) (v : V) (i : P) :
    h i - (G.dist (p i) v : ℤ) ≤ lo G p h v :=
  le_sup' (fun j => h j - (G.dist (p j) v : ℤ)) (mem_univ i)

lemma le_high (G : SimpleGraph V) (p : P → V) (h : P → ℤ) (v : V) (i : P) :
    hi G p h v ≤ h i + (G.dist (p i) v : ℤ) :=
  inf'_le _ (mem_univ i)

lemma intervals (G : SimpleGraph V) (conn : G.Connected) (p : P → V) (h : P → ℤ)
    (ok : fits G p h) (v : V) : lo G p h v ≤ hi G p h v := by
  apply sup'_le
  intro i _
  apply le_inf'
  intro j _
  have tri : G.dist (p i) (p j) ≤ G.dist (p i) v + G.dist v (p j) := conn.dist_triangle
  rw [show G.dist v (p j) = G.dist (p j) v from G.dist_comm] at tri
  have le := (abs_le.mp (ok i j)).2
  omega

lemma at_port (G : SimpleGraph V) (conn : G.Connected) (p : P → V) (h : P → ℤ)
    (ok : fits G p h) (Y : V → ℤ) (i : P) : clip G p h Y (p i) = h i := by
  have a := low_le G p h (p i) i
  have b := le_high G p h (p i) i
  have c := intervals G conn p h ok (p i)
  simp only [SimpleGraph.dist_self,Nat.cast_zero,sub_zero,add_zero] at a b
  unfold clip
  omega

lemma walk_info {G : SimpleGraph V} {Y : V → ℤ} (good : unit G Y) {v z : V}
    (w : G.Walk v z) : |Y v-Y z| ≤ (w.length : ℤ) ∧ (Y v-Y z-w.length)%2=0 := by
  induction w with
  | nil => simp
  | cons e w ih =>
    have d := (abs_eq (by decide : (0:ℤ)≤1)).mp (good _ _ e)
    simp only [SimpleGraph.Walk.length_cons,Nat.cast_add,Nat.cast_one]
    rcases ih with ⟨a,b⟩
    rw [abs_le] at a ⊢ <;> omega

lemma dist_info {G : SimpleGraph V} (conn : G.Connected) {Y : V → ℤ} (good : unit G Y)
    (v z : V) : |Y v-Y z| ≤ (G.dist v z : ℤ) ∧ (Y v-Y z-G.dist v z)%2=0 := by
  obtain ⟨w,len⟩ := conn.exists_walk_length_eq_dist v z
  simpa only [len] using walk_info good w

lemma inside {G : SimpleGraph V} (conn : G.Connected) {Y : V → ℤ} (good : unit G Y)
    (p : P → V) (v : V) : lo G p (Y ∘ p) v ≤ Y v ∧ Y v ≤ hi G p (Y ∘ p) v := by
  constructor
  · apply sup'_le
    intro i _
    have a := (abs_le.mp (dist_info conn good (p i) v).1).2
    change Y (p i) - _ ≤ _
    omega
  · apply le_inf'
    intro i _
    have a := (abs_le.mp (dist_info conn good (p i) v).1).1
    change _ ≤ Y (p i) + _
    omega

lemma local_dist {G : SimpleGraph V} (conn : G.Connected) {v z : V} (e : G.Adj v z)
    (s : V) : (G.dist s v : ℤ) ≤ G.dist s z + 1 := by
  have tri : G.dist s v ≤ G.dist s z + G.dist z v := conn.dist_triangle
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr e.symm] at tri
  omega

lemma envelopes_le {G : SimpleGraph V} (conn : G.Connected) (p : P → V) (h : P → ℤ)
    {v z : V} (e : G.Adj v z) :
    lo G p h v ≤ lo G p h z + 1 ∧ hi G p h v ≤ hi G p h z + 1 := by
  constructor
  · apply sup'_le
    intro i _
    have a := local_dist conn e.symm (p i)
    have b := low_le G p h z i
    omega
  · obtain ⟨i,_,eq⟩ := exists_mem_eq_inf' (s := univ) univ_nonempty
      (fun i => h i + (G.dist (p i) z : ℤ))
    change hi G p h v ≤ univ.inf' _ _ + 1
    rw [eq]
    have a := local_dist conn e (p i)
    have b := le_high G p h v i
    omega

lemma clip_unit {G : SimpleGraph V} (conn : G.Connected) (p : P → V) {H Y : V → ℤ}
    (initial : unit G H) (good : unit G Y) (h : P → ℤ)
    (hp : ∀ i, h i % 2 = H (p i) % 2) (yp : ∀ v, Y v % 2 = H v % 2) :
    unit G (clip G p h Y) ∧ ∀ v, clip G p h Y v % 2 = H v % 2 := by
  have par (v : V) : clip G p h Y v % 2 = H v % 2 := by
    obtain ⟨i,_,a⟩ := exists_mem_eq_sup' (s := univ) univ_nonempty
      (fun i => h i - (G.dist (p i) v : ℤ))
    obtain ⟨j,_,b⟩ := exists_mem_eq_inf' (s := univ) univ_nonempty
      (fun i => h i + (G.dist (p i) v : ℤ))
    have pa := (dist_info conn initial (p i) v).2
    have pb := (dist_info conn initial (p j) v).2
    have pi := hp i
    have pj := hp j
    have pv := yp v
    unfold clip lo hi
    rw [a,b]
    simp only [min_def,max_def]
    split_ifs <;> omega
  refine ⟨?_,par⟩
  intro v z e
  obtain ⟨l,u⟩ := envelopes_le conn p h e
  obtain ⟨l',u'⟩ := envelopes_le conn p h e.symm
  have y := abs_le.mp (le_of_eq (good v z e))
  have d := (abs_eq (by decide : (0:ℤ)≤1)).mp (initial v z e)
  have pv := par v
  have pz := par z
  have bound : |clip G p h Y v - clip G p h Y z| ≤ 1 := by
    unfold clip
    rw [abs_le]
    omega
  rw [abs_le] at bound
  apply (abs_eq (by decide : (0:ℤ)≤1)).mpr
  omega

end Clamp

namespace Trace
open Moves Clamp Finset
variable {n k : Nat}
abbrev Ports (k : Nat) := Fin (k+1)

def lookup (p : Ports k → Fin n) (v : Fin n) := (List.finRange (k+1)).find? (fun i => p i == v)
def tag (p : Ports k → Fin n) (e : Fin n × Bool) := (lookup p e.1).map (fun i => (i,e.2))
def project (p : Ports k → Fin n) (u : List (Fin n × Bool)) := u.filterMap (tag p)

lemma lookup_spec (p : Ports k → Fin n) (inj : Function.Injective p) (i : Ports k) (v : Fin n) :
    lookup p v = some i ↔ p i = v := by
  constructor
  · intro eq
    simpa only [beq_iff_eq] using List.find?_some eq
  · rintro rfl
    cases eq : lookup p (p i) with
    | none =>
      have no := List.find?_eq_none.mp eq i (List.mem_finRange i)
      simp at no
    | some j =>
      have h : p j = p i := by simpa only [beq_iff_eq] using List.find?_some eq
      rw [inj h]

lemma recorded (p : Ports k → Fin n) (inj : Function.Injective p)
    (u : List (Fin n × Bool)) (i : Ports k) :
    displacement (project p u) i = displacement u (p i) := by
  induction u with
  | nil => rfl
  | cons e u ih =>
    obtain ⟨v,b⟩ := e
    cases eq : lookup p v with
    | none =>
      have ne : v ≠ p i := fun h => by have := (lookup_spec p inj i v).2 h.symm; simp_all
      simpa [project,tag,eq,displacement,ne] using ih
    | some j =>
      have hj := (lookup_spec p inj j v).1 eq
      have test : j=i ↔ v=p i := by rw [← hj]; exact inj.eq_iff.symm
      simpa [project,tag,eq,displacement,test] using ih

lemma project_append (p : Ports k → Fin n) (u v : List (Fin n × Bool)) :
    project p (u++v) = project p u ++ project p v := by simp [project]

lemma projected_prefix (p : Ports k → Fin n) (u : List (Fin n × Bool)) (r : Nat) :
    (project p u).take (project p (u.take r)).length = project p (u.take r) := by
  conv_lhs => rw [← List.take_append_drop r u,project_append]
  simp

def portsAt (H : Fin n → ℤ) (p : Ports k → Fin n) (w : List (Ports k × Bool)) (t : Nat)
    (i : Ports k) := H (p i) + 2 * displacement (w.take t) i

noncomputable def profile (G : SimpleGraph (Fin n)) (H : Fin n → ℤ) (p : Ports k → Fin n)
    (w : List (Ports k × Bool)) (t : Nat) (v : Fin n) :=
  (List.range t).foldl (fun a j => min (hi G p (portsAt H p w (j+1)) v)
    (max (lo G p (portsAt H p w (j+1)) v) a)) (H v)

lemma profile_succ (G : SimpleGraph (Fin n)) (H : Fin n → ℤ) (p : Ports k → Fin n)
    (w : List (Ports k × Bool)) (t : Nat) :
    profile G H p w (t+1) = clip G p (portsAt H p w (t+1)) (profile G H p w t) := by
  funext v
  simp [profile,clip,List.range_succ]

def norm (X Y : Fin n → ℤ) := ∑ v, (X v-Y v).natAbs

lemma list_norm (X Y : Fin n → ℤ) :
    ((List.finRange n).map (fun v => (X v-Y v).natAbs)).sum = norm X Y := by
  rw [← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  rfl

noncomputable def variation (G : SimpleGraph (Fin n)) (H : Fin n → ℤ) (p : Ports k → Fin n)
    (w : List (Ports k × Bool)) (t : Nat) :=
  ((List.range t).map (fun j => norm (profile G H p w (j+1)) (profile G H p w j))).sum

lemma var_succ (G : SimpleGraph (Fin n)) (H : Fin n → ℤ) (p : Ports k → Fin n)
    (w : List (Ports k × Bool)) (t : Nat) :
    variation G H p w (t+1) = variation G H p w t +
      norm (profile G H p w (t+1)) (profile G H p w t) := by
  simp [variation,List.range_succ]

lemma clamp_cost (G : SimpleGraph (Fin n)) (p : Ports k → Fin n) (h : Ports k → ℤ)
    (X Y : Fin n → ℤ) (a : ∀ v, lo G p h v ≤ X v ∧ X v ≤ hi G p h v) :
    norm (clip G p h Y) Y + norm X (clip G p h Y) = norm X Y := by
  unfold norm
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  have bounds := a v
  unfold clip
  omega

lemma changed_norm (X Y Z : Fin n → ℤ) (v : Fin n)
    (jump : (X v-Y v).natAbs=2) (others : ∀ j, j≠v → X j=Y j) :
    norm X Z ≤ norm Y Z + 2 := by
  calc
    _ ≤ ∑ j, ((Y j-Z j).natAbs + (if j=v then 2 else 0)) := by
      apply Finset.sum_le_sum
      intro j _
      by_cases eq : j=v
      · subst j; simp; omega
      · simp [eq,others _ eq]
    _ = _ := by simp [norm,Finset.sum_add_distrib]

lemma ports_sample (G : SimpleGraph (Fin n)) (H : Fin n → ℤ) (p : Ports k → Fin n)
    (w : List (Ports k × Bool)) (initial : unit G H) (conn : G.Connected) (t : Nat)
    (ok : fits G p (portsAt H p w t)) :
    profile G H p w t ∘ p = portsAt H p w t := by
  funext i
  cases t with
  | zero => simp [profile,portsAt,displacement]
  | succ j => rw [Function.comp_apply,profile_succ]; exact at_port G conn p _ ok _ i

lemma profile_unit (G : SimpleGraph (Fin n)) (H : Fin n → ℤ) (p : Ports k → Fin n)
    (w : List (Ports k × Bool)) (initial : unit G H) (conn : G.Connected) (t : Nat) :
    unit G (profile G H p w t) ∧ ∀ v, profile G H p w t v % 2 = H v % 2 := by
  induction t with
  | zero => exact ⟨initial,fun _ => rfl⟩
  | succ t ih =>
    rw [profile_succ]
    apply clip_unit conn p initial ih.1 _ _ ih.2
    intro i
    unfold portsAt
    omega

end Trace

namespace Trace
open Moves Clamp Physical Finset
variable {n k : Nat}

theorem lower_bound (G : SimpleGraph (Fin n)) (H : Fin n → ℤ) (p : Ports k → Fin n)
    (conn : G.Connected) (inj : Function.Injective p) (initial : unit G H)
    (u : List (Fin n × Bool)) (ok : legal G H u) :
    let w := project p u
    (∀ t ≤ w.length, fits G p (portsAt H p w t)) ∧ variation G H p w w.length ≤ 2*u.length := by
  let w := project p u
  let q := fun r => (project p (u.take r)).length
  let X := sample H u
  let Y := profile G H p w
  let C := variation G H p w
  have portEq (r : Nat) : portsAt H p w (q r) = X r ∘ p := by
    funext i
    unfold portsAt
    rw [show w.take (q r) = project p (u.take r) from projected_prefix p u r,recorded p inj]
    rfl
  have valid (r : Nat) (hr : r ≤ u.length) : unit G (X r) := prefix_tight G H u initial ok r hr
  have fit (r : Nat) (hr : r ≤ u.length) : fits G p (portsAt H p w (q r)) := by
    rw [portEq]
    exact fun i j => (dist_info conn (valid r hr) (p i) (p j)).1
  have inv (r : Nat) (hr : r ≤ u.length) :
      (∀ t ≤ q r, fits G p (portsAt H p w t)) ∧ C (q r) + norm (X r) (Y (q r)) ≤ 2*r := by
    induction r with
    | zero =>
      have q0 : q 0=0 := rfl
      refine ⟨fun t ht => ?_,?_⟩
      · have eq : t=q 0 := by omega
        rw [eq]; exact fit 0 hr
      · simp [q0,C,variation,norm,X,Y,profile,sample,Raise.height,displacement]
    | succ r ih =>
      have lt : r<u.length := by omega
      obtain ⟨oldfit,oldcost⟩ := ih (by omega)
      have small : q (r+1)=q r ∨ q (r+1)=q r+1 := by
        unfold q
        rw [List.take_succ_eq_append_getElem lt,project_append]
        cases h : tag p u[r] <;> simp [project,h]
      have step : norm (X (r+1)) (Y (q r)) ≤ norm (X r) (Y (q r)) + 2 := by
        apply changed_norm _ _ _ u[r].1
        · change (sample H u (r+1) _ - sample H u r _).natAbs=2
          rw [next H u r lt]
          cases h : u[r].2 <;> simp [h] <;> omega
        · intro j hj
          change sample H u (r+1) j = sample H u r j
          rw [next H u r lt]
          simp [Ne.symm hj]
      refine ⟨fun t ht => ?_,?_⟩
      · by_cases eq : t=q (r+1)
        · rw [eq]; exact fit (r+1) hr
        · exact oldfit t (by omega)
      · rcases small with same | inc
        · rw [same]; omega
        · have a (v : Fin n) := inside conn (valid (r+1) hr) p v
          have price := clamp_cost G p (portsAt H p w (q (r+1))) (X (r+1)) (Y (q r))
            (by rw [portEq]; exact a)
          rw [inc] at price ⊢
          change norm (clip G p _ _) _ + norm _ (clip G p _ _) = _ at price
          rw [← profile_succ] at price
          change norm (Y (q r+1)) (Y (q r)) + norm (X (r+1)) (Y (q r+1)) = _ at price
          have ds : C (q r+1) = C (q r) + norm (Y (q r+1)) (Y (q r)) := var_succ _ _ _ _ _
          omega
  have final := inv u.length (Nat.le_refl _)
  have last : q u.length = w.length := by simp [q,w]
  rw [last] at final
  exact ⟨final.1,by change C w.length ≤ _; omega⟩

end Trace

namespace Trace
open Moves Clamp Raise Trips Finset
variable {n k : Nat}

lemma up_count (vertices : List (Fin n)) (v : Fin n) :
    displacement (vertices.map (fun j => (j,true))) v = (vertices.count v : ℤ) := by
  induction vertices with
  | nil => rfl
  | cons i vs ih =>
    simp only [List.map_cons,List.count_cons,Nat.cast_add]
    change (if i=v then (1:ℤ) else 0) + displacement _ _ = _
    rw [ih]
    by_cases h : i=v <;> simp [h,beq_iff_eq] <;> omega

theorem ascent (G : SimpleGraph (Fin n)) (H x y : Fin n → ℤ)
    (a : tight G H x) (b : tight G H y) (le : ∀ v, x v ≤ y v) :
    ∃ vs : List (Fin n), Trip G H x y (vs.map (fun v => (v,true))) ∧
      vs.length=remaining x y ∧ ∀ v, (vs.count v : ℤ)=y v-x v := by
  obtain ⟨vs,len,route⟩ := shortest_raise G H x y a b le
  have trip := from_route G H x y vs route
  refine ⟨vs,trip,len,fun v => ?_⟩
  have h := congrFun trip.finish v
  change x v + displacement _ v = y v at h
  rw [up_count] at h
  omega

lemma projected_list (p : Ports k → Fin n) (b : Bool) (vs : List (Fin n)) :
    project p (vs.map (fun v => (v,b))) = (vs.filterMap (lookup p)).map (fun i => (i,b)) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    cases eq : lookup p v <;> simpa [project,tag,eq] using ih

lemma lookup_count (p : Ports k → Fin n) (inj : Function.Injective p) (vs : List (Fin n))
    (i : Ports k) : (vs.filterMap (lookup p)).count i = vs.count (p i) := by
  rw [List.count_filterMap,List.count_eq_countP]
  apply congrArg (fun f => vs.countP f)
  funext v
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,lookup_spec p inj]
  exact eq_comm

lemma one_record (p : Ports k → Fin n) (inj : Function.Injective p) (vs : List (Fin n))
    (i : Ports k) (b : Bool) (cnt : ∀ j, vs.count (p j) = if j=i then 1 else 0) :
    project p (vs.map (fun v => (v,b))) = [(i,b)] := by
  let l := vs.filterMap (lookup p)
  have c (j : Ports k) : l.count j = if j=i then 1 else 0 := (lookup_count p inj vs j).trans (cnt j)
  have all : ∀ j∈l, i=j := by
    intro j hj
    by_contra ne
    have z := c j
    simp [Ne.symm ne] at z
    exact (List.count_pos_iff.mpr hj).ne' z
  have len := (List.count_eq_length.mpr all)
  have one : l.count i=1 := by simpa using c i
  have eq := List.replicate_count_eq_of_count_eq_length len
  rw [one] at eq
  rw [projected_list,show vs.filterMap (lookup p) = [i] from eq.symm]
  rfl

theorem phase (G : SimpleGraph (Fin n)) (H x y : Fin n → ℤ) (p : Ports k → Fin n)
    (inj : Function.Injective p) (a : tight G H x) (b : tight G H y)
    (i : Ports k) (s : Bool)
    (mon : ∀ v, if s then x v ≤ y v else y v ≤ x v)
    (delta : ∀ j, y (p j)-x (p j) = if j=i then (if s then 1 else -1) else 0) :
    ∃ u, Trip G H x y u ∧ project p u = [(i,s)] ∧
      2*u.length = norm (height H y) (height H x) := by
  cases s with
  | true =>
    obtain ⟨vs,trip,len,cnt⟩ := ascent G H x y a b mon
    refine ⟨_,trip,one_record p inj vs i true (fun j => ?_),?_⟩
    · have h := cnt (p j)
      have d := delta j
      by_cases eq : j=i <;> simp [eq] at h d ⊢ <;> omega
    · simp only [List.length_map,len,remaining,norm,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      have z := mon v
      simp only [Bool.true_eq,if_true] at z
      unfold height
      omega
  | false =>
    obtain ⟨vs,trip,len,cnt⟩ := ascent G (fun v => -H v) (fun v => -x v) (fun v => -y v)
      ((neg_tight _ _ _).mpr a) ((neg_tight _ _ _).mpr b) (fun v => neg_le_neg (mon v))
    have tr := flip_trip trip
    have eq : ((vs.map (fun v => (v,true))).map Trips.flip) = vs.map (fun v => (v,false)) := by
      simp [List.map_map,Function.comp_def,Trips.flip]
    rw [eq] at tr
    refine ⟨_,tr,one_record p inj vs i false (fun j => ?_),?_⟩
    · have h := cnt (p j)
      have d := delta j
      by_cases e : j=i <;> simp [e] at h d ⊢ <;> omega
    · simp only [List.length_map,len,remaining,norm,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      have z := mon v
      simp only [Bool.false_eq_true,if_false] at z
      unfold height
      omega

end Trace

namespace Trace
open Clamp Moves Raise Trips Physical Finset
variable {n k : Nat}

theorem construct (G : SimpleGraph (Fin n)) (H : Fin n → ℤ) (p : Ports k → Fin n)
    (conn : G.Connected) (inj : Function.Injective p) (initial : unit G H)
    (w : List (Ports k × Bool)) (ok : ∀ t ≤ w.length, fits G p (portsAt H p w t)) :
    ∃ u, project p u = w ∧ legal G H u ∧ 2*u.length = variation G H p w w.length := by
  let Y := profile G H p w
  let h := portsAt H p w
  let x := fun t v => (Y t v-H v)/2
  have yh (t : Nat) : height H (x t) = Y t := by
    funext v
    have par := (profile_unit G H p w initial conn t).2 v
    change Y t v % 2 = H v % 2 at par
    change H v + 2*((Y t v-H v)/2) = Y t v
    omega
  have tightX (t : Nat) : tight G H (x t) := by
    intro v z e
    rw [yh]
    exact (profile_unit G H p w initial conn t).1 v z e
  have hp (t : Nat) (ht : t ≤ w.length) (i : Ports k) : Y t (p i) = h t i :=
    congrFun (ports_sample G H p w initial conn t (ok t ht)) i
  have start : x 0 = fun _ => 0 := by
    funext v
    change (H v - H v)/2=0
    simp
  have build (t : Nat) (ht : t ≤ w.length) :
      ∃ u, Trip G H (fun _ => 0) (x t) u ∧ project p u = w.take t ∧
        2*u.length=variation G H p w t := by
    induction t with
    | zero =>
      refine ⟨[],⟨?_,?_⟩,rfl,rfl⟩
      · rw [start,shift_nil]
      · intro j; simpa [shift_nil,tight,height,unit] using initial
    | succ t ih =>
      have lt : t<w.length := by omega
      obtain ⟨u,trip,pr,cost⟩ := ih (by omega)
      let e := w[t]
      have dp (i : Ports k) : h (t+1) i = h t i + (if e.1=i then (if e.2 then 2 else -2) else 0) :=
        next (H ∘ p) w t lt i
      have old (v : Fin n) (i : Ports k) :
          h t i - G.dist (p i) v ≤ Y t v ∧ Y t v ≤ h t i + G.dist (p i) v := by
        have a := abs_le.mp (dist_info conn (profile_unit G H p w initial conn t).1 (p i) v).1
        rw [← hp t (by omega) i]
        change -(G.dist (p i) v : ℤ) ≤ Y t (p i)-Y t v ∧
          Y t (p i)-Y t v ≤ (G.dist (p i) v : ℤ) at a
        omega
      have dir (v : Fin n) : if e.2 then x t v ≤ x (t+1) v else x (t+1) v ≤ x t v := by
        have step : Y (t+1) v = min (hi G p (h (t+1)) v) (max (lo G p (h (t+1)) v) (Y t v)) :=
          congrFun (profile_succ G H p w t) v
        have a := congrFun (yh t) v
        have b := congrFun (yh (t+1)) v
        unfold height at a b
        cases sign : e.2 with
        | true =>
          have ub : Y t v ≤ hi G p (h (t+1)) v := by
            apply le_inf'
            intro i _
            have q := (old v i).2
            have d := dp i
            simp only [sign,if_true] at d
            split at d <;> omega
          simp only [if_true]
          omega
        | false =>
          have lb : lo G p (h (t+1)) v ≤ Y t v := by
            apply sup'_le
            intro i _
            have q := (old v i).1
            have d := dp i
            simp only [sign,Bool.false_eq_true,if_false] at d
            split at d <;> omega
          simp only [Bool.false_eq_true,if_false]
          omega
      have delta (j : Ports k) : x (t+1) (p j)-x t (p j) =
          if j=e.1 then (if e.2 then 1 else -1) else 0 := by
        have a := congrFun (yh t) (p j)
        have b := congrFun (yh (t+1)) (p j)
        unfold height at a b
        rw [hp t (by omega)] at a
        rw [hp (t+1) ht] at b
        have d := dp j
        by_cases eq : j=e.1 <;> cases sign : e.2 <;> simp [eq,Ne.symm,sign] at a b d ⊢ <;> omega
      obtain ⟨v,vtrip,vpr,vlen⟩ := phase G H _ _ p inj (tightX t) (tightX (t+1)) e.1 e.2 dir delta
      refine ⟨u++v,concatenate trip vtrip,?_,?_⟩
      · rw [project_append,pr,vpr,List.take_succ_eq_append_getElem lt]
      · rw [yh,yh] at vlen
        rw [List.length_append,var_succ]
        change 2*(u.length+v.length) = variation G H p w t + norm (Y (t+1)) (Y t)
        omega
  obtain ⟨u,trip,pr,cost⟩ := build w.length (Nat.le_refl _)
  refine ⟨u,by simpa using pr,?_,cost⟩
  intro j _ v z adj
  have good := trip.every j
  have zero (l : List (Fin n × Bool)) : shifted (fun _ => 0) l = displacement l := by
    funext a; simp [shifted]
  rw [zero] at good
  exact legal_mod good v z adj

theorem exact_budget (G : SimpleGraph (Fin n)) (H : Fin n → ℤ) (p : Ports k → Fin n)
    (conn : G.Connected) (inj : Function.Injective p) (initial : unit G H)
    (w : List (Ports k × Bool)) (b : Nat) :
    (∃ u : List (Fin n × Bool), u.length ≤ b ∧ project p u = w ∧ legal G H u) ↔
      (∀ t ≤ w.length, fits G p (portsAt H p w t)) ∧ variation G H p w w.length ≤ 2*b := by
  constructor
  · rintro ⟨u,ub,rfl,ok⟩
    obtain ⟨fit,cost⟩ := lower_bound G H p conn inj initial u ok
    exact ⟨fit,by omega⟩
  · rintro ⟨fit,budget⟩
    obtain ⟨u,recorded,ok,cost⟩ := construct G H p conn inj initial w fit
    exact ⟨u,by omega,recorded,ok⟩

end Trace

end PEqualNP.Outside.L_pcx_619

theorem PEqualNP.Outside.L_pcx_619 : ∀ (n k : ℕ) (G : SimpleGraph (Fin n)) (H : Fin n → ℤ) (port : Fin (k+1) → Fin n),
  G.Connected → Function.Injective port → (∀ u v, G.Adj u v → |H u - H v| = 1) →
  let offset := fun (r : ℕ) (u : List (Fin r × Bool)) (t : ℕ) (a : Fin r) =>
    ((u.take t).map (fun e => if e.1 = a then (if e.2 then (1 : ℤ) else -1) else 0)).sum
  ∀ (w : List (Fin (k+1) × Bool)) (b : ℕ),
    let hp := fun t i => H (port i) + 2 * offset (k+1) w t i
    let feasible := ∀ t ≤ w.length, ∀ i j, |hp t i - hp t j| ≤ (G.dist (port i) (port j) : ℤ)
    let lower := fun t v => (Finset.univ : Finset (Fin (k+1))).sup' Finset.univ_nonempty
      (fun i => hp t i - (G.dist (port i) v : ℤ))
    let upper := fun t v => (Finset.univ : Finset (Fin (k+1))).inf' Finset.univ_nonempty
      (fun i => hp t i + (G.dist (port i) v : ℤ))
    let y := fun t v => (List.range t).foldl
      (fun a j => min (upper (j+1) v) (max (lower (j+1) v) a)) (H v)
    let variation := ((List.range w.length).map (fun t =>
      ((List.finRange n).map (fun v => (y (t+1) v - y t v).natAbs)).sum)).sum
    (∃ u : List (Fin n × Bool), u.length ≤ b ∧
      u.filterMap (fun e => ((List.finRange (k+1)).find? (fun i => port i == e.1)).map
        (fun i => (i, e.2))) = w ∧
      ∀ t ≤ u.length, ∀ v z, G.Adj v z →
        (H v + 2 * offset n u t v) % 3 ≠ (H z + 2 * offset n u t z) % 3) ↔
      feasible ∧ variation ≤ 2*b := by
  intro n k G H p conn inj initial offset w b
  let Y := PEqualNP.Outside.L_pcx_619.Trace.profile G H p w
  change (∃ u : List (Fin n × Bool), u.length ≤ b ∧
    PEqualNP.Outside.L_pcx_619.Trace.project p u = w ∧
    PEqualNP.Outside.L_pcx_619.Physical.legal G H u) ↔
    (∀ t ≤ w.length, PEqualNP.Outside.L_pcx_619.Clamp.fits G p
      (PEqualNP.Outside.L_pcx_619.Trace.portsAt H p w t)) ∧
    ((List.range w.length).map (fun t =>
      ((List.finRange n).map (fun v => (Y (t+1) v-Y t v).natAbs)).sum)).sum ≤ 2*b
  simp only [PEqualNP.Outside.L_pcx_619.Trace.list_norm]
  exact PEqualNP.Outside.L_pcx_619.Trace.exact_budget G H p conn inj initial w b
