import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_622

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
variable {V : Type} [Fintype V] [DecidableEq V] {k : Nat}
abbrev Ports (k : Nat) := Fin (k+1)

def lookup (p : Ports k → V) (v : V) := (List.finRange (k+1)).find? (fun i => p i == v)
def tag (p : Ports k → V) (e : V × Bool) := (lookup p e.1).map (fun i => (i,e.2))
def project (p : Ports k → V) (u : List (V × Bool)) := u.filterMap (tag p)

lemma lookup_spec (p : Ports k → V) (inj : Function.Injective p) (i : Ports k) (v : V) :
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

lemma recorded (p : Ports k → V) (inj : Function.Injective p)
    (u : List (V × Bool)) (i : Ports k) :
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

lemma project_append (p : Ports k → V) (u v : List (V × Bool)) :
    project p (u++v) = project p u ++ project p v := by simp [project]

lemma projected_prefix (p : Ports k → V) (u : List (V × Bool)) (r : Nat) :
    (project p u).take (project p (u.take r)).length = project p (u.take r) := by
  conv_lhs => rw [← List.take_append_drop r u,project_append]
  simp

def portsAt (H : V → ℤ) (p : Ports k → V) (w : List (Ports k × Bool)) (t : Nat)
    (i : Ports k) := H (p i) + 2 * displacement (w.take t) i

noncomputable def profile (G : SimpleGraph V) (H : V → ℤ) (p : Ports k → V)
    (w : List (Ports k × Bool)) (t : Nat) (v : V) :=
  (List.range t).foldl (fun a j => min (hi G p (portsAt H p w (j+1)) v)
    (max (lo G p (portsAt H p w (j+1)) v) a)) (H v)

lemma profile_succ (G : SimpleGraph V) (H : V → ℤ) (p : Ports k → V)
    (w : List (Ports k × Bool)) (t : Nat) :
    profile G H p w (t+1) = clip G p (portsAt H p w (t+1)) (profile G H p w t) := by
  funext v
  simp [profile,clip,List.range_succ]

def norm (X Y : V → ℤ) := ∑ v, (X v-Y v).natAbs

noncomputable def variation (G : SimpleGraph V) (H : V → ℤ) (p : Ports k → V)
    (w : List (Ports k × Bool)) (t : Nat) :=
  ((List.range t).map (fun j => norm (profile G H p w (j+1)) (profile G H p w j))).sum

lemma var_succ (G : SimpleGraph V) (H : V → ℤ) (p : Ports k → V)
    (w : List (Ports k × Bool)) (t : Nat) :
    variation G H p w (t+1) = variation G H p w t +
      norm (profile G H p w (t+1)) (profile G H p w t) := by
  simp [variation,List.range_succ]

lemma clamp_cost (G : SimpleGraph V) (p : Ports k → V) (h : Ports k → ℤ)
    (X Y : V → ℤ) (a : ∀ v, lo G p h v ≤ X v ∧ X v ≤ hi G p h v) :
    norm (clip G p h Y) Y + norm X (clip G p h Y) = norm X Y := by
  unfold norm
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  have bounds := a v
  unfold clip
  omega

lemma changed_norm (X Y Z : V → ℤ) (v : V)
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

lemma ports_sample (G : SimpleGraph V) (H : V → ℤ) (p : Ports k → V)
    (w : List (Ports k × Bool)) (initial : unit G H) (conn : G.Connected) (t : Nat)
    (ok : fits G p (portsAt H p w t)) :
    profile G H p w t ∘ p = portsAt H p w t := by
  funext i
  cases t with
  | zero => simp [profile,portsAt,displacement]
  | succ j => rw [Function.comp_apply,profile_succ]; exact at_port G conn p _ ok _ i

lemma profile_unit (G : SimpleGraph V) (H : V → ℤ) (p : Ports k → V)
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
variable {V : Type} [Fintype V] [DecidableEq V] {k : Nat}

theorem lower_bound (G : SimpleGraph V) (H : V → ℤ) (p : Ports k → V)
    (conn : G.Connected) (inj : Function.Injective p) (initial : unit G H)
    (u : List (V × Bool)) (ok : legal G H u) :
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
        · have a (v : V) := inside conn (valid (r+1) hr) p v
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
variable {V : Type} [Fintype V] [DecidableEq V] {k : Nat}

lemma up_count (vertices : List (V)) (v : V) :
    displacement (vertices.map (fun j => (j,true))) v = (vertices.count v : ℤ) := by
  induction vertices with
  | nil => rfl
  | cons i vs ih =>
    simp only [List.map_cons,List.count_cons,Nat.cast_add]
    change (if i=v then (1:ℤ) else 0) + displacement _ _ = _
    rw [ih]
    by_cases h : i=v <;> simp [h,beq_iff_eq] <;> omega

theorem ascent (G : SimpleGraph V) (H x y : V → ℤ)
    (a : tight G H x) (b : tight G H y) (le : ∀ v, x v ≤ y v) :
    ∃ vs : List (V), Trip G H x y (vs.map (fun v => (v,true))) ∧
      vs.length=remaining x y ∧ ∀ v, (vs.count v : ℤ)=y v-x v := by
  obtain ⟨vs,len,route⟩ := shortest_raise G H x y a b le
  have trip := from_route G H x y vs route
  refine ⟨vs,trip,len,fun v => ?_⟩
  have h := congrFun trip.finish v
  change x v + displacement _ v = y v at h
  rw [up_count] at h
  omega

lemma projected_list (p : Ports k → V) (b : Bool) (vs : List (V)) :
    project p (vs.map (fun v => (v,b))) = (vs.filterMap (lookup p)).map (fun i => (i,b)) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    cases eq : lookup p v <;> simpa [project,tag,eq] using ih

lemma lookup_count (p : Ports k → V) (inj : Function.Injective p) (vs : List (V))
    (i : Ports k) : (vs.filterMap (lookup p)).count i = vs.count (p i) := by
  rw [List.count_filterMap,List.count_eq_countP]
  apply congrArg (fun f => vs.countP f)
  funext v
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,lookup_spec p inj]
  exact eq_comm

lemma one_record (p : Ports k → V) (inj : Function.Injective p) (vs : List (V))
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

theorem phase (G : SimpleGraph V) (H x y : V → ℤ) (p : Ports k → V)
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
variable {V : Type} [Fintype V] [DecidableEq V] {k : Nat}

theorem construct (G : SimpleGraph V) (H : V → ℤ) (p : Ports k → V)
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
      have old (v : V) (i : Ports k) :
          h t i - G.dist (p i) v ≤ Y t v ∧ Y t v ≤ h t i + G.dist (p i) v := by
        have a := abs_le.mp (dist_info conn (profile_unit G H p w initial conn t).1 (p i) v).1
        rw [← hp t (by omega) i]
        change -(G.dist (p i) v : ℤ) ≤ Y t (p i)-Y t v ∧
          Y t (p i)-Y t v ≤ (G.dist (p i) v : ℤ) at a
        omega
      have dir (v : V) : if e.2 then x t v ≤ x (t+1) v else x (t+1) v ≤ x t v := by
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
  have zero (l : List (V × Bool)) : shifted (fun _ => 0) l = displacement l := by
    funext a; simp [shifted]
  rw [zero] at good
  exact legal_mod good v z adj

theorem exact_budget (G : SimpleGraph V) (H : V → ℤ) (p : Ports k → V)
    (conn : G.Connected) (inj : Function.Injective p) (initial : unit G H)
    (w : List (Ports k × Bool)) (b : Nat) :
    (∃ u : List (V × Bool), u.length ≤ b ∧ project p u = w ∧ legal G H u) ↔
      (∀ t ≤ w.length, fits G p (portsAt H p w t)) ∧ variation G H p w w.length ≤ 2*b := by
  constructor
  · rintro ⟨u,ub,rfl,ok⟩
    obtain ⟨fit,cost⟩ := lower_bound G H p conn inj initial u ok
    exact ⟨fit,by omega⟩
  · rintro ⟨fit,budget⟩
    obtain ⟨u,recorded,ok,cost⟩ := construct G H p conn inj initial w fit
    exact ⟨u,by omega,recorded,ok⟩

end Trace

namespace Grid
open Moves Raise Physical Clamp Trace Finset

abbrev Pt (r : ℕ) := Fin (6*r+2) × Fin (6*r+2)

def org (r : ℕ) : Pt r := (0, 0)

def gadj (r : ℕ) (u v : Pt r) : Prop :=
  Nat.dist u.1.val v.1.val + Nat.dist u.2.val v.2.val = 1

def grid (r : ℕ) : SimpleGraph (Pt r) where
  Adj := gadj r
  symm := ⟨by
    intro u v h
    unfold gadj Nat.dist at h ⊢
    omega⟩
  loopless := ⟨by
    intro u h
    unfold gadj Nat.dist at h
    omega⟩

lemma adj_iff {r : ℕ} (u v : Pt r) : (grid r).Adj u v ↔
    ((u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val) ∧ u.2.val = v.2.val) ∨
    (u.1.val = v.1.val ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) := by
  change Nat.dist _ _ + Nat.dist _ _ = 1 ↔ _
  unfold Nat.dist
  omega

def h0 (x y : ℕ) : ℤ := ((x % 2 + y / 3 + y % 3 : ℕ) : ℤ)

abbrev isSite (r : ℕ) (v : Pt r) : Prop :=
  v.1.val % 2 = 0 ∧ v.2.val % 3 = 0 ∧ 2 ≤ v.1.val ∧ v.1.val ≤ 2*r ∧ 3 ≤ v.2.val ∧ v.2.val ≤ 3*r

def bitAt (r : ℕ) (A : Fin r → Fin r → Bool) (v : Pt r) : Bool :=
  if h : isSite r v then A ⟨v.1.val/2 - 1, by unfold isSite at h; omega⟩
    ⟨v.2.val/3 - 1, by unfold isSite at h; omega⟩ else false

def site (r : ℕ) (i j : Fin r) : Pt r :=
  (⟨2*(i.val+1), by omega⟩, ⟨3*(j.val+1), by omega⟩)

lemma bitAt_site (r : ℕ) (A : Fin r → Fin r → Bool) (i j : Fin r) :
    bitAt r A (site r i j) = A i j := by
  have hs : isSite r (site r i j) := by
    unfold isSite site; simp only; omega
  unfold bitAt
  rw [dif_pos hs]
  congr 1 <;> ext <;> simp [site] <;> omega

lemma bitAt_true (r : ℕ) (A : Fin r → Fin r → Bool) (v : Pt r) (h : bitAt r A v = true) :
    ∃ i j, v = site r i j ∧ A i j = true := by
  unfold bitAt at h
  split_ifs at h with hs
  · unfold isSite at hs
    refine ⟨_, _, ?_, h⟩
    ext <;> simp [site] <;> omega

lemma bitAt_site_of (r : ℕ) (A : Fin r → Fin r → Bool) (v : Pt r) (h : bitAt r A v = true) :
    isSite r v := by
  unfold bitAt at h
  split_ifs at h with hs
  exact hs

def HA (r : ℕ) (A : Fin r → Fin r → Bool) (v : Pt r) : ℤ :=
  h0 v.1.val v.2.val + if bitAt r A v then 2 else 0

lemma unit_of (r : ℕ) (z : Pt r → ℤ) (hz : ∀ v, z v = 0 ∨ (z v = 1 ∧ isSite r v)) :
    unit (grid r) (fun v => h0 v.1.val v.2.val + 2 * z v) := by
  intro u v e
  rw [adj_iff] at e
  have hu := hz u
  have hv := hz v
  unfold isSite at hu hv
  beta_reduce
  unfold h0
  rw [abs_eq (by norm_num)]
  omega

lemma unit_HA (r : ℕ) (A : Fin r → Fin r → Bool) : unit (grid r) (HA r A) := by
  have := unit_of r (fun v => if bitAt r A v then 1 else 0) (by
    intro v
    by_cases h : bitAt r A v = true
    · exact Or.inr ⟨by simp [h], bitAt_site_of r A v h⟩
    · simp [h])
  intro u v e
  have h2 := this u v e
  simp only [HA]
  by_cases a : bitAt r A u = true <;> by_cases b : bitAt r A v = true <;> simp_all

lemma HA_org (r : ℕ) (A : Fin r → Fin r → Bool) : HA r A (org r) = 0 := by
  have : bitAt r A (org r) = false := by
    unfold bitAt isSite org; simp
  unfold HA; rw [this]; simp [h0, org]

lemma HA_zero (r : ℕ) (v : Pt r) : HA r (fun _ _ => false) v = h0 v.1.val v.2.val := by
  have : bitAt r (fun _ _ => false) v = false := by
    unfold bitAt; split_ifs <;> rfl
  simp [HA, this]

lemma walk_to (r : ℕ) : ∀ n, ∀ v : Pt r, v.1.val + v.2.val = n →
    ∃ w : (grid r).Walk (org r) v, w.length = n := by
  intro n
  induction n with
  | zero =>
    intro v hv
    have e1 : (org r).1.val = 0 := by simp [org]
    have e2 : (org r).2.val = 0 := by simp [org]
    have : v = org r := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    subst this
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | succ n ih =>
    intro v hv
    by_cases hx : 0 < v.1.val
    · let v' : Pt r := (⟨v.1.val - 1, by omega⟩, v.2)
      obtain ⟨w, hw⟩ := ih v' (by simp [v']; omega)
      have e : (grid r).Adj v' v := by rw [adj_iff]; simp [v']; omega
      exact ⟨w.concat e, by simp [hw]⟩
    · let v' : Pt r := (v.1, ⟨v.2.val - 1, by omega⟩)
      obtain ⟨w, hw⟩ := ih v' (by simp [v']; omega)
      have e : (grid r).Adj v' v := by rw [adj_iff]; simp [v']; omega
      exact ⟨w.concat e, by simp [hw]⟩

lemma conn (r : ℕ) : (grid r).Connected := by
  haveI : Nonempty (Pt r) := ⟨org r⟩
  refine SimpleGraph.Connected.mk ?_
  intro u v
  obtain ⟨a, -⟩ := walk_to r _ u rfl
  obtain ⟨b, -⟩ := walk_to r _ v rfl
  exact a.reachable.symm.trans b.reachable

lemma dist_org (r : ℕ) (v : Pt r) : ((grid r).dist (org r) v : ℤ) = v.1.val + v.2.val := by
  obtain ⟨w, hw⟩ := walk_to r _ v rfl
  have le := SimpleGraph.dist_le w
  have good : unit (grid r) (fun v : Pt r => ((v.1.val + v.2.val : ℕ) : ℤ)) := by
    intro a b e
    rw [adj_iff] at e
    beta_reduce
    rw [abs_eq (by norm_num)]
    omega
  have ge : |(((org r).1.val + (org r).2.val : ℕ) : ℤ) - ((v.1.val + v.2.val : ℕ) : ℤ)| ≤
      ((grid r).dist (org r) v : ℤ) := (dist_info (conn r) good (org r) v).1
  have z : (org r).1.val + (org r).2.val = 0 := by simp [org]
  rw [z, abs_le] at ge
  push_cast at ge
  omega

def port (r : ℕ) : Ports 0 → Pt r := fun _ => org r

lemma port_inj (r : ℕ) : Function.Injective (port r) := by
  intro a b _
  have := a.isLt; have := b.isLt
  exact Fin.ext (by omega)

def word (p q : ℕ) : List (Ports 0 × Bool) :=
  (List.replicate p true ++ List.replicate q false).map (fun b => ((0 : Fin 1), b))

lemma word_length (p q : ℕ) : (word p q).length = p + q := by simp [word]

lemma disp_up (p q t : ℕ) (ht : t ≤ p) : displacement ((word p q).take t) 0 = t := by
  unfold word displacement
  rw [← List.map_take, List.take_append]
  simp [List.take_replicate, Nat.min_eq_left ht, Nat.sub_eq_zero_of_le ht]

lemma disp_down (p q s : ℕ) (hs : s ≤ q) :
    displacement ((word p q).take (p + s)) 0 = (p : ℤ) - s := by
  unfold word displacement
  rw [← List.map_take, List.take_append]
  simp [List.take_replicate, Nat.min_eq_left hs]
  omega

lemma tag_eq (r : ℕ) (v : Pt r) (b : Bool) :
    tag (port r) (v, b) = if v = org r then some ((0 : Fin 1), b) else none := by
  by_cases h : v = org r
  · subst h
    have : lookup (port r) (org r) = some 0 := (lookup_spec (port r) (port_inj r) 0 (org r)).2 rfl
    simp [tag, this]
  · have : lookup (port r) v = none := by
      cases e : lookup (port r) v with
      | none => rfl
      | some i => exact absurd ((lookup_spec _ (port_inj r) i v).1 e).symm h
    simp [tag, this, h]

lemma project_eq (r : ℕ) (u : List (Pt r × Bool)) :
    project (port r) u = (u.filter (fun e => e.1 == org r)).map (fun e => ((0 : Fin 1), e.2)) := by
  induction u with
  | nil => rfl
  | cons e u ih =>
    obtain ⟨v, b⟩ := e
    unfold project at ih ⊢
    rw [List.filterMap_cons, tag_eq, ih]
    by_cases h : v = org r
    · simp [h]
    · simp [h]

lemma project_iff (r p q : ℕ) (u : List (Pt r × Bool)) :
    project (port r) u = word p q ↔
      (u.filter (fun e => e.1 == org r)).map Prod.snd =
        List.replicate p true ++ List.replicate q false := by
  rw [project_eq, word]
  have : (u.filter (fun e => e.1 == org r)).map (fun e => ((0 : Fin 1), e.2)) =
      ((u.filter (fun e => e.1 == org r)).map Prod.snd).map (fun b => ((0 : Fin 1), b)) := by
    simp [List.map_map, Function.comp_def]
  rw [this]
  apply (List.map_injective_iff.mpr _).eq_iff
  intro a b h
  simpa using h

noncomputable def DD (r : ℕ) (v : Pt r) : ℤ := (grid r).dist (org r) v

lemma fin1 (i : Ports 0) : i = 0 := Fin.ext (by have := i.isLt; omega)

lemma lo_one (r : ℕ) (h : Ports 0 → ℤ) (v : Pt r) :
    lo (grid r) (port r) h v = h 0 - DD r v := by
  unfold DD
  apply le_antisymm
  · apply Finset.sup'_le
    intro i _
    rw [fin1 i]; rfl
  · exact Finset.le_sup' (fun i => h i - ((grid r).dist (port r i) v : ℤ)) (Finset.mem_univ 0)

lemma hi_one (r : ℕ) (h : Ports 0 → ℤ) (v : Pt r) :
    hi (grid r) (port r) h v = h 0 + DD r v := by
  unfold DD
  apply le_antisymm
  · exact Finset.inf'_le (fun i => h i + ((grid r).dist (port r i) v : ℤ)) (Finset.mem_univ 0)
  · apply Finset.le_inf'
    intro i _
    rw [fin1 i]; rfl

lemma HA_bound (r : ℕ) (A : Fin r → Fin r → Bool) (v : Pt r) :
    |HA r A v| ≤ DD r v ∧ (HA r A v - DD r v) % 2 = 0 := by
  have := dist_info (conn r) (unit_HA r A) (org r) v
  rw [HA_org] at this
  unfold DD
  rw [abs_le] at this ⊢
  omega

lemma prof_up (r : ℕ) (A : Fin r → Fin r → Bool) (p q : ℕ) (v : Pt r) :
    ∀ t ≤ p, profile (grid r) (HA r A) (port r) (word p q) t v =
      max (HA r A v) (2 * (t : ℤ) - DD r v) := by
  have hb := HA_bound r A v
  rw [abs_le] at hb
  intro t
  induction t with
  | zero =>
    intro _
    simp only [profile, List.range_zero, List.foldl_nil, Nat.cast_zero]
    simp only [max_def]
    split_ifs <;> omega
  | succ t ih =>
    intro ht
    rw [profile_succ]
    simp only [clip, lo_one, hi_one, portsAt, port, HA_org, disp_up p q (t+1) ht, ih (by omega)]
    push_cast
    simp only [max_def, min_def]
    split_ifs <;> omega

lemma prof_down (r : ℕ) (A : Fin r → Fin r → Bool) (p q : ℕ) (v : Pt r) :
    ∀ s ≤ q, profile (grid r) (HA r A) (port r) (word p q) (p + s) v =
      min (max (HA r A v) (2 * (p : ℤ) - DD r v)) (2 * ((p : ℤ) - s) + DD r v) := by
  have hb := HA_bound r A v
  rw [abs_le] at hb
  intro s
  induction s with
  | zero =>
    intro _
    simp only [Nat.add_zero, Nat.cast_zero, sub_zero]
    rw [prof_up r A p q v p le_rfl]
    simp only [max_def, min_def]
    split_ifs <;> omega
  | succ s ih =>
    intro hs
    rw [← Nat.add_assoc, profile_succ]
    have dd := disp_down p q (s+1) hs
    rw [← Nat.add_assoc] at dd
    simp only [clip, lo_one, hi_one, portsAt, port, HA_org, dd, ih (by omega)]
    push_cast
    simp only [max_def, min_def]
    split_ifs <;> omega

lemma gnorm_cast {r : ℕ} (X Y : Pt r → ℤ) : ((norm X Y : ℕ) : ℤ) = ∑ v, |X v - Y v| := by
  simp [Trace.norm]

lemma var_up (r : ℕ) (A : Fin r → Fin r → Bool) (p q : ℕ) :
    ∀ t ≤ p, (variation (grid r) (HA r A) (port r) (word p q) t : ℤ) =
      ∑ v, (max (HA r A v) (2 * (t : ℤ) - DD r v) - HA r A v) := by
  intro t
  induction t with
  | zero =>
    intro _
    simp only [variation, List.range_zero, List.map_nil, List.sum_nil, Nat.cast_zero]
    symm
    apply Finset.sum_eq_zero
    intro v _
    have hb := HA_bound r A v
    rw [abs_le] at hb
    omega
  | succ t ih =>
    intro ht
    rw [var_succ, Nat.cast_add, ih (by omega), gnorm_cast, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    rw [prof_up r A p q v (t+1) ht, prof_up r A p q v t (by omega)]
    have hb := HA_bound r A v
    rw [abs_le] at hb
    push_cast
    simp only [max_def, abs_eq_max_neg]
    split_ifs <;> omega

lemma var_down (r : ℕ) (A : Fin r → Fin r → Bool) (p q : ℕ) :
    ∀ s ≤ q, (variation (grid r) (HA r A) (port r) (word p q) (p + s) : ℤ) =
      ∑ v, ((max (HA r A v) (2 * (p : ℤ) - DD r v) - HA r A v) +
        (max (HA r A v) (2 * (p : ℤ) - DD r v) -
          min (max (HA r A v) (2 * (p : ℤ) - DD r v)) (2 * ((p : ℤ) - s) + DD r v))) := by
  intro s
  induction s with
  | zero =>
    intro _
    simp only [Nat.add_zero]
    rw [var_up r A p q p le_rfl]
    apply Finset.sum_congr rfl
    intro v _
    have hb := HA_bound r A v
    rw [abs_le] at hb
    push_cast
    simp only [max_def, min_def]
    split_ifs <;> omega
  | succ s ih =>
    intro hs
    rw [← Nat.add_assoc, var_succ, Nat.cast_add, ih (by omega), gnorm_cast,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    have e1 := prof_down r A p q v (s+1) hs
    rw [← Nat.add_assoc] at e1
    rw [e1, prof_down r A p q v s (by omega)]
    have hb := HA_bound r A v
    rw [abs_le] at hb
    push_cast
    simp only [max_def, min_def, abs_eq_max_neg]
    split_ifs <;> omega

def Phi (H D : ℤ) (p q : ℕ) : ℤ :=
  (max H (2 * (p : ℤ) - D) - H) + (max H (2 * (p : ℤ) - D) - min (max H (2 * (p : ℤ) - D)) (2 * ((p : ℤ) - q) + D))

lemma var_eq (r : ℕ) (A : Fin r → Fin r → Bool) (p q : ℕ) :
    (variation (grid r) (HA r A) (port r) (word p q) (word p q).length : ℤ) =
      ∑ v, Phi (HA r A v) (DD r v) p q := by
  rw [word_length, var_down r A p q q le_rfl]
  rfl

noncomputable def Cost (r : ℕ) (A : Fin r → Fin r → Bool) (p q : ℕ) : ℕ :=
  (variation (grid r) (HA r A) (port r) (word p q) (word p q).length + 1) / 2

lemma cost_two (r : ℕ) (A : Fin r → Fin r → Bool) (p q : ℕ) :
    2 * (Cost r A p q : ℤ) = ∑ v, Phi (HA r A v) (DD r v) p q := by
  have ev : (2 : ℤ) ∣ ∑ v, Phi (HA r A v) (DD r v) p q := by
    apply Finset.dvd_sum
    intro v _
    have hb := HA_bound r A v
    rw [abs_le] at hb
    unfold Phi
    simp only [max_def, min_def]
    split_ifs <;> omega
  rw [← var_eq] at ev ⊢
  unfold Cost
  omega

end Grid

namespace Final
open Moves Raise Physical Clamp Trace Grid Finset

noncomputable def FF (r : ℕ) (A : Fin r → Fin r → Bool) (v : Pt r) : Fin 3 :=
  Fin.ofNat 3 ((HA r A v % 3).toNat)

lemma FF_val (r : ℕ) (A : Fin r → Fin r → Bool) (v : Pt r) :
    ((FF r A v).val : ℤ) = HA r A v % 3 := by
  simp only [FF, Fin.val_ofNat]
  omega

def colG {r : ℕ} (f : Pt r → Fin 3) (u : List (Pt r × Bool)) (t : ℕ) (v : Pt r) : Fin 3 :=
  Fin.ofNat 3 (((((f v).val : ℤ) + 2 * displacement (u.take t) v) % 3).toNat)

lemma colG_eq (r : ℕ) (A : Fin r → Fin r → Bool) (u : List (Pt r × Bool)) (t : ℕ) (a b : Pt r) :
    colG (FF r A) u t a = colG (FF r A) u t b ↔
      sample (HA r A) u t a % 3 = sample (HA r A) u t b % 3 := by
  have fa := FF_val r A a
  have fb := FF_val r A b
  simp only [colG, sample, height, Fin.ext_iff, Fin.val_ofNat]
  omega

lemma legal_iff (r : ℕ) (A : Fin r → Fin r → Bool) (u : List (Pt r × Bool)) :
    (∀ t ≤ u.length, ∀ a b, (grid r).Adj a b → colG (FF r A) u t a ≠ colG (FF r A) u t b) ↔
      Physical.legal (grid r) (HA r A) u := by
  unfold Physical.legal
  simp only [ne_eq, colG_eq]

lemma cost_iff (r : ℕ) (A : Fin r → Fin r → Bool) (p q budget : ℕ) :
    (∃ u : List (Pt r × Bool), u.length ≤ budget ∧
      (∀ t ≤ u.length, ∀ a b, (grid r).Adj a b → colG (FF r A) u t a ≠ colG (FF r A) u t b) ∧
      (u.filter (fun e => e.1 == org r)).map Prod.snd =
        List.replicate p true ++ List.replicate q false) ↔ Cost r A p q ≤ budget := by
  have key := exact_budget (grid r) (HA r A) (port r) (conn r) (port_inj r) (unit_HA r A)
    (word p q) budget
  have fitsAll : ∀ t ≤ (word p q).length,
      fits (grid r) (port r) (portsAt (HA r A) (port r) (word p q) t) := by
    intro t _ i j
    rw [fin1 i, fin1 j]
    simp
  constructor
  · rintro ⟨u, hl, hleg, hw⟩
    have := (key.1 ⟨u, hl, (project_iff r p q u).2 hw, (legal_iff r A u).1 hleg⟩).2
    unfold Cost
    omega
  · intro hc
    obtain ⟨u, hl, hw, hleg⟩ := key.2 ⟨fitsAll, by unfold Cost at hc; omega⟩
    exact ⟨u, hl, (legal_iff r A u).2 hleg, (project_iff r p q u).1 hw⟩

noncomputable def bumpList (r : ℕ) (A : Fin r → Fin r → Bool) : List (Pt r × Bool) :=
  ((Finset.univ.filter (fun v => bitAt r A v = true)).toList).map (fun v => (v, true))

lemma disp_bump (r : ℕ) (A : Fin r → Fin r → Bool) (v : Pt r) :
    displacement (bumpList r A) v = if bitAt r A v = true then 1 else 0 := by
  unfold displacement bumpList
  rw [List.map_map]
  have : ((fun e : Pt r × Bool => if e.1 = v then (if e.2 then (1 : ℤ) else -1) else 0) ∘
      (fun w : Pt r => (w, true))) = fun w => if w = v then (1 : ℤ) else 0 := by
    funext w; simp
  rw [this, Finset.sum_map_toList, Finset.sum_ite_eq']
  simp

lemma disp_nonneg {r : ℕ} (l : List (Pt r × Bool)) (h : ∀ e ∈ l, e.2 = true) (v : Pt r) :
    0 ≤ displacement l v := by
  unfold displacement
  apply List.sum_nonneg
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨e, he, rfl⟩ := hx
  have := h e he
  split_ifs <;> simp_all

lemma bump_true (r : ℕ) (A : Fin r → Fin r → Bool) : ∀ e ∈ bumpList r A, e.2 = true := by
  intro e he
  unfold bumpList at he
  rw [List.mem_map] at he
  obtain ⟨w, _, rfl⟩ := he
  rfl

lemma disp_take (r : ℕ) (A : Fin r → Fin r → Bool) (t : ℕ) (v : Pt r) :
    0 ≤ displacement ((bumpList r A).take t) v ∧
      displacement ((bumpList r A).take t) v ≤ displacement (bumpList r A) v := by
  have whole : displacement (bumpList r A) v =
      displacement ((bumpList r A).take t) v + displacement ((bumpList r A).drop t) v := by
    rw [← append_displacement, List.take_append_drop]
  have a := disp_nonneg ((bumpList r A).take t)
    (fun e he => bump_true r A e (List.mem_of_mem_take he)) v
  have b := disp_nonneg ((bumpList r A).drop t)
    (fun e he => bump_true r A e (List.mem_of_mem_drop he)) v
  omega

lemma bitAt_false_of (r : ℕ) (A : Fin r → Fin r → Bool) (v : Pt r) (h : ¬ isSite r v) :
    bitAt r A v = false := by
  unfold bitAt
  rw [dif_neg h]

lemma part1 (r : ℕ) (A : Fin r → Fin r → Bool) :
    (∀ a b, (grid r).Adj a b → FF r A a ≠ FF r A b) ∧ FF r A (org r) = 0 ∧
    (∀ v : Pt r, v.1.val = 0 ∨ v.2.val = 0 ∨ v.1.val + 1 = 6*r+2 ∨ v.2.val + 1 = 6*r+2 →
      FF r A v = FF r (fun _ _ => false) v) ∧
    ∃ u : List (Pt r × Bool), u.length ≤ r*r ∧
      (∀ t ≤ u.length, ∀ a b, (grid r).Adj a b →
        colG (FF r (fun _ _ => false)) u t a ≠ colG (FF r (fun _ _ => false)) u t b) ∧
      (∀ e ∈ u, e.2 = true ∧ e.1 ≠ org r) ∧
      colG (FF r (fun _ _ => false)) u u.length = FF r A := by
  refine ⟨?_, ?_, ?_, bumpList r A, ?_, ?_, ?_, ?_⟩
  · intro a b e h
    have ha := FF_val r A a
    have hb := FF_val r A b
    have u := unit_HA r A a b e
    rw [h] at ha
    rw [abs_eq (by norm_num)] at u
    omega
  · apply Fin.ext
    have := FF_val r A (org r)
    rw [HA_org] at this
    simp only [Fin.val_zero]
    omega
  · intro v hv
    have ns : ¬ isSite r v := by
      unfold isSite; omega
    unfold FF HA
    rw [bitAt_false_of r A v ns, bitAt_false_of r _ v ns]
  · unfold bumpList
    rw [List.length_map, Finset.length_toList]
    calc (Finset.univ.filter (fun v => bitAt r A v = true)).card
        ≤ (Finset.univ.image (fun ij : Fin r × Fin r => site r ij.1 ij.2)).card := by
          apply Finset.card_le_card
          intro v hv
          rw [Finset.mem_filter] at hv
          obtain ⟨i, j, rfl, _⟩ := bitAt_true r A v hv.2
          exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩
      _ ≤ (Finset.univ : Finset (Fin r × Fin r)).card := Finset.card_image_le
      _ = r * r := by simp
  · rw [legal_iff]
    intro t _ a b e
    have z : ∀ w : Pt r, sample (HA r (fun _ _ => false)) (bumpList r A) t w =
        h0 w.1.val w.2.val + 2 * displacement ((bumpList r A).take t) w := by
      intro w
      simp only [sample, height, HA_zero]
    have un := unit_of r (fun w => displacement ((bumpList r A).take t) w) (by
      intro w
      have d := disp_take r A t w
      rw [disp_bump] at d
      by_cases hb : bitAt r A w = true
      · rw [if_pos hb] at d
        rcases (show displacement ((bumpList r A).take t) w = 0 ∨
            displacement ((bumpList r A).take t) w = 1 by omega) with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, bitAt_site_of r A w hb⟩
      · rw [if_neg hb] at d
        exact Or.inl (by omega)) a b e
    simp only at un
    rw [z, z]
    rw [abs_eq (by norm_num)] at un
    omega
  · intro e he
    refine ⟨bump_true r A e he, ?_⟩
    unfold bumpList at he
    rw [List.mem_map] at he
    obtain ⟨w, hw, rfl⟩ := he
    rw [Finset.mem_toList, Finset.mem_filter] at hw
    have s := bitAt_site_of r A w hw.2
    intro h
    have h' : w = org r := h
    rw [h'] at s
    unfold isSite org at s
    simp at s
  · funext v
    apply Fin.ext
    have f0 := FF_val r (fun _ _ => false) v
    have fA := FF_val r A v
    rw [HA_zero] at f0
    unfold HA at fA
    simp only [colG, Fin.val_ofNat, List.take_length, disp_bump]
    by_cases hb : bitAt r A v = true
    · simp only [hb, if_true] at fA ⊢
      omega
    · simp only [hb] at fA ⊢
      simp only [Bool.false_eq_true, if_false] at fA ⊢
      omega

def PP (i j : ℕ) : ℕ := (i+1) + 2*(j+1)
def QQ (i j : ℕ) : ℕ := 2*(i+1) + 3*(j+1)

def probe (r : ℕ) (i j : Fin r) : Fin 6 → ℕ × ℕ :=
  ![(PP i j, QQ i j), (PP i j + 1, QQ i j), (PP i j, QQ i j - 1), (PP i j + 1, QQ i j + 1),
    (0, 0), (0, 0)]

def comb (f : Fin 6 → ℕ) : ℤ := (f 0 : ℤ) + f 1 - f 2 - f 3

noncomputable def bit (r : ℕ) (i j : Fin r) (f : Fin 6 → ℕ) : Bool :=
  decide (comb f ≠ comb (fun l => Cost r (fun _ _ => false) (probe r i j l).1 (probe r i j l).2))

def Eab (H D : ℤ) (P Q : ℕ) : ℤ :=
  Phi H D P Q + Phi H D (P+1) Q - Phi H D P (Q-1) - Phi H D (P+1) (Q+1)

lemma phi_delta (H D : ℤ) (p q : ℕ) (h1 : H + 2 ≤ D) (h2 : (H - D) % 2 = 0) (h3 : -D ≤ H) :
    Phi (H+2) D p q - Phi H D p q =
      (if D + H + 2 ≤ 2*(p:ℤ) then -2 else 0) +
        (if 2*(p:ℤ) ≤ D + H ∧ 2*((p:ℤ) - q) ≤ H - D then 2 else 0) := by
  unfold Phi
  simp only [max_def, min_def]
  split_ifs <;> omega

lemma site_diff (a b i j : ℕ) :
    Eab ((b:ℤ)+1+2) (2*((a:ℤ)+1)+3*((b:ℤ)+1)) (PP i j) (QQ i j) -
      Eab ((b:ℤ)+1) (2*((a:ℤ)+1)+3*((b:ℤ)+1)) (PP i j) (QQ i j) =
      if a = i ∧ b = j then 2 else 0 := by
  have d1 := phi_delta ((b:ℤ)+1) (2*((a:ℤ)+1)+3*((b:ℤ)+1)) (PP i j) (QQ i j)
    (by omega) (by omega) (by omega)
  have d2 := phi_delta ((b:ℤ)+1) (2*((a:ℤ)+1)+3*((b:ℤ)+1)) (PP i j + 1) (QQ i j)
    (by omega) (by omega) (by omega)
  have d3 := phi_delta ((b:ℤ)+1) (2*((a:ℤ)+1)+3*((b:ℤ)+1)) (PP i j) (QQ i j - 1)
    (by omega) (by omega) (by omega)
  have d4 := phi_delta ((b:ℤ)+1) (2*((a:ℤ)+1)+3*((b:ℤ)+1)) (PP i j + 1) (QQ i j + 1)
    (by omega) (by omega) (by omega)
  have key : Eab ((b:ℤ)+1+2) (2*((a:ℤ)+1)+3*((b:ℤ)+1)) (PP i j) (QQ i j) -
      Eab ((b:ℤ)+1) (2*((a:ℤ)+1)+3*((b:ℤ)+1)) (PP i j) (QQ i j) =
      ((if 2*((a:ℤ)+1)+3*((b:ℤ)+1) + ((b:ℤ)+1) + 2 ≤ 2*((PP i j : ℕ):ℤ) then -2 else 0) +
        (if 2*((PP i j : ℕ):ℤ) ≤ 2*((a:ℤ)+1)+3*((b:ℤ)+1) + ((b:ℤ)+1) ∧
          2*((PP i j : ℕ):ℤ) - 2*((QQ i j : ℕ):ℤ) ≤ ((b:ℤ)+1) - (2*((a:ℤ)+1)+3*((b:ℤ)+1))
          then 2 else 0)) +
      ((if 2*((a:ℤ)+1)+3*((b:ℤ)+1) + ((b:ℤ)+1) + 2 ≤ 2*((PP i j + 1 : ℕ):ℤ) then -2 else 0) +
        (if 2*((PP i j + 1 : ℕ):ℤ) ≤ 2*((a:ℤ)+1)+3*((b:ℤ)+1) + ((b:ℤ)+1) ∧
          2*((PP i j + 1 : ℕ):ℤ) - 2*((QQ i j : ℕ):ℤ) ≤ ((b:ℤ)+1) - (2*((a:ℤ)+1)+3*((b:ℤ)+1))
          then 2 else 0)) -
      ((if 2*((a:ℤ)+1)+3*((b:ℤ)+1) + ((b:ℤ)+1) + 2 ≤ 2*((PP i j : ℕ):ℤ) then -2 else 0) +
        (if 2*((PP i j : ℕ):ℤ) ≤ 2*((a:ℤ)+1)+3*((b:ℤ)+1) + ((b:ℤ)+1) ∧
          2*((PP i j : ℕ):ℤ) - 2*((QQ i j - 1 : ℕ):ℤ) ≤ ((b:ℤ)+1) - (2*((a:ℤ)+1)+3*((b:ℤ)+1))
          then 2 else 0)) -
      ((if 2*((a:ℤ)+1)+3*((b:ℤ)+1) + ((b:ℤ)+1) + 2 ≤ 2*((PP i j + 1 : ℕ):ℤ) then -2 else 0) +
        (if 2*((PP i j + 1 : ℕ):ℤ) ≤ 2*((a:ℤ)+1)+3*((b:ℤ)+1) + ((b:ℤ)+1) ∧
          2*((PP i j + 1 : ℕ):ℤ) - 2*((QQ i j + 1 : ℕ):ℤ) ≤ ((b:ℤ)+1) - (2*((a:ℤ)+1)+3*((b:ℤ)+1))
          then 2 else 0)) := by
    unfold Eab
    simp only [mul_sub] at d1 d2 d3 d4
    linarith
  rw [key]
  unfold PP QQ
  push_cast
  split_ifs <;> omega

lemma two_comb (r : ℕ) (A : Fin r → Fin r → Bool) (i j : Fin r) :
    2 * comb (fun l => Cost r A (probe r i j l).1 (probe r i j l).2) =
      ∑ v, Eab (HA r A v) (DD r v) (PP i j) (QQ i j) := by
  have c1 := cost_two r A (PP i j) (QQ i j)
  have c2 := cost_two r A (PP i j + 1) (QQ i j)
  have c3 := cost_two r A (PP i j) (QQ i j - 1)
  have c4 := cost_two r A (PP i j + 1) (QQ i j + 1)
  have p0 : probe r i j 0 = (PP i j, QQ i j) := rfl
  have p1 : probe r i j 1 = (PP i j + 1, QQ i j) := rfl
  have p2 : probe r i j 2 = (PP i j, QQ i j - 1) := rfl
  have p3 : probe r i j 3 = (PP i j + 1, QQ i j + 1) := rfl
  simp only [comb, p0, p1, p2, p3]
  unfold Eab
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  linarith

lemma vertex_diff (r : ℕ) (A : Fin r → Fin r → Bool) (i j : Fin r) (v : Pt r) :
    Eab (HA r A v) (DD r v) (PP i j) (QQ i j) -
      Eab (HA r (fun _ _ => false) v) (DD r v) (PP i j) (QQ i j) =
      if v = site r i j then (if A i j = true then 2 else 0) else 0 := by
  rw [HA_zero]
  by_cases hb : bitAt r A v = true
  · obtain ⟨a, b, rfl, hab⟩ := bitAt_true r A v hb
    have hH : HA r A (site r a b) = (b.val : ℤ) + 1 + 2 := by
      unfold HA
      rw [hb]
      simp only [site, h0, if_true]
      push_cast
      omega
    have hH0 : h0 (site r a b).1.val (site r a b).2.val = (b.val : ℤ) + 1 := by
      simp only [site, h0]
      push_cast
      omega
    have hD : DD r (site r a b) = 2*((a.val:ℤ)+1)+3*((b.val:ℤ)+1) := by
      unfold DD
      rw [dist_org]
      simp only [site]
      push_cast
      ring
    rw [hH, hH0, hD, site_diff]
    by_cases e : a = i ∧ b = j
    · obtain ⟨rfl, rfl⟩ := e
      simp [hab]
    · have ne : site r a b ≠ site r i j := by
        intro h
        apply e
        have h1 := congrArg (fun x : Pt r => x.1.val) h
        have h2 := congrArg (fun x : Pt r => x.2.val) h
        simp only [site] at h1 h2
        exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
      have e' : ¬ (a.val = i.val ∧ b.val = j.val) := fun h => e ⟨Fin.ext h.1, Fin.ext h.2⟩
      rw [if_neg e', if_neg ne]
  · have hA : HA r A v = h0 v.1.val v.2.val := by
      unfold HA
      simp [hb]
    rw [hA, sub_self]
    by_cases e : v = site r i j
    · subst e
      rw [bitAt_site] at hb
      simp [hb]
    · rw [if_neg e]

lemma decode (r : ℕ) (A : Fin r → Fin r → Bool) (i j : Fin r) :
    comb (fun l => Cost r A (probe r i j l).1 (probe r i j l).2) =
      comb (fun l => Cost r (fun _ _ => false) (probe r i j l).1 (probe r i j l).2) +
        if A i j = true then 1 else 0 := by
  have a := two_comb r A i j
  have b := two_comb r (fun _ _ => false) i j
  have c : ∑ v, Eab (HA r A v) (DD r v) (PP i j) (QQ i j) -
      ∑ v, Eab (HA r (fun _ _ => false) v) (DD r v) (PP i j) (QQ i j) =
      if A i j = true then 2 else 0 := by
    rw [← Finset.sum_sub_distrib]
    simp only [vertex_diff]
    rw [Finset.sum_ite_eq']
    simp
  split_ifs at c ⊢ <;> omega

lemma bit_ok (r : ℕ) (A : Fin r → Fin r → Bool) (i j : Fin r) :
    bit r i j (fun l => Cost r A (probe r i j l).1 (probe r i j l).2) = A i j := by
  unfold bit
  rw [decode]
  cases A i j <;> simp

lemma probe_ok (r : ℕ) (i j : Fin r) (l : Fin 6) :
    (probe r i j l).1 + (probe r i j l).2 ≤ 18*r+2 := by
  have hi := i.isLt
  have hj := j.isLt
  fin_cases l <;> simp [probe, PP, QQ] <;> omega

end Final

end PEqualNP.Outside.L_pcx_622

theorem PEqualNP.Outside.L_pcx_622 : (∀ r : ℕ, 0 < r →
  let side := 6*r+2
  let V := Fin side × Fin side
  let o : V := (0,0)
  let edge := fun u v : V => Nat.dist u.1.val v.1.val + Nat.dist u.2.val v.2.val = 1
  let proper := fun f : V → Fin 3 => ∀ u v, edge u v → f u ≠ f v
  let col := fun (f : V → Fin 3) (u : List (V × Bool)) (t : ℕ) (v : V) =>
    let h := ((u.take t).map (fun e =>
      if e.1 = v then (if e.2 then (1 : ℤ) else -1) else 0)).sum
    Fin.ofNat 3 (((((f v).val : ℤ) + 2*h) % 3).toNat)
  let legal := fun f u => ∀ t ≤ u.length, proper (col f u t)
  let zero := fun (_ _ : Fin r) => false
  ∃ (F : (Fin r → Fin r → Bool) → V → Fin 3)
    (C : (Fin r → Fin r → Bool) → ℕ → ℕ → ℕ)
    (probe : Fin r → Fin r → Fin 6 → ℕ × ℕ)
    (bit : Fin r → Fin r → (Fin 6 → ℕ) → Bool),
    (∀ A, proper (F A) ∧ F A o = 0 ∧
      (∀ v, v.1.val = 0 ∨ v.2.val = 0 ∨ v.1.val+1 = side ∨ v.2.val+1 = side →
        F A v = F zero v) ∧
      ∃ u : List (V × Bool), u.length ≤ r*r ∧ legal (F zero) u ∧
        (∀ e ∈ u, e.2 = true ∧ e.1 ≠ o) ∧ col (F zero) u u.length = F A) ∧
    (∀ A p q budget,
      (∃ u : List (V × Bool), u.length ≤ budget ∧ legal (F A) u ∧
        (u.filter (fun e => e.1 == o)).map Prod.snd =
          List.replicate p true ++ List.replicate q false) ↔ C A p q ≤ budget) ∧
    (∀ i j l, (probe i j l).1 + (probe i j l).2 ≤ 18*r+2) ∧
    ∀ i j A, bit i j (fun l => C A (probe i j l).1 (probe i j l).2) = A i j) := by
  intro r _ side V o edge proper col legal zero
  refine ⟨PEqualNP.Outside.L_pcx_622.Final.FF r, PEqualNP.Outside.L_pcx_622.Grid.Cost r,
    PEqualNP.Outside.L_pcx_622.Final.probe r, PEqualNP.Outside.L_pcx_622.Final.bit r,
    ?_, ?_, ?_, ?_⟩
  · intro A
    exact PEqualNP.Outside.L_pcx_622.Final.part1 r A
  · intro A p q budget
    exact PEqualNP.Outside.L_pcx_622.Final.cost_iff r A p q budget
  · intro i j l
    exact PEqualNP.Outside.L_pcx_622.Final.probe_ok r i j l
  · intro i j A
    exact PEqualNP.Outside.L_pcx_622.Final.bit_ok r A i j
