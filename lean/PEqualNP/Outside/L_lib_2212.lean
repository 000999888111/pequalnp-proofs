import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2212.Bank
open scoped Classical
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
variable {n m : ℕ}
abbrev Col (m : ℕ) := Fin m → Bool
def raw (x : Fin m → Fin n → Bool) (i : Fin m) := List.ofFn (x i)
def val (x : Fin m → Fin n → Bool) (gs : List Gate) (p : ℕ) : Col m :=
  fun i => ((Circuit.mk gs 0).wires (raw x i)).getD p false
def conj (f g : Col m) : Col m := fun i => f i && g i
def disj (f g : Col m) : Col m := fun i => f i || g i
theorem wirelen (gs : List Gate) (u : List Bool) : ((Circuit.mk gs 0).wires u).length=u.length+gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [Circuit.wires]
  | append_singleton gs g ih => simpa [Circuit.wires,List.foldl_append,Nat.add_assoc] using congrArg Nat.succ ih

theorem old (x : Fin m → Fin n → Bool) (gs : List Gate) (g : Gate) {p} (hp : p<n+gs.length) :
    val x (gs++[g]) p=val x gs p := by
  funext i
  have len := wirelen gs (raw x i)
  rw [show (raw x i).length=n by simp [raw]] at len
  simp only [val,Circuit.wires,List.foldl_append,List.foldl_cons,List.foldl_nil]
  change (((Circuit.mk gs 0).wires (raw x i)) ++ [_]).getD p false = _
  exact List.getD_append _ _ _ _ (by omega)

theorem fresh (x : Fin m → Fin n → Bool) (gs : List Gate) (g : Gate) (i : Fin m) :
    val x (gs++[g]) (n+gs.length) i=g.op.eval (g.inputs.map fun p => val x gs p i) := by
  have len := wirelen gs (raw x i)
  rw [show (raw x i).length=n by simp [raw]] at len
  simp only [val,Circuit.wires,List.foldl_append,List.foldl_cons,List.foldl_nil]
  change ( ((Circuit.mk gs 0).wires (raw x i)) ++ [_]).getD _ false = _
  rw [←len,List.getD_append_right _ _ _ _ (by omega)]
  simp

theorem extendBack (gs : List Gate) (g : Gate) (h : ReadsBack (n) ⟨gs,0⟩)
    (ok : ∀ p∈g.inputs,p<n+gs.length) : ReadsBack (n) ⟨gs++[g],0⟩ := by
  intro j hj p hp
  simp only [List.length_append,List.length_singleton] at hj
  by_cases hj' : j<gs.length
  · apply h j hj' p
    simpa only [gateAt,List.getD_append _ _ _ _ hj'] using hp
  · obtain rfl : j=gs.length := by omega
    apply ok
    simpa [gateAt,List.getD_append_right _ _ _ _ (le_refl _)] using hp

def Built (x : Fin m → Fin n → Bool) (k : ℕ) (S : Set (Col m)) :=
  ∃ gs : List Gate, Monotone2 ⟨gs,0⟩ ∧ ReadsBack n ⟨gs,0⟩ ∧ gs.length≤k ∧
    ∀ f∈S, ∃ p<n+gs.length, val x gs p=f
variable {x : Fin m → Fin n → Bool} {k : ℕ} {S : Set (Col m)}

theorem start : Built x 0 (Set.range (fun j : Fin n => fun i => x i j)) := by
  refine ⟨[],by simp [Monotone2],by simp [ReadsBack],by simp,?_⟩
  rintro f ⟨j,rfl⟩
  exact ⟨j,by simp,by funext i; simp [val,Circuit.wires,raw]⟩
theorem Built.relax {K : ℕ} {T : Set (Col m)} (ih : Built x k S) (sz : k≤K) (sub : T⊆S) : Built x K T := by
  obtain ⟨gs,fan,back,le,signal⟩ := ih
  exact ⟨gs,fan,back,le.trans sz,fun f hf => signal f (sub hf)⟩

theorem Built.andGate {f z : Col m} (ih : Built x k S) (hf : f∈S) (hg : z∈S) : Built x (k+1) (insert (conj f z) S) := by
  obtain ⟨gs,fan,back,sz,sig⟩ := ih
  obtain ⟨a,ha,ea⟩ := sig _ hf
  obtain ⟨b,hb,eb⟩ := sig _ hg
  let g : Gate := ⟨.and,[a,b]⟩
  refine ⟨gs++[g],?_,?_,by simpa using sz,?_⟩
  · intro j hj
    rcases List.mem_append.mp hj with oj|nj
    · exact fan j oj
    · obtain rfl : j=g := List.mem_singleton.mp nj
      simp [g]
  · apply extendBack _ _ back
    simp_all [g]
  · intro f mem
    rcases mem with rfl|mem
    · refine ⟨n+gs.length,by simp,?_⟩
      funext i; rw [fresh]; simp [g,GateOp.eval,ea,eb,conj]
    · obtain ⟨p,hp,eq⟩ := sig _ mem
      exact ⟨p,by simp; omega,(old _ _ _ hp).trans eq⟩

theorem Built.orGate {f z : Col m} (ih : Built x k S) (hf : f∈S) (hg : z∈S) : Built x (k+1) (insert (disj f z) S) := by
  obtain ⟨gs,fan,back,sz,sig⟩ := ih
  obtain ⟨a,ha,ea⟩ := sig _ hf
  obtain ⟨b,hb,eb⟩ := sig _ hg
  let g : Gate := ⟨.or,[a,b]⟩
  refine ⟨gs++[g],?_,?_,by simpa using sz,?_⟩
  · intro j hj
    rcases List.mem_append.mp hj with oj|nj
    · exact fan j oj
    · obtain rfl : j=g := List.mem_singleton.mp nj
      simp [g]
  · apply extendBack _ _ back
    simp_all [g]
  · intro f mem
    rcases mem with rfl|mem
    · refine ⟨n+gs.length,by simp,?_⟩
      funext i; rw [fresh]; simp [g,GateOp.eval,ea,eb,disj]
    · obtain ⟨p,hp,eq⟩ := sig _ mem
      exact ⟨p,by simp; omega,(old _ _ _ hp).trans eq⟩

noncomputable def Grow (x : Fin m → Fin n → Bool) (k : ℕ) (S : Set (Col m))
    (b : ℕ) (f : Col m) := ∃ T, Built x (k+b) T ∧ S⊆T ∧ f∈T

theorem batch {ι : Type} (s : Finset ι) (F : ι → Col m) (b : ℕ) (H : Built x k S)
    (make : ∀ {K T}, Built x K T → S⊆T → ∀ a∈s, Grow x K T b (F a)) :
    ∃ T, Built x (k+s.card*b) T ∧ S⊆T ∧ ∀ a∈s, F a∈T := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨S,by simpa using H,Set.Subset.rfl,by simp⟩
  | @insert a s fresh ih =>
    obtain ⟨U,hU,sub,allU⟩ := ih (fun h st i hi => make h st i (Finset.mem_insert_of_mem hi))
    obtain ⟨T,hT,ut,hit⟩ := make hU sub a (Finset.mem_insert_self _ _)
    refine ⟨T,by simpa [Finset.card_insert_of_notMem fresh,Nat.add_mul,Nat.add_assoc] using hT,sub.trans ut,?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hh
    · exact hit
    · exact ut (allU _ hh)

theorem allFold {ι : Type} (s : Finset ι) (F : ι → Col m) (H : Built x k S)
    (unit : (fun _ => true)∈S) (get : ∀ a∈s, F a∈S) :
    Grow x k S s.card (fun j => decide (∀ a∈s, F a j=true)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨S,by simpa using H,Set.Subset.rfl,by simpa using unit⟩
  | @insert a s fr ih =>
    obtain ⟨T,h,st,ft⟩ := ih (fun a ha => get a (Finset.mem_insert_of_mem ha))
    have g := Built.andGate h (st (get a (Finset.mem_insert_self _ _))) ft
    refine ⟨_,by simpa [Finset.card_insert_of_notMem fr,Nat.add_assoc] using g,st.trans (Set.subset_insert _ _),?_⟩
    apply Set.mem_insert_iff.mpr; left
    funext j
    simp [conj, Bool.decide_and]

theorem anyFold {ι : Type} (s : Finset ι) (F : ι → Col m) (H : Built x k S)
    (unit : (fun _ => false)∈S) (get : ∀ a∈s, F a∈S) :
    Grow x k S s.card (fun j => decide (∃ a∈s, F a j=true)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨S,by simpa using H,Set.Subset.rfl,by simpa using unit⟩
  | @insert a s fr ih =>
    obtain ⟨T,h,st,ft⟩ := ih (fun a ha => get a (Finset.mem_insert_of_mem ha))
    have g := Built.orGate h (st (get a (Finset.mem_insert_self _ _))) ft
    refine ⟨_,by simpa [Finset.card_insert_of_notMem fr,Nat.add_assoc] using g,st.trans (Set.subset_insert _ _),?_⟩
    apply Set.mem_insert_iff.mpr; left
    funext j
    simp [disj, Bool.decide_or]

end PEqualNP.Outside.L_lib_2212.Bank

namespace PEqualNP.Outside.L_lib_2212

def UnitStep (a b : Int) : Prop := b = a + 1 ∨ b = a - 1

def Walk (p : Nat → Int) (n : Nat) : Prop := ∀ i < n, UnitStep (p i) (p (i+1))

theorem walkSpan {p : Nat → Int} {n : Nat} (hp : Walk p n) {i j : Nat} (hij : i ≤ j)
    (hj : j ≤ n) : p i - ((j:Int)-i) ≤ p j ∧ p j ≤ p i + ((j:Int)-i) ∧
    (p j - p i - (j:Int) + i) % 2 = 0 := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    simp
  | succ j ih =>
    by_cases eq : i = j+1
    · subst i
      simp
    · obtain ⟨lo,hi,par⟩ := ih (by omega) (by omega)
      rcases hp j (by omega) with next|next <;> omega

def cone (w h : Nat) (B T L R : Nat → Int) (x y : Nat) : Int :=
  max (max (B x - y) (T x - ((h:Int)-y)))
      (max (L y - x) (R y - ((w:Int)-x)))

structure Frame (w h : Nat) (B T L R : Nat → Int) : Prop where
  bottom : Walk B w
  top : Walk T w
  left : Walk L h
  right : Walk R h
  bl : B 0 = L 0
  br : B w = R 0
  tl : T 0 = L h
  tr : T w = R h
  vertical : ∀ x ≤ w, B x - h ≤ T x ∧ T x ≤ B x + h
  horizontal : ∀ y ≤ h, L y - w ≤ R y ∧ R y ≤ L y + w

theorem cone_bottom {w h B T L R} (F : Frame w h B T L R) {x : Nat} (hx : x ≤ w) :
    cone w h B T L R x 0 = B x := by
  obtain ⟨_,ht⟩ := F.vertical x hx
  obtain ⟨hl,_,_⟩ := walkSpan F.bottom (Nat.zero_le x) hx
  obtain ⟨_,hr,_⟩ := walkSpan F.bottom hx (Nat.le_refl w)
  have bl := F.bl
  have br := F.br
  unfold cone
  omega

theorem cone_top {w h B T L R} (F : Frame w h B T L R) {x : Nat} (hx : x ≤ w) :
    cone w h B T L R x h = T x := by
  obtain ⟨hb,_⟩ := F.vertical x hx
  obtain ⟨hl,_,_⟩ := walkSpan F.top (Nat.zero_le x) hx
  obtain ⟨_,hr,_⟩ := walkSpan F.top hx (Nat.le_refl w)
  have tl := F.tl
  have tr := F.tr
  unfold cone
  omega

theorem cone_left {w h B T L R} (F : Frame w h B T L R) {y : Nat} (hy : y ≤ h) :
    cone w h B T L R 0 y = L y := by
  obtain ⟨_,hr⟩ := F.horizontal y hy
  obtain ⟨hb,_,_⟩ := walkSpan F.left (Nat.zero_le y) hy
  obtain ⟨_,ht,_⟩ := walkSpan F.left hy (Nat.le_refl h)
  have bl := F.bl
  have tl := F.tl
  unfold cone
  omega

theorem cone_right {w h B T L R} (F : Frame w h B T L R) {y : Nat} (hy : y ≤ h) :
    cone w h B T L R w y = R y := by
  obtain ⟨hl,_⟩ := F.horizontal y hy
  obtain ⟨hb,_,_⟩ := walkSpan F.right (Nat.zero_le y) hy
  obtain ⟨_,ht,_⟩ := walkSpan F.right hy (Nat.le_refl h)
  have br := F.br
  have tr := F.tr
  unfold cone
  omega

private theorem maxUnit {a b c d : Int} (hpar : (a-c) % 2=0)
    (hab : UnitStep a b) (hcd : UnitStep c d) : UnitStep (max a c) (max b d) := by
  rcases hab with hab|hab <;> rcases hcd with hcd|hcd <;> unfold UnitStep <;> omega

private theorem maxParity {a b p : Int} (ha : (a-p) % 2=0) (hb : (b-p) % 2=0) :
    (max a b-p) % 2=0 := by rcases max_choice a b with h|h <;> simpa only [h] using (by assumption : _)

theorem fourUnit {a b c d a' b' c' d' p : Int}
    (pa : (a-p) % 2=0) (pb : (b-p) % 2=0) (pc : (c-p) % 2=0) (pd : (d-p) % 2=0)
    (sa : UnitStep a a') (sb : UnitStep b b') (sc : UnitStep c c') (sd : UnitStep d d') :
    UnitStep (max (max a b) (max c d)) (max (max a' b') (max c' d')) := by
  have e := maxParity pa pb
  have f := maxParity pc pd
  exact maxUnit (by omega) (maxUnit (by omega) sa sb) (maxUnit (by omega) sc sd)

theorem coneParity {w h B T L R} (F : Frame w h B T L R) {x y : Nat} (hx : x ≤ w)
    (hy : y ≤ h) :
    let p := B 0 + x + y
    (B x-y-p) % 2=0 ∧ (T x-((h:Int)-y)-p) % 2=0 ∧
    (L y-x-p) % 2=0 ∧ (R y-((w:Int)-x)-p) % 2=0 := by
  obtain ⟨_,_,bp⟩ := walkSpan F.bottom (Nat.zero_le x) hx
  obtain ⟨_,_,bw⟩ := walkSpan F.bottom (Nat.zero_le w) le_rfl
  obtain ⟨_,_,tp⟩ := walkSpan F.top (Nat.zero_le x) hx
  obtain ⟨_,_,lp⟩ := walkSpan F.left (Nat.zero_le y) hy
  obtain ⟨_,_,lh⟩ := walkSpan F.left (Nat.zero_le h) le_rfl
  obtain ⟨_,_,rp⟩ := walkSpan F.right (Nat.zero_le y) hy
  have bl := F.bl
  have br := F.br
  have tl := F.tl
  dsimp
  omega

theorem cone_east {w h B T L R} (F : Frame w h B T L R) {x y : Nat} (hx : x < w)
    (hy : y ≤ h) : UnitStep (cone w h B T L R x y) (cone w h B T L R (x+1) y) := by
  obtain ⟨pa,pb,pc,pd⟩ := coneParity F (Nat.le_of_lt hx) hy
  apply fourUnit pa pb pc pd
  · rcases F.bottom x hx with s|s <;> unfold UnitStep <;> omega
  · rcases F.top x hx with s|s <;> unfold UnitStep <;> omega
  · unfold UnitStep; omega
  · unfold UnitStep; omega

theorem cone_north {w h B T L R} (F : Frame w h B T L R) {x y : Nat} (hx : x ≤ w)
    (hy : y < h) : UnitStep (cone w h B T L R x y) (cone w h B T L R x (y+1)) := by
  obtain ⟨pa,pb,pc,pd⟩ := coneParity F hx (Nat.le_of_lt hy)
  apply fourUnit pa pb pc pd
  · unfold UnitStep; omega
  · unfold UnitStep; omega
  · rcases F.left y hy with s|s <;> unfold UnitStep <;> omega
  · rcases F.right y hy with s|s <;> unfold UnitStep <;> omega

end PEqualNP.Outside.L_lib_2212

namespace PEqualNP.Outside.L_lib_2212

def step (u v : Fin 3) : Int := if (u.val + 1) % 3 = v.val then 1 else -1

theorem squareFlat : ∀ a b c d : Fin 3, a ≠ b → a ≠ c → b ≠ d → c ≠ d →
    step a b + step b d = step a c + step c d := by decide

theorem stepColor : ∀ a b : Fin 3, a ≠ b → ((a.val : Int) + step a b) % 3 = b.val := by decide

theorem stepUnit (a b : Fin 3) : step a b = 1 ∨ step a b = -1 := by
  unfold step
  split <;> simp_all

def line (f : Nat → Fin 3) (start len : Nat) : Int :=
  ∑ t ∈ Finset.range len, step (f (start+t)) (f (start+t+1))

theorem line_succ (f : Nat → Fin 3) (a n : Nat) :
    line f a (n+1) = line f a n + step (f (a+n)) (f (a+n+1)) := by
  simp [line, Finset.sum_range_succ]

theorem line_telescopes {f : Nat → Fin 3} {p : Nat → Int} {a n : Nat}
    (edge : ∀ i < n, p (a+i+1) = p (a+i) + step (f (a+i)) (f (a+i+1))) :
    line f a n = p (a+n) - p a := by
  induction n with
  | zero => simp [line]
  | succ n ih =>
    rw [line_succ, ih (fun i hi => edge i (by omega))]
    have h := edge n (by omega)
    rw [show a+(n+1) = a+n+1 by omega]
    omega

theorem line_color {f : Nat → Fin 3} (a : Nat) (base : Int) (hb : base % 3 = (f a).val)
    {n : Nat} (hp : ∀ i < n, f (a+i) ≠ f (a+i+1)) :
    (base + line f a n) % 3 = (f (a+n)).val := by
  induction n with
  | zero => simpa [line] using hb
  | succ n ih =>
    rw [line_succ]
    have prev := ih (fun i hi => hp i (by omega))
    have nxt := stepColor _ _ (hp n (by omega))
    rw [show a+(n+1) = a+n+1 by omega]
    omega

def color (v : Int) : Fin 3 := ⟨(v % 3).toNat, by omega⟩

theorem step_of_height {a b : Int} (hab : UnitStep a b) :
    color a ≠ color b ∧ step (color a) (color b) = b-a := by
  unfold UnitStep at hab
  unfold color step
  rcases hab with h|h <;> subst b <;> constructor
  all_goals try (intro same; have hx := congrArg Fin.val same; dsimp at hx; omega)
  all_goals dsimp; split <;> omega

theorem wind_offsets {f : Nat → Nat → Fin 3} {p q : Nat → Int} {a b Y Z : Nat}
    (hab : a ≤ b) {ka kb : Int}
    (bottom : ∀ i < b-a, p (a+i+1) = p (a+i) + step (f (a+i) Y) (f (a+i+1) Y))
    (top : ∀ i < b-a, q (a+i+1) = q (a+i) + step (f (a+i) Z) (f (a+i+1) Z))
    (left : line (f a) Y (Z-Y) = q a + ka - p a)
    (right : line (f b) Y (Z-Y) = q b + kb - p b) :
    (∑ t ∈ Finset.range (b-a), (step (f (a+t) Y) (f (a+t+1) Y) -
                                step (f (a+t) Z) (f (a+t+1) Z))) +
    (∑ t ∈ Finset.range (Z-Y), (step (f b (Y+t)) (f b (Y+t+1)) -
                                step (f a (Y+t)) (f a (Y+t+1)))) = kb-ka := by
  have bot := line_telescopes (f := fun x => f x Y) bottom
  have upper := line_telescopes (f := fun x => f x Z) top
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have he : a + (b-a) = b := by omega
  simp only [he] at bot upper
  change line (fun x => f x Y) a (b-a) - line (fun x => f x Z) a (b-a) +
    (line (f b) Y (Z-Y) - line (f a) Y (Z-Y)) = kb-ka
  omega

end PEqualNP.Outside.L_lib_2212

namespace PEqualNP.Outside.L_lib_2212

theorem line_bounds (f : Nat → Fin 3) (a n : Nat) :
    -(n:Int) ≤ line f a n ∧ line f a n ≤ n ∧ (line f a n - n) % 2 = 0 := by
  induction n with
  | zero => simp [line]
  | succ n ih =>
    rw [line_succ]
    rcases stepUnit (f (a+n)) (f (a+n+1)) with t|t <;> omega

theorem line_append (f : Nat → Fin 3) (a n d : Nat) :
    line f a (n+d) = line f a n + line f (a+n) d := by
  induction d with
  | zero => simp [line]
  | succ d ih =>
    rw [Nat.add_succ, line_succ, ih, line_succ]
    simp [Nat.add_assoc, Int.add_assoc]

theorem stripFlux {f : Nat → Nat → Fin 3} {x Y d : Nat}
    (squares : ∀ i < d,
      step (f x (Y+i)) (f (x+1) (Y+i)) +
        step (f (x+1) (Y+i)) (f (x+1) (Y+i+1)) =
      step (f x (Y+i)) (f x (Y+i+1)) +
        step (f x (Y+i+1)) (f (x+1) (Y+i+1))) :
    line (f (x+1)) Y d - line (f x) Y d =
      step (f x (Y+d)) (f (x+1) (Y+d)) - step (f x Y) (f (x+1) Y) := by
  induction d with
  | zero => simp [line]
  | succ d ih =>
    rw [line_succ, line_succ, show Y+(d+1) = Y+d+1 by omega]
    have prev := ih (fun i hi => squares i (by omega))
    have cell := squares d (by omega)
    omega

def rowHeight (f : Nat → Nat → Fin 3) (y x : Nat) : Int :=
  (f 0 0).val + line (f 0) 0 y + line (fun x => f x y) 0 x

def offset (f : Nat → Nat → Fin 3) (Y Z x : Nat) : Int :=
  line (f x) Y (Z-Y) + rowHeight f Y x - rowHeight f Z x

theorem rowHeight_east (f : Nat → Nat → Fin 3) (y x : Nat) :
    rowHeight f y (x+1) = rowHeight f y x + step (f x y) (f (x+1) y) := by
  simp [rowHeight, line_succ, Int.add_assoc]

theorem rowHeight_bound (f : Nat → Nat → Fin 3) (y x : Nat) :
    -((x:Int)+y) ≤ rowHeight f y x ∧ rowHeight f y x ≤ 2+x+y := by
  have l := line_bounds (f 0) 0 y
  have r := line_bounds (fun t => f t y) 0 x
  have small := (f 0 0).isLt
  unfold rowHeight
  omega

theorem rowHeight_color {f : Nat → Nat → Fin 3} {y x : Nat}
    (left : ∀ t < y, f 0 t ≠ f 0 (t+1))
    (row : ∀ i < x, f i y ≠ f (i+1) y) : (rowHeight f y x) % 3 = (f x y).val := by
  have l := line_color (f := f 0) 0 (f 0 0).val (by have := (f 0 0).isLt; omega)
    (n := y) (fun t ht => by simpa using left t ht)
  have r := line_color (f := fun i => f i y) 0 ((f 0 0).val + line (f 0) 0 y)
    (by simpa using l) (n := x) (fun i hi => by simpa using row i hi)
  simpa [rowHeight] using r

theorem offset_zero (f : Nat → Nat → Fin 3) {Y Z : Nat} (hyz : Y ≤ Z) :
    offset f Y Z 0 = 0 := by
  have h := line_append (f 0) 0 Y (Z-Y)
  rw [show Y+(Z-Y)=Z by omega] at h
  simp only [Nat.zero_add] at h
  unfold offset rowHeight
  simp only [line,Finset.range_zero,Finset.sum_empty,Int.add_zero] at *
  omega

theorem offset_range (f : Nat → Nat → Fin 3) {W H Y Z x : Nat}
    (hx : x ≤ W) (hyz : Y ≤ Z) (hz : Z ≤ H) :
    -(3*((W:Int)+H+2)) ≤ offset f Y Z x ∧ offset f Y Z x ≤ 3*((W:Int)+H+2) := by
  have l := line_bounds (f x) Y (Z-Y)
  have p := rowHeight_bound f Y x
  have q := rowHeight_bound f Z x
  unfold offset
  omega

theorem offset_six {f : Nat → Nat → Fin 3} {Y Z x : Nat} (hyz : Y ≤ Z)
    (lower : (rowHeight f Y x) % 3=(f x Y).val) (upper : (rowHeight f Z x) % 3=(f x Z).val)
    (vertical : ∀ i < Z-Y, f x (Y+i) ≠ f x (Y+i+1)) : (offset f Y Z x) % 6=0 := by
  have l := line_color (f := f x) Y (rowHeight f Y x) lower vertical
  rw [show Y+(Z-Y)=Z by omega] at l
  have bp := (line_bounds (f 0) 0 Y).2.2
  have bq := (line_bounds (fun i => f i Y) 0 x).2.2
  have tp := (line_bounds (f 0) 0 Z).2.2
  have tq := (line_bounds (fun i => f i Z) 0 x).2.2
  have cp := (line_bounds (f x) Y (Z-Y)).2.2
  unfold offset rowHeight at *
  omega

theorem offset_east {f : Nat → Nat → Fin 3} {Y Z x : Nat} (hyz : Y ≤ Z)
    (east : ∀ y, Y ≤ y → y ≤ Z → f x y ≠ f (x+1) y)
    (up₁ : ∀ y, Y ≤ y → y < Z → f x y ≠ f x (y+1))
    (up₂ : ∀ y, Y ≤ y → y < Z → f (x+1) y ≠ f (x+1) (y+1)) :
    offset f Y Z (x+1) = offset f Y Z x := by
  have flux := stripFlux (f := f) (x := x) (Y := Y) (d := Z-Y) (by
    intro i hi
    exact squareFlat _ _ _ _ (east _ (by omega) (by omega)) (up₁ _ (by omega) (by omega))
      (up₂ _ (by omega) (by omega)) (east _ (by omega) (by omega)))
  rw [show Y+(Z-Y)=Z by omega] at flux
  unfold offset
  rw [rowHeight_east,rowHeight_east]
  omega

theorem offset_interval {f : Nat → Nat → Fin 3} {Y Z a b : Nat}
    (east : ∀ x, a ≤ x → x < b → offset f Y Z (x+1) = offset f Y Z x) {x : Nat}
    (ha : a ≤ x) (hb : x ≤ b) : offset f Y Z x = offset f Y Z a := by
  induction x with
  | zero => have hh : a = 0 := by omega
            subst a
            rfl
  | succ x ih =>
    rcases Nat.eq_or_lt_of_le ha with eq|lt
    · rw [eq]
    · exact (east x (by omega) (by omega)).trans (ih (by omega) (by omega))

theorem postedWind_offset (f : Nat → Nat → Fin 3) {a b Y Z : Nat} (hab : a ≤ b) :
    (∑ t ∈ Finset.range (b-a), (step (f (a+t) Y) (f (a+t+1) Y) -
                                step (f (a+t) Z) (f (a+t+1) Z))) +
    (∑ t ∈ Finset.range (Z-Y), (step (f b (Y+t)) (f b (Y+t+1)) -
                                step (f a (Y+t)) (f a (Y+t+1)))) =
      offset f Y Z b - offset f Y Z a := by
  apply wind_offsets (p := rowHeight f Y) (q := rowHeight f Z) hab
  · intro i _; exact rowHeight_east f Y (a+i)
  · intro i _; exact rowHeight_east f Z (a+i)
  · unfold offset; omega
  · unfold offset; omega

end PEqualNP.Outside.L_lib_2212

namespace PEqualNP.Outside.L_lib_2212

structure Side (h : Nat) (l u : Int) (s : Nat → Int) : Prop where
  start : s 0 = l
  finish : s h = u
  path : Walk s h

def flank (h : Nat) (l u : Int) (y : Nat) : Int := max (l-y) (u-((h:Int)-y))

theorem flank_side {h : Nat} {l u : Int} (lo : l-h ≤ u) (hi : u ≤ l+h)
    (par : (u-l-h) % 2=0) : Side h l u (flank h l u) := by
  refine ⟨by unfold flank; omega,by unfold flank; omega,?_⟩
  intro i _
  unfold flank UnitStep
  omega

def farSide (w h : Nat) (l u : Int) (near : Nat → Int) (y : Nat) : Int :=
  max (flank h l u y) (near y - w)

theorem complete_side {w h : Nat} {l u a b : Int} {near : Nat → Int}
    (side : Side h a b near) (lo : l-h ≤ u) (hi : u ≤ l+h) (par : (u-l-h) % 2=0)
    (lowWidth : a-w ≤ l ∧ l ≤ a+w) (upWidth : b-w ≤ u ∧ u ≤ b+w)
    (pairParity : (l-a-w) % 2=0) :
    Side h l u (farSide w h l u near) ∧
      ∀ y ≤ h, near y - w ≤ farSide w h l u near y ∧ farSide w h l u near y ≤ near y + w := by
  have free := flank_side lo hi par
  constructor
  · constructor
    · unfold farSide; rw [free.start,side.start]; omega
    · unfold farSide; rw [free.finish,side.finish]; omega
    · intro i hi
      have nearParity := (walkSpan side.path (Nat.zero_le i) (Nat.le_of_lt hi)).2.2
      have freeParity := (walkSpan free.path (Nat.zero_le i) (Nat.le_of_lt hi)).2.2
      rw [side.start] at nearParity
      rw [free.start] at freeParity
      have sa := free.path i hi
      have sb := side.path i hi
      unfold farSide UnitStep at *
      rcases sa with er|er <;> rcases sb with el|el <;> omega
  · intro y hy
    have bot := (walkSpan side.path (Nat.zero_le y) hy).1
    have top := (walkSpan side.path hy (Nat.le_refl h)).2.1
    rw [side.start] at bot
    rw [side.finish] at top
    unfold farSide flank
    omega

theorem finishFrame {w h : Nat} {B T : Nat → Int} (wb : Walk B w) (wt : Walk T w)
    (vertical : ∀ x ≤ w, B x - h ≤ T x ∧ T x ≤ B x + h)
    (par : (T 0 - B 0 - h) % 2=0) (L R : Nat → Int) (useL useR : Prop)
    (left : useL → Side h (B 0) (T 0) L) (right : useR → Side h (B w) (T w) R)
    (horizontal : useL → useR → ∀ y ≤ h, L y - w ≤ R y ∧ R y ≤ L y + w) :
    ∃ L' R', Frame w h B T L' R' ∧ (useL → L'=L) ∧ (useR → R'=R) := by
  classical
  obtain ⟨bb,bt,bp⟩ := walkSpan wb (Nat.zero_le w) le_rfl
  obtain ⟨tb,tt,tp⟩ := walkSpan wt (Nat.zero_le w) le_rfl
  have hp : (((T w : Int) - B w - h) % 2)=0 := by omega
  have mk : ∀ l r, Side h (B 0) (T 0) l → Side h (B w) (T w) r →
      (∀ y ≤ h, l y - w ≤ r y ∧ r y ≤ l y + w) → Frame w h B T l r := by
    intro l r ls rs width
    exact ⟨wb,wt,ls.path,rs.path,ls.start.symm,rs.start.symm,ls.finish.symm,rs.finish.symm,vertical,width⟩
  by_cases r : useR
  · by_cases l : useL
    · exact ⟨L,R,mk _ _ (left l) (right r) (horizontal l r),fun _ => rfl,fun _ => rfl⟩
    · obtain ⟨ls,hs⟩ := complete_side (w:=w) (l:=B 0) (u:=T 0) (right r) (vertical 0 (by omega)).1
        (vertical 0 (by omega)).2 par (by omega) (by omega) (by omega)
      exact ⟨_,R,mk _ _ ls (right r) (fun y hy => by obtain ⟨lb,ub⟩ := hs y hy; omega),
        fun h => (l h).elim,fun _ => rfl⟩
  · let l' := if useL then L else flank h (B 0) (T 0)
    have ls : Side h (B 0) (T 0) l' := by
      by_cases l : useL
      · simpa [l',l] using left l
      · simpa [l',l] using flank_side (vertical 0 (by omega)).1 (vertical 0 (by omega)).2 par
    obtain ⟨rs,hs⟩ := complete_side (w:=w) (l:=B w) (u:=T w) ls (vertical w le_rfl).1 (vertical w le_rfl).2 hp
      (by omega) (by omega) (by omega)
    exact ⟨l',_,mk _ _ ls rs hs,fun l => by simp [l',l],fun h => (r h).elim⟩

end PEqualNP.Outside.L_lib_2212

namespace PEqualNP.Outside.L_lib_2212

def Patch (w h : Nat) (B T : Nat → Int) (left right : Nat → Int → Prop) : Prop :=
  ∃ v : Nat → Nat → Int,
    (∀ y ≤ h, Walk (fun x => v x y) w) ∧ (∀ x ≤ w, Walk (v x) h) ∧
    (∀ x ≤ w, v x 0 = B x ∧ v x h = T x) ∧
    ∀ y ≤ h, left y (v 0 y) ∧ right y (v w y)

def Boundary (w h : Nat) (B T : Nat → Int) (useL useR : Prop)
    (left right : Nat → Int → Prop) : Prop :=
  Walk B w ∧ Walk T w ∧ (∀ x ≤ w, B x - h ≤ T x ∧ T x ≤ B x + h) ∧
    (T 0 - B 0 - h) % 2=0 ∧ ∃ L R : Nat → Int,
    (useL → Side h (B 0) (T 0) L ∧ ∀ y ≤ h, left y (L y)) ∧
    (useR → Side h (B w) (T w) R ∧ ∀ y ≤ h, right y (R y)) ∧
    (useL → useR → ∀ y ≤ h, L y - w ≤ R y ∧ R y ≤ L y + w)

theorem boundary_iff_patch {w h : Nat} {B T : Nat → Int} {useL useR : Prop}
    {left right : Nat → Int → Prop} :
    Boundary w h B T useL useR left right ↔
      Patch w h B T (fun y v => useL → left y v) (fun y v => useR → right y v) := by
  constructor
  · rintro ⟨wb,wt,vert,par,L,R,l,r,both⟩
    obtain ⟨L',R',frame,el,er⟩ := finishFrame wb wt vert par L R useL useR
      (fun hl => (l hl).1) (fun hr => (r hr).1) both
    refine ⟨cone w h B T L' R',fun y hy x hx => cone_east frame hx hy,
      fun x hx y hy => cone_north frame hx hy,fun x hx => ⟨cone_bottom frame hx,cone_top frame hx⟩,?_⟩
    intro y hy
    constructor
    · intro hl; rw [cone_left frame hy,el hl]; exact (l hl).2 y hy
    · intro hr; rw [cone_right frame hy,er hr]; exact (r hr).2 y hy
  · rintro ⟨v,rows,cols,ends,menus⟩
    have walkB : Walk B w := by
      intro x hx
      rw [←(ends x (by omega)).1,←(ends (x+1) (by omega)).1]
      exact rows 0 (by omega) x hx
    have walkT : Walk T w := by
      intro x hx
      rw [←(ends x (by omega)).2,←(ends (x+1) (by omega)).2]
      exact rows h le_rfl x hx
    have span (x) (hx : x ≤ w) :
        B x - h ≤ T x ∧ T x ≤ B x + h ∧ (T x - B x - h) % 2=0 := by
      have hs := walkSpan (cols x hx) (Nat.zero_le h) le_rfl
      rw [(ends x hx).1,(ends x hx).2] at hs
      simpa using hs
    refine ⟨walkB,walkT,fun x hx => ⟨(span x hx).1,(span x hx).2.1⟩,
      (span 0 (by omega)).2.2,v 0,v w,?_,?_,?_⟩
    · intro hl
      exact ⟨⟨(ends 0 (by omega)).1,(ends 0 (by omega)).2,cols 0 (by omega)⟩,
        fun y hy => (menus y hy).1 hl⟩
    · intro hr
      exact ⟨⟨(ends w le_rfl).1,(ends w le_rfl).2,cols w le_rfl⟩,
        fun y hy => (menus y hy).2 hr⟩
    · intro _ _ y hy
      obtain ⟨l,r,_⟩ := walkSpan (rows y hy) (Nat.zero_le w) le_rfl
      simpa using And.intro l r

end PEqualNP.Outside.L_lib_2212

namespace PEqualNP.Outside.L_lib_2212

structure Layout (W H Y Z n : Nat) (L R : Fin (n+1) → Nat) : Prop where
  nonzero : 0<n
  basePositive : 0<Y
  tall : Y+2≤Z
  upper : Z<H
  left : L 0=0
  right : R (Fin.last n)=W
  width : ∀ j, L j ≤ R j
  gap : ∀ j : Fin n, R j.castSucc+2 ≤ L j.succ

abbrev Coloring := Nat → Nat → Fin 3
def bridge {n} (L R : Fin (n+1) → Nat) (j : Fin (n+1)) (x : Nat) := L j ≤ x ∧ x ≤ R j

def mesh {n} (W H Y Z : Nat) (L R : Fin (n+1) → Nat) (x y : Nat) :=
  x ≤ W ∧ y ≤ H ∧ (y ≤ Y ∨ Z ≤ y ∨ ∃ j, bridge L R j x)

def rectOk (f : Coloring) (a b c d : Nat) :=
  (∀ x, a≤x → x<b → ∀ y, c≤y → y≤d → f x y ≠ f (x+1) y) ∧
  (∀ x, a≤x → x≤b → ∀ y, c≤y → y<d → f x y ≠ f x (y+1))

def meshOk {n} (f : Coloring) (W H Y Z : Nat) (L R : Fin (n+1) → Nat) :=
  ∀ x y, mesh W H Y Z L R x y →
    (mesh W H Y Z L R (x+1) y → f x y ≠ f (x+1) y) ∧
    (mesh W H Y Z L R x (y+1) → f x y ≠ f x (y+1))

variable {W H Y Z n : Nat} {L R : Fin (n+1) → Nat}

theorem Layout.ordered (D : Layout W H Y Z n L R) {i j : Fin (n+1)} (lt : i<j) :
    R i+2 ≤ L j := by
  have mono : Monotone L := Fin.monotone_iff_le_succ.mpr (fun t =>
    (D.width _).trans (by have := D.gap t; omega))
  have hi : i.val<n := by have hj := j.isLt; change i.val < j.val at lt; omega
  let k : Fin n := ⟨i.val,hi⟩
  have e : k.castSucc=i := by apply Fin.ext; rfl
  have le : k.succ≤j := by change i.val+1≤j.val; exact lt
  have s := Nat.le_trans (D.gap k) (mono le)
  rwa [e] at s

theorem Layout.bound (D : Layout W H Y Z n L R) (i : Fin (n+1)) : R i ≤ W := by
  by_cases eq : i=Fin.last n
  · rw [eq,D.right]
  · have lt : i<Fin.last n := lt_of_le_of_ne (Fin.le_last i) eq
    have sep := D.ordered lt
    have last := D.width (Fin.last n)
    rw [D.right] at last
    omega

theorem Layout.unique (D : Layout W H Y Z n L R) {x y : Nat} {i j : Fin (n+1)}
    (a : bridge L R i x) (b : bridge L R j y) (xy : x≤y+1) (yx : y≤x+1) : i=j := by
  rcases lt_trichotomy i j with lt|eq|gt
  · have h := D.ordered lt; obtain ⟨_,hi⟩ := a; obtain ⟨lo,_⟩ := b; omega
  · exact eq
  · have h := D.ordered gt; obtain ⟨lo,_⟩ := a; obtain ⟨_,hi⟩ := b; omega

noncomputable def glued (Y Z : Nat) (L R : Fin (n+1) → Nat) (lower upper : Coloring)
    (mid : Fin (n+1) → Coloring) (x y : Nat) : Fin 3 := by
  classical
  exact if y≤Y then lower x y else if Z≤y then upper x y else
    if h : ∃ j, bridge L R j x then mid h.choose x y else 0

theorem glue_mesh (D : Layout W H Y Z n L R) (low up : Coloring) (mid : Fin (n+1) → Coloring)
    (lower : rectOk low 0 W 0 Y) (upper : rectOk up 0 W Z H)
    (middle : ∀ j, rectOk (mid j) (L j) (R j) Y Z)
    (baseSeam : ∀ j x, bridge L R j x → mid j x Y = low x Y)
    (topSeam : ∀ j x, bridge L R j x → mid j x Z = up x Z) :
    let f := glued Y Z L R low up mid
    meshOk f W H Y Z L R ∧ (∀ x y, y≤Y → f x y=low x y) ∧
      (∀ x y, Z≤y → f x y=up x y) ∧
      ∀ j x y, bridge L R j x → Y≤y → y≤Z → f x y=mid j x y := by
  classical
  let f := glued Y Z L R low up mid
  have tall := D.tall
  have hlow (x y : Nat) (hy : y≤Y) : f x y=low x y := by simp [f,glued,hy]
  have hup (x y : Nat) (hy : Z≤y) : f x y=up x y := by simp [f,glued,hy,show ¬y≤Y by omega]
  have hmid (j) (x y : Nat) (bx : bridge L R j x) (yl : Y≤y) (yu : y≤Z) :
      f x y = mid j x y := by
    by_cases ly : y≤Y
    · have ey : y=Y := by omega
      subst y; exact (hlow x Y le_rfl).trans (baseSeam j x bx).symm
    by_cases uy : Z≤y
    · have ey : y=Z := by omega
      subst y; exact (hup x Z le_rfl).trans (topSeam j x bx).symm
    have ex : ∃ i, bridge L R i x := ⟨j,bx⟩
    have eq : ex.choose = j := D.unique ex.choose_spec bx (by omega) (by omega)
    simp [f,glued,ly,uy,ex,eq]
  refine ⟨?_,hlow,hup,hmid⟩
  change meshOk f W H Y Z L R
  intro x y hxy
  obtain ⟨xw,yh,area⟩ := hxy
  constructor
  · rintro ⟨xw',_,area'⟩
    by_cases l : y≤Y
    · rw [hlow x y l,hlow (x+1) y l]; exact lower.1 _ (by omega) (by omega) _ (by omega) l
    by_cases u : Z≤y
    · rw [hup x y u,hup (x+1) y u]; exact upper.1 _ (by omega) (by omega) _ u yh
    obtain ⟨i,bi⟩ := (area.resolve_left l).resolve_left u
    obtain ⟨j,bj⟩ := (area'.resolve_left l).resolve_left u
    have eq := D.unique bi bj (by omega) (by omega)
    subst j
    rw [hmid i x y bi (by omega) (by omega),hmid i (x+1) y bj (by omega) (by omega)]
    exact (middle i).1 _ bi.1 (by have := bj.2; omega) _ (by omega) (by omega)
  · rintro ⟨_,yh',area'⟩
    by_cases l : y<Y
    · rw [hlow x y (by omega),hlow x (y+1) (by omega)]
      exact lower.2 _ (by omega) xw _ (by omega) l
    by_cases u : Z≤y
    · rw [hup x y u,hup x (y+1) (by omega)]
      exact upper.2 _ (by omega) xw _ u (by omega)
    have ex : ∃ j, bridge L R j x := by
      by_cases eq : y=Y
      · exact (area'.resolve_left (by omega)).resolve_left (by omega)
      · exact (area.resolve_left (by omega)).resolve_left u
    obtain ⟨j,bj⟩ := ex
    rw [hmid j x y bj (by omega) (by omega),hmid j x (y+1) bj (by omega) (by omega)]
    exact (middle j).2 _ bj.1 bj.2 _ (by omega) (by omega)

end PEqualNP.Outside.L_lib_2212

namespace PEqualNP.Outside.L_lib_2212

def heightOk (v : Nat → Nat → Int) (a b c d : Nat) :=
  (∀ x, a≤x → x<b → ∀ y, c≤y → y≤d → UnitStep (v x y) (v (x+1) y)) ∧
  (∀ x, a≤x → x≤b → ∀ y, c≤y → y<d → UnitStep (v x y) (v x (y+1)))

def field (f : Coloring) (c x y : Nat) : Int := rowHeight f c x + line (f x) c (y-c)

theorem field_bottom (f : Coloring) (c x : Nat) : field f c x c = rowHeight f c x := by
  simp [field,line]

theorem field_top (f : Coloring) (c d x : Nat) :
    field f c x d = rowHeight f d x + offset f c d x := by unfold field offset; omega

theorem field_north (f : Coloring) {c x y : Nat} (hy : c≤y) :
    field f c x (y+1) = field f c x y + step (f x y) (f x (y+1)) := by
  unfold field
  rw [show y+1-c=(y-c)+1 by omega,line_succ,show c+(y-c)=y by omega]
  omega

theorem field_east {a b c d : Nat} {f : Coloring} (ok : rectOk f a b c d)
    {x y : Nat} (ax : a≤x) (xb : x<b) (cy : c≤y) (yd : y≤d) :
    field f c (x+1) y = field f c x y + step (f x y) (f (x+1) y) := by
  have flux := stripFlux (f:=f) (x:=x) (Y:=c) (d:=y-c) (by
    intro t ht
    exact squareFlat _ _ _ _ (ok.1 _ ax xb _ (by omega) (by omega))
      (ok.2 _ ax (by omega) _ (by omega) (by omega)) (ok.2 _ (by omega) (by omega) _ (by omega) (by omega))
      (ok.1 _ ax xb _ (by omega) (by omega)))
  rw [show c+(y-c)=y by omega] at flux
  unfold field
  rw [rowHeight_east]
  omega

theorem field_ok {a b c d : Nat} {f : Coloring} (ok : rectOk f a b c d) :
    heightOk (field f c) a b c d := by
  constructor
  · intro x ax xb y cy yd
    rw [field_east ok ax xb cy yd]
    rcases stepUnit (f x y) (f (x+1) y) with e|e <;> rw [e] <;> unfold UnitStep <;> omega
  · intro x _ _ y cy _
    rw [field_north f cy]
    rcases stepUnit (f x y) (f x (y+1)) with e|e <;> rw [e] <;> unfold UnitStep <;> omega

theorem field_color {a b c d : Nat} {f : Coloring} (ok : rectOk f a b c d)
    {x y : Nat} (ax : a≤x) (xb : x≤b) (cy : c≤y) (yd : y≤d)
    (base : (rowHeight f c x) % 3=(f x c).val) : color (field f c x y)=f x y := by
  have z := line_color (f:=f x) c (rowHeight f c x) base (n:=y-c)
    (fun t ht => ok.2 x ax xb (c+t) (by omega) (by omega))
  rw [show c+(y-c)=y by omega] at z
  apply Fin.ext
  simp [field,color,z]

theorem field_constant {a b c d : Nat} {f : Coloring} (ok : rectOk f a b c d) (cd : c≤d)
    {x : Nat} (ax : a≤x) (xb : x≤b) : offset f c d x=offset f c d a := by
  apply offset_interval (a:=a) (b:=b) _ ax xb
  intro t at' tb
  exact offset_east cd (ok.1 t at' tb) (ok.2 t at' (by omega)) (ok.2 (t+1) (by omega) (by omega))

theorem patch_of_field {a b c d : Nat} (ab : a≤b) (cd : c≤d) {f : Coloring}
    (ok : rectOk f a b c d) {left right : Nat → Int → Prop}
    (l : ∀ t ≤ d-c, left t (field f c a (c+t))) (r : ∀ t ≤ d-c, right t (field f c b (c+t))) :
    Patch (b-a) (d-c) (fun s => rowHeight f c (a+s))
      (fun s => rowHeight f d (a+s) + offset f c d a) left right := by
  have hc := field_ok ok
  use fun s t => field f c (a+s) (c+t)
  refine ⟨?_,?_,?_,?_⟩
  · intro t ht s hs
    simpa [Nat.add_assoc] using hc.1 (a+s) (by omega) (by omega) (c+t) (by omega) (by omega)
  · intro s hs t ht
    simpa [Nat.add_assoc] using hc.2 (a+s) (by omega) (by omega) (c+t) (by omega) (by omega)
  · intro s hs
    dsimp only
    rw [Nat.add_zero,show c+(d-c)=d by omega,field_bottom,field_top,field_constant ok cd (by omega) (by omega)]
    exact ⟨rfl,rfl⟩
  · intro t ht
    simpa [show a+(b-a)=b by omega] using And.intro (l t ht) (r t ht)

theorem meshOk.rect {W H Y Z n} {L R : Fin (n+1) → Nat} {f : Coloring}
    (ok : meshOk f W H Y Z L R) {a b c d : Nat}
    (included : ∀ x, a≤x → x≤b → ∀ y, c≤y → y≤d → mesh W H Y Z L R x y) :
    rectOk f a b c d := by
  constructor
  · intro x ax xb y cy yd
    exact (ok x y (included x ax (by omega) y cy yd)).1 (included _ (by omega) (by omega) _ cy yd)
  · intro x ax xb y cy yd
    exact (ok x y (included x ax xb y cy (by omega))).2 (included _ ax xb _ (by omega) (by omega))

end PEqualNP.Outside.L_lib_2212

namespace PEqualNP.Outside.L_lib_2212

theorem decodePatch {a b c d : Nat} (ab : a≤b) (cd : c≤d) {B T : Nat → Int}
    {left right : Nat → Fin 3 → Prop}
    (p : Patch (b-a) (d-c) B T (fun t h => left t (color h)) (fun t h => right t (color h))) :
    ∃ g : Coloring, rectOk g a b c d ∧
      (∀ x, a≤x → x≤b → g x c = color (B (x-a)) ∧ g x d = color (T (x-a))) ∧
      (∀ t ≤ d-c, left t (g a (c+t)) ∧ right t (g b (c+t))) ∧
      (∀ x, a≤x → x≤b → line (g x) c (d-c)=T (x-a)-B (x-a)) := by
  obtain ⟨v,row,col,ends,menus⟩ := p
  let g := fun x y => color (v (x-a) (y-c))
  refine ⟨g,⟨?_,?_⟩,?_,?_,?_⟩
  · intro x ax xb y cy yd
    dsimp [g]
    rw [show x+1-a=(x-a)+1 by omega]
    exact (step_of_height (row (y-c) (by omega) (x-a) (by omega))).1
  · intro x ax xb y cy yd
    dsimp [g]
    rw [show y+1-c=(y-c)+1 by omega]
    exact (step_of_height (col (x-a) (by omega) (y-c) (by omega))).1
  · intro x ax xb
    simp [g,(ends (x-a) (by omega)).1,(ends (x-a) (by omega)).2]
  · intro t ht
    simpa [g] using menus t ht
  · intro x ax xb
    have hz := line_telescopes (f := g x) (p := fun y => v (x-a) (y-c)) (a:=c) (n:=d-c) (by
      intro t ht
      have s := (step_of_height (col (x-a) (by omega) t ht)).2
      have z : c+t+1-c=t+1 := by omega
      simpa [g,z] using (show v (x-a) (t+1) = v (x-a) t +
        step (color (v (x-a) t)) (color (v (x-a) (t+1))) by omega))
    have e := ends (x-a) (by omega)
    simpa using hz.trans (by simp [e])

theorem line_congr {f g : Nat → Fin 3} {a d : Nat}
    (hfg : ∀ (i : Nat), a ≤ i → i ≤ a + d → f i = g i) : line f a d=line g a d := by
  unfold line
  refine Finset.sum_congr rfl (fun t ht => ?_)
  have hi := Finset.mem_range.mp ht
  rw [hfg (a+t) (by omega) (by omega),hfg (a+t+1) (by omega) (by omega)]

end PEqualNP.Outside.L_lib_2212

namespace PEqualNP.Outside.L_lib_2212

def postedWind (f : Coloring) (a b Y Z : Nat) : Int :=
  (∑ t ∈ Finset.range (b-a), (step (f (a+t) Y) (f (a+t+1) Y) - step (f (a+t) Z) (f (a+t+1) Z))) +
  (∑ t ∈ Finset.range (Z-Y), (step (f b (Y+t)) (f b (Y+t+1)) - step (f a (Y+t)) (f a (Y+t+1))))

def pinned (W H Y Z x y : Nat) := x=0 ∨ x=W ∨ y=0 ∨ y=Y ∨ y=Z ∨ y=H

abbrev Menus := Nat → Nat → Fin 3 → Prop

def feasible {n} (W H Y Z : Nat) (L R : Fin (n+1) → Nat) (A : Menus) (U : Fin n → Int → Prop) :=
  ∃ f : Coloring, meshOk f W H Y Z L R ∧
    (∀ x≤W, ∀ y≤H, pinned W H Y Z x y → A x y (f x y)) ∧
    ∀ j : Fin n, U j (postedWind f (R j.castSucc) (L j.succ) Y Z)

def checkPanel (v : Nat → Nat → Int) (A : Menus) (W a b c d : Nat) (k : Int) :=
  Boundary (b-a) (d-c) (fun s => v c (a+s)) (fun s => v d (a+s)+k) (a=0) (b=W)
    (fun t l => A a (c+t) (color l)) (fun t r => A b (c+t) (color r))

def rimRows (H Y Z y : Nat) := y=0 ∨ y=Y ∨ y=Z ∨ y=H

structure Certificate {n : Nat} (W H Y Z : Nat) (L R : Fin (n+1) → Nat) (A : Menus)
    (U : Fin n → Int → Prop) (v : Nat → Nat → Int) (k : Fin (n+1) → Int) : Prop where
  rowMenu : ∀ y, rimRows H Y Z y → ∀ x≤W, A x y (color (v y x))
  rowBound : ∀ y, rimRows H Y Z y → ∀ x≤W, -((W:Int)+H+2) ≤ v y x ∧ v y x ≤ (W:Int)+H+2
  shiftBound : ∀ j, -(3*((W:Int)+H+2)) ≤ k j ∧ k j ≤ 3*((W:Int)+H+2)
  shiftSix : ∀ j, (k j) % 6=0
  shiftStart : k 0=0
  bottom : checkPanel v A W 0 W 0 Y 0
  top : checkPanel v A W 0 W Z H 0
  middle : ∀ j, checkPanel v A W (L j) (R j) Y Z (k j)
  menu : ∀ j : Fin n, U j (k j.succ - k j.castSucc)

theorem encode_grid {W H Y Z n : Nat} {L R : Fin (n+1) → Nat} (D : Layout W H Y Z n L R)
    {A : Menus} {U : Fin n → Int → Prop} (feas : feasible W H Y Z L R A U) :
    ∃ v k, Certificate W H Y Z L R A U v k := by
  obtain ⟨f,ok,menus,wind⟩ := feas
  have tall := D.tall
  have upper := D.upper
  have onLeft : ∀ y ≤ H, mesh W H Y Z L R 0 y := by
    intro y yh
    exact ⟨Nat.zero_le _,yh,Or.inr (Or.inr ⟨0,by unfold bridge; rw [D.left]; omega⟩)⟩
  have isRow (y : Nat) (yr : rimRows H Y Z y) : y≤Y ∨ Z≤y := by
    rcases yr with e|e|e|e <;> omega
  have rowH (y : Nat) (yr : rimRows H Y Z y) : y≤H := by rcases yr with e|e|e|e <;> omega
  have onRow (y) (yr : rimRows H Y Z y) (x) (xw : x≤W) : mesh W H Y Z L R x y :=
    ⟨xw,rowH y yr,(isRow y yr).imp_right Or.inl⟩
  have rowCol (y) (yr : rimRows H Y Z y) (x) (xw : x≤W) :
      (rowHeight f y x) % 3=(f x y).val := by
    apply rowHeight_color
    · intro t ht
      exact (ok 0 t (onLeft t (by have := rowH y yr; omega))).2 (onLeft _ (by have := rowH y yr; omega))
    · intro i hi
      exact (ok i y (onRow y yr i (by omega))).1 (onRow y yr (i+1) (by omega))
  have onMid (j) : rectOk f (L j) (R j) Y Z := ok.rect (by
    intro x ax xb y _ yd
    exact ⟨by have := D.bound j; omega,by omega,Or.inr (Or.inr ⟨j,ax,xb⟩)⟩)
  have extract (a b c d : Nat) (ab : a≤b) (bw : b≤W) (cd : c≤d) (dh : d≤H)
      (cr : rimRows H Y Z c) (inside : rectOk f a b c d) :
      checkPanel (rowHeight f) A W a b c d (offset f c d a) := by
    apply boundary_iff_patch.mpr
    apply patch_of_field ab cd inside
    · intro t ht eq
      have hc := field_color inside (x:=a) (y:=c+t) (by omega) ab (by omega) (by omega)
        (rowCol c cr a (by omega))
      rw [hc]
      exact menus _ (by omega) _ (by omega) (Or.inl eq)
    · intro t ht eq
      have hc := field_color inside (x:=b) (y:=c+t) ab le_rfl (by omega) (by omega)
        (rowCol c cr b bw)
      rw [hc]
      exact menus _ bw _ (by omega) (Or.inr (Or.inl eq))
  let k := fun j => offset f Y Z (L j)
  refine ⟨rowHeight f,k,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro y yr x xw
    have ec : color (rowHeight f y x)=f x y := by
      apply Fin.ext; simp [color,rowCol y yr x xw]
    rw [ec]
    apply menus _ xw _ (rowH y yr)
    exact Or.inr (Or.inr yr)
  · intro y yr x xw
    have b := rowHeight_bound f y x
    have h := rowH y yr
    omega
  · intro j
    exact offset_range f ((D.width j).trans (D.bound j)) (by omega) (by omega)
  · intro j
    have xw := (D.width j).trans (D.bound j)
    exact offset_six (by omega) (rowCol Y (Or.inr (Or.inl rfl)) _ xw)
      (rowCol Z (Or.inr (Or.inr (Or.inl rfl))) _ xw)
      (fun i hi => (onMid j).2 _ le_rfl (D.width _) _ (by omega) (by omega))
  · simp [k,D.left,offset_zero f (show Y≤Z by omega)]
  · have bh := extract 0 W 0 Y (by omega) le_rfl (by omega) (by omega) (Or.inl rfl)
        (ok.rect (by intro x _ xw y _ yy; exact ⟨xw,by omega,Or.inl yy⟩))
    simpa [offset_zero f (show 0≤Y by omega)] using bh
  · have th := extract 0 W Z H (by omega) le_rfl (by omega) le_rfl (Or.inr (Or.inr (Or.inl rfl)))
        (ok.rect (by intro x _ xw y zy yh; exact ⟨xw,yh,Or.inr (Or.inl zy)⟩))
    simpa [offset_zero f (show Z≤H by omega)] using th
  · intro j
    exact extract _ _ _ _ (D.width _) (D.bound _) (by omega) (by omega) (Or.inr (Or.inl rfl)) (onMid j)
  · intro j
    have gap := D.gap j
    have eq := postedWind_offset f (Y:=Y) (Z:=Z) (show R j.castSucc≤L j.succ by omega)
    have const := field_constant (onMid j.castSucc) (by omega) (D.width _) le_rfl
    simpa only [k,postedWind,eq,const] using wind j

end PEqualNP.Outside.L_lib_2212

namespace PEqualNP.Outside.L_lib_2212

structure Realizes (g : Coloring) (v : Nat → Nat → Int) (A : Menus) (W a b c d : Nat) (k : Int) : Prop where
  ok : rectOk g a b c d
  rows : ∀ x, a≤x → x≤b → g x c=color (v c x) ∧ g x d=color (v d x)
  menus : ∀ x y, (a=0 ∧ x=a ∨ b=W ∧ x=b) → c≤y → y≤d → A x y (g x y)
  flux : ∀ x, a≤x → x≤b → line (g x) c (d-c) = v d x+k-v c x

theorem decodePanel {W a b c d : Nat} (ab : a≤b) (cd : c≤d)
    {v : Nat → Nat → Int} {A : Menus} {k : Int} (ks : k % 6=0)
    (p : checkPanel v A W a b c d k) : ∃ g, Realizes g v A W a b c d k := by
  have patch := boundary_iff_patch.mp p
  obtain ⟨g,ok,ends,menus,flux⟩ := decodePatch (left:=fun t z => a=0 → A a (c+t) z)
    (right:=fun t z => b=W → A b (c+t) z) ab cd patch
  refine ⟨g,ok,?_,?_,?_⟩
  · intro x ax xb
    have e := ends x ax xb
    rw [show a+(x-a)=x by omega] at e
    refine ⟨e.1,e.2.trans ?_⟩
    apply Fin.ext
    unfold color
    dsimp
    omega
  · intro x y side cy yd
    have h := menus (y-c) (by omega)
    rw [show c+(y-c)=y by omega] at h
    rcases side with ⟨eq,rfl⟩|⟨eq,rfl⟩
    · exact h.1 eq
    · exact h.2 eq
  · intro x ax xb
    have h := flux x ax xb
    simpa [show a+(x-a)=x by omega] using h

theorem decode_grid {W H Y Z n : Nat} {L R : Fin (n+1) → Nat} (D : Layout W H Y Z n L R)
    {A : Menus} {U : Fin n → Int → Prop} {v k} (C : Certificate W H Y Z L R A U v k) :
    feasible W H Y Z L R A U := by
  classical
  have tall := D.tall
  have upper := D.upper
  obtain ⟨low,lo⟩ := decodePanel (by omega) (by omega) (by decide) C.bottom
  obtain ⟨up,hi⟩ := decodePanel (by omega) (by omega) (by decide) C.top
  choose mid mi using fun j => decodePanel (D.width j) (by omega) (C.shiftSix j) (C.middle j)
  let f := glued Y Z L R low up mid
  have glu := glue_mesh D low up mid lo.ok hi.ok (fun j => (mi j).ok)
    (fun j x b => ((mi j).rows x b.1 b.2).1.trans ((lo.rows x (by omega) (by have := b.2; have := D.bound j; omega)).2.symm))
    (fun j x b => ((mi j).rows x b.1 b.2).2.trans ((hi.rows x (by omega) (by have := b.2; have := D.bound j; omega)).1.symm))
  obtain ⟨ok,gl,gu,gm⟩ := glu
  change meshOk f W H Y Z L R at ok
  change ∀ x y, y≤Y → f x y=low x y at gl
  change ∀ x y, Z≤y → f x y=up x y at gu
  change ∀ j x y, bridge L R j x → Y≤y → y≤Z → f x y=mid j x y at gm
  have ry (x) (xw : x≤W) : f x Y=color (v Y x) := (gl x Y le_rfl).trans (lo.rows x (by omega) xw).2
  have rz (x) (xw : x≤W) : f x Z=color (v Z x) := (gu x Z le_rfl).trans (hi.rows x (by omega) xw).1
  refine ⟨f,ok,?_,?_⟩
  · intro x xw y yh pin
    by_cases r : rimRows H Y Z y
    · apply (show f x y=color (v y x) from ?_).symm ▸ C.rowMenu y r x xw
      rcases r with e|e|e|e <;> subst y
      · exact (gl x 0 (by omega)).trans (lo.rows _ (by omega) xw).1
      · exact ry x xw
      · exact rz x xw
      · exact (gu x H (by omega)).trans (hi.rows _ (by omega) xw).2
    have edge : x=0 ∨ x=W := by rcases pin with p|p|p; exact Or.inl p; exact Or.inr p; exact (r p).elim
    have side : (0=0 ∧ x=0) ∨ (W=W ∧ x=W) := edge.imp (fun h => ⟨rfl,h⟩) (fun h => ⟨rfl,h⟩)
    by_cases l : y≤Y
    · rw [gl x y l]; exact lo.menus x y side (by omega) l
    by_cases u : Z≤y
    · rw [gu x y u]; exact hi.menus x y side u yh
    rcases edge with xl|xr
    · subst x
      have bx : bridge L R 0 0 := by unfold bridge; rw [D.left]; omega
      rw [gm 0 0 y bx (by omega) (by omega)]
      exact (mi 0).menus _ _ (Or.inl ⟨D.left,D.left.symm⟩) (by omega) (by omega)
    · subst x
      have bx : bridge L R (Fin.last n) W := by
        unfold bridge; rw [←D.right]; exact ⟨D.width _,le_rfl⟩
      rw [gm _ W y bx (by omega) (by omega)]
      exact (mi _).menus _ _ (Or.inr ⟨D.right,D.right.symm⟩) (by omega) (by omega)
  · intro j
    let a := R j.castSucc
    let b := L j.succ
    have ab : a≤b := by have h := D.gap j; dsimp [a,b]; omega
    have bw : b≤W := (D.width _).trans (D.bound _)
    have walkY : Walk (v Y) W := by
      have w := C.bottom.2.1
      simpa using w
    have walkZ : Walk (v Z) W := by
      have w := C.top.1
      simpa using w
    have edges (y : Nat) (walk : Walk (v y) W) (fix : ∀ x, x≤W → f x y=color (v y x)) :
        ∀ i < b-a, v y (a+i+1) = v y (a+i) + step (f (a+i) y) (f (a+i+1) y) := by
      intro i it
      rw [fix (a+i) (by omega),fix (a+i+1) (by omega)]
      have e := (step_of_height (walk (a+i) (by omega))).2
      omega
    have side (s : Fin (n+1)) (x : Nat) (bx : bridge L R s x) :
        line (f x) Y (Z-Y)=v Z x+k s-v Y x := by
      apply Eq.trans (line_congr (g:=mid s x) (by
        intro y yl yu; exact gm s x y bx yl (by omega)))
      exact (mi s).flux x bx.1 bx.2
    have eq := wind_offsets (p:=v Y) (q:=v Z) ab (edges Y walkY ry) (edges Z walkZ rz)
      (side j.castSucc a ⟨D.width _,le_rfl⟩) (side j.succ b ⟨le_rfl,D.width _⟩)
    change U j (postedWind f a b Y Z)
    rw [show postedWind f a b Y Z = k j.succ - k j.castSucc from eq]
    exact C.menu j

end PEqualNP.Outside.L_lib_2212

namespace PEqualNP.Outside.L_lib_2212

variable {W H Y Z n : Nat} {L R : Fin (n+1) → Nat}

theorem Layout.strict (D : Layout W H Y Z n L R) : StrictMono L :=
  fun i _ lt => by have h := D.ordered lt; have w := D.width i; omega

def started (L : Fin (n+1) → Nat) (x : Nat) := Finset.univ.filter fun j => L j≤x

theorem Layout.first_started (D : Layout W H Y Z n L R) (x : Nat) : (started L x).Nonempty :=
  ⟨0,by simp [started,D.left]⟩

def Layout.owner (D : Layout W H Y Z n L R) (x : Nat) : Fin (n+1) :=
  (started L x).max' (D.first_started x)

theorem Layout.owner_le (D : Layout W H Y Z n L R) (x : Nat) : L (D.owner x)≤x :=
  by
  have hit : D.owner x ∈ started L x := Finset.max'_mem _ _
  exact (Finset.mem_filter.mp hit).2

theorem Layout.le_owner (D : Layout W H Y Z n L R) {x j} (hx : L j≤x) : j≤D.owner x :=
  Finset.le_max' _ j (by simp [started,hx])

theorem Layout.owner_at (D : Layout W H Y Z n L R) (j : Fin (n+1)) : D.owner (L j)=j :=
  le_antisymm (D.strict.le_iff_le.mp (D.owner_le _)) (D.le_owner le_rfl)

theorem Layout.owner_bridge (D : Layout W H Y Z n L R) {j x} (b : bridge L R j x) :
    D.owner x=j := by
  refine le_antisymm ?_ (D.le_owner b.1)
  by_contra! h
  have gap := D.ordered h
  have started := D.owner_le x
  have hi := b.2
  omega

theorem Layout.new_owner (D : Layout W H Y Z n L R) {x : Nat} {j : Fin n} (event : L j.succ=x+1) :
    D.owner x=j.castSucc ∧ D.owner (x+1)=j.succ := by
  have lo : L j.castSucc ≤ x := by have := D.width j.castSucc; have := D.gap j; omega
  refine ⟨le_antisymm ?_ (D.le_owner lo),event ▸ D.owner_at j.succ⟩
  have lt : D.owner x < j.succ := D.strict.lt_iff_lt.mp (by have := D.owner_le x; omega)
  change (D.owner x).val ≤ j.val
  change (D.owner x).val < j.val+1 at lt
  omega

theorem Layout.same_owner (D : Layout W H Y Z n L R) {x : Nat} (skip : ¬∃ j : Fin n, L j.succ=x+1) :
    D.owner (x+1)=D.owner x := by
  have base : D.owner x ≤ D.owner (x+1) := D.le_owner (by have := D.owner_le x; omega)
  apply le_antisymm _ base
  apply D.le_owner
  have small := D.owner_le (x+1)
  by_contra! gt
  have e : L (D.owner (x+1)) = x+1 := by omega
  have nonzero : D.owner (x+1) ≠ 0 := by intro eq; rw [eq,D.left] at e; omega
  obtain ⟨j,hj⟩ := Fin.exists_succ_eq.mpr nonzero
  exact skip ⟨j,hj ▸ e⟩

def carryValid (L : Fin (n+1) → Nat) (s : Nat → Int) (x : Nat) : Prop :=
  (¬∃ j : Fin n, L j.succ=x+1) → s (x+1)=s x

theorem Layout.carry_recovers (D : Layout W H Y Z n L R) {s : Nat → Int}
    (valid : ∀ x<W, carryValid L s x) {x : Nat} (hx : x≤W) : s x=s (L (D.owner x)) := by
  induction x with
  | zero =>
    have e := D.owner_le 0
    rw [show L (D.owner 0)=0 by omega]
  | succ x ih =>
    by_cases h : ∃ j : Fin n, L j.succ=x+1
    · obtain ⟨j,hj⟩ := h
      rw [(D.new_owner hj).2,hj]
    · rw [D.same_owner h,valid x (by omega) h,ih (by omega)]

end PEqualNP.Outside.L_lib_2212

namespace PEqualNP.Outside.L_lib_2212

def rimSides (w h : Nat) (b0 t0 bw tw : Int) (useL useR : Prop)
    (left right : Nat → Int → Prop) : Prop :=
  ∃ L R : Nat → Int,
    (useL → Side h b0 t0 L ∧ ∀ y ≤ h, left y (L y)) ∧
    (useR → Side h bw tw R ∧ ∀ y ≤ h, right y (R y)) ∧
    (useL → useR → ∀ y ≤ h, L y - w ≤ R y ∧ R y ≤ L y + w)

def admissiblePair (h : Nat) (b t : Int) := b-h≤t ∧ t≤b+h ∧ (t-b-h) % 2=0

theorem split_boundary {w h : Nat} {B T : Nat → Int} {useL useR : Prop}
    {left right : Nat → Int → Prop} :
    Boundary w h B T useL useR left right ↔
      Walk B w ∧ Walk T w ∧ (∀ x ≤ w, admissiblePair h (B x) (T x)) ∧
      rimSides w h (B 0) (T 0) (B w) (T w) useL useR left right := by
  constructor
  · rintro ⟨b,t,vert,par,s⟩
    refine ⟨b,t,fun x hx => ?_,s⟩
    have bp := (walkSpan b (Nat.zero_le x) hx).2.2
    have tp := (walkSpan t (Nat.zero_le x) hx).2.2
    exact ⟨(vert x hx).1,(vert x hx).2,by omega⟩
  · rintro ⟨b,t,col,s⟩
    exact ⟨b,t,fun x hx => ⟨(col x hx).1,(col x hx).2.1⟩,(col 0 (by omega)).2.2,s⟩

end PEqualNP.Outside.L_lib_2212

namespace PEqualNP.Outside.L_lib_2212

def oneSide (h : Nat) (b t : Int) (menu : Nat → Int → Prop) : Prop :=
  ∃ s, Side h b t s ∧ ∀ i≤h, menu i (s i)

theorem sides_separate {w h : Nat} {b0 t0 bw tw : Int} {u v : Prop}
    {l r : Nat → Int → Prop} (apart : ¬(u ∧ v)) :
    rimSides w h b0 t0 bw tw u v l r ↔ (u → oneSide h b0 t0 l) ∧ (v → oneSide h bw tw r) := by
  constructor
  · rintro ⟨L,R,hl,hr,_⟩
    exact ⟨fun hu => ⟨L,hl hu⟩,fun hv => ⟨R,hr hv⟩⟩
  · rintro ⟨hl,hr⟩
    classical
    let L := if hu : u then (hl hu).choose else fun _ => 0
    let R := if hv : v then (hr hv).choose else fun _ => 0
    exact ⟨L,R,fun hu => by simpa [L,hu] using (hl hu).choose_spec,
      fun hv => by simpa [R,hv] using (hr hv).choose_spec,fun hu hv => (apart ⟨hu,hv⟩).elim⟩

theorem Layout.left_iff {W H Y Z n L R} (D : Layout W H Y Z n L R) (j : Fin (n+1)) :
    L j=0 ↔ j=0 := by
  simpa only [D.left] using (D.strict.injective.eq_iff (a := j) (b := 0))

theorem Layout.right_iff {W H Y Z n L R} (D : Layout W H Y Z n L R) (j : Fin (n+1)) :
    R j=W ↔ j=Fin.last n := by
  constructor
  · intro eq
    by_contra neq
    have lt : j<Fin.last n := lt_of_le_of_ne (Fin.le_last _) neq
    have gap := D.ordered lt
    have bound := D.width (Fin.last n)
    rw [D.right] at bound
    omega
  · rintro rfl; exact D.right

theorem Layout.separate {W H Y Z n L R} (D : Layout W H Y Z n L R) (j : Fin (n+1)) :
    ¬(L j=0 ∧ R j=W) := by
  rintro ⟨ll,rr⟩
  have l := (D.left_iff j).1 ll
  have r := (D.right_iff j).1 rr
  have z : (0:Fin (n+1))=Fin.last n := l ▸ r
  have q := congrArg Fin.val z
  have nz := D.nonzero
  simp at q
  omega

def rimMenu (A : Menus) (x c : Nat) (t : Nat) (z : Int) := A x (c+t) (color z)

def endcaps (W H Y Z : Nat) (A : Menus) (v : Nat → Nat → Int) (first last : Int) :=
  rimSides W Y (v 0 0) (v Y 0) (v 0 W) (v Y W) True True (rimMenu A 0 0) (rimMenu A W 0) ∧
  rimSides W (H-Z) (v Z 0) (v H 0) (v Z W) (v H W) True True (rimMenu A 0 Z) (rimMenu A W Z) ∧
  oneSide (Z-Y) (v Y 0) (v Z 0 + first) (rimMenu A 0 Y) ∧
  oneSide (Z-Y) (v Y W) (v Z W + last) (rimMenu A W Y)

def panelRims (v : Nat → Nat → Int) (A : Menus) (W a b c d : Nat) (k : Int) :=
  rimSides (b-a) (d-c) (v c a) (v d a+k) (v c b) (v d b+k) (a=0) (b=W)
    (rimMenu A a c) (rimMenu A b c)

theorem endcaps_iff {W H Y Z n L R} (D : Layout W H Y Z n L R) {v A} {k : Fin (n+1) → Int} :
    endcaps W H Y Z A v (k 0) (k (Fin.last n)) ↔
    panelRims v A W 0 W 0 Y 0 ∧ panelRims v A W 0 W Z H 0 ∧
    ∀ j, panelRims v A W (L j) (R j) Y Z (k j) := by
  have mids (j) : panelRims v A W (L j) (R j) Y Z (k j) ↔
      (L j=0 → oneSide (Z-Y) (v Y (L j)) (v Z (L j)+k j) (rimMenu A (L j) Y)) ∧
      (R j=W → oneSide (Z-Y) (v Y (R j)) (v Z (R j)+k j) (rimMenu A (R j) Y)) :=
    sides_separate (D.separate j)
  constructor
  · rintro ⟨b,t,l,r⟩
    refine ⟨by simpa [panelRims] using b,by simpa [panelRims] using t,?_⟩
    intro j
    apply (mids j).2
    constructor
    · intro eq; obtain rfl := (D.left_iff j).1 eq; simpa [D.left] using l
    · intro eq; obtain rfl := (D.right_iff j).1 eq; simpa [D.right] using r
  · rintro ⟨b,t,m⟩
    exact ⟨by simpa [panelRims] using b,by simpa [panelRims] using t,
      by simpa [D.left] using ((mids 0).1 (m 0)).1 D.left,
      by simpa [D.right] using ((mids _).1 (m _)).2 D.right⟩

end PEqualNP.Outside.L_lib_2212

namespace PEqualNP.Outside.L_lib_2212

def segment (v : Nat → Int) (a b : Nat) := ∀ x, a≤x → x<b → UnitStep (v x) (v (x+1))

theorem segment_iff {a b : Nat} (ab : a≤b) (v : Nat → Int) (k : Int) :
    Walk (fun t => v (a+t)+k) (b-a) ↔ segment v a b := by
  constructor
  · intro walk x ax xb
    have e := walk (x-a) (by omega)
    dsimp only at e
    rw [show a+(x-a)=x by omega,show a+(x-a+1)=x+1 by omega] at e
    unfold UnitStep at *
    omega
  · intro seg t ht
    have e := seg (a+t) (by omega) (by omega)
    dsimp only
    rw [show a+(t+1)=a+t+1 by omega]
    unfold UnitStep at *
    omega

theorem panel_split {v A W a b c d k} (ab : a≤b) :
    checkPanel v A W a b c d k ↔
      segment (v c) a b ∧ segment (v d) a b ∧
      (∀ x, a≤x → x≤b → admissiblePair (d-c) (v c x) (v d x+k)) ∧ panelRims v A W a b c d k := by
  unfold checkPanel
  rw [split_boundary]
  have bot := segment_iff ab (v c) 0
  simp only [Int.add_zero] at bot
  rw [bot,segment_iff ab]
  simp only [Nat.add_zero,show a+(b-a)=b by omega]
  constructor
  · rintro ⟨p,q,col,rim⟩
    exact ⟨p,q,fun x ax xb => by simpa [show a+(x-a)=x by omega] using col (x-a) (by omega),rim⟩
  · rintro ⟨p,q,col,rim⟩
    exact ⟨p,q,fun t ht => col (a+t) (by omega) (by omega),rim⟩

def columnOK {n} (W H Y Z : Nat) (L R : Fin (n+1) → Nat) (A : Menus)
    (v : Nat → Nat → Int) (s : Nat → Int) (x : Nat) :=
  (∀ y, rimRows H Y Z y → A x y (color (v y x)) ∧
    -((W:Int)+(H:Int)+2) ≤ v y x ∧ v y x ≤ (W:Int)+(H:Int)+2) ∧
  admissiblePair Y (v 0 x) (v Y x) ∧ admissiblePair (H-Z) (v Z x) (v H x) ∧
  (∀ j, bridge L R j x → admissiblePair (Z-Y) (v Y x) (v Z x+s x)) ∧
  (s x) % 6 = 0 ∧ -(3*((W:Int)+(H:Int)+2)) ≤ s x ∧ s x≤3*((W:Int)+(H:Int)+2)

def edgeOK {n} (H Y Z : Nat) (L : Fin (n+1) → Nat) (U : Fin n → Int → Prop)
    (v : Nat → Nat → Int) (s : Nat → Int) (x : Nat) :=
  (∀ y, rimRows H Y Z y → UnitStep (v y x) (v y (x+1))) ∧ carryValid L s x ∧
    ∀ j : Fin n, L j.succ=x+1 → U j (s (x+1)-s x)

def sweepOK {n} (W H Y Z : Nat) (L R : Fin (n+1) → Nat) (A : Menus) (U : Fin n → Int → Prop)
    (v : Nat → Nat → Int) (s : Nat → Int) :=
  s 0=0 ∧ (∀ x ≤ W, columnOK W H Y Z L R A v s x) ∧
  (∀ x < W, edgeOK H Y Z L U v s x) ∧ endcaps W H Y Z A v (s 0) (s W)

theorem toSweep {W H Y Z n L R} (D : Layout W H Y Z n L R) {A U v k}
    (C : Certificate W H Y Z L R A U v k) :
    sweepOK W H Y Z L R A U v (fun x => k (D.owner x)) := by
  have b := (panel_split (by omega)).mp C.bottom
  have t := (panel_split (by omega)).mp C.top
  have mid (j) := (panel_split (D.width j)).mp (C.middle j)
  have ze : D.owner 0=0 := by simpa [D.left] using D.owner_at 0
  have last : D.owner W=Fin.last n := D.owner_bridge (by
    show L (Fin.last n)≤W ∧ W≤R (Fin.last n)
    exact ⟨(D.width _).trans (D.bound _),D.right.ge⟩)
  refine ⟨by simpa [ze] using C.shiftStart,?_,?_,?_⟩
  · intro x hx
    refine ⟨fun y yr => ⟨C.rowMenu y yr x hx,C.rowBound y yr x hx⟩,?_,?_,?_,
      C.shiftSix _,C.shiftBound _⟩
    · simpa using b.2.2.1 x (by omega) hx
    · simpa using t.2.2.1 x (by omega) hx
    · intro j bx
      simpa [D.owner_bridge bx] using (mid j).2.2.1 x bx.1 bx.2
  · intro x hx
    refine ⟨?_,fun skip => congrArg k (D.same_owner skip),?_⟩
    · intro y yr
      rcases yr with e|e|e|e <;> subst y
      · exact b.1 x (by omega) hx
      · exact b.2.1 x (by omega) hx
      · exact t.1 x (by omega) hx
      · exact t.2.1 x (by omega) hx
    · intro j event
      obtain ⟨o,p⟩ := D.new_owner event
      simpa [o,p] using C.menu j
  · simpa [ze,last] using (endcaps_iff D).2 ⟨b.2.2.2,t.2.2.2,fun j => (mid j).2.2.2⟩

theorem fromSweep {W H Y Z n L R} (D : Layout W H Y Z n L R) {A U v s}
    (S : sweepOK W H Y Z L R A U v s) :
    Certificate W H Y Z L R A U v (fun j => s (L j)) := by
  obtain ⟨zero,col,edge,caps⟩ := S
  have recover (x : Nat) (xw:x≤W) := D.carry_recovers (fun t ht => (edge t ht).2.1) xw
  have atBridge {j x} (bx : bridge L R j x) : s x=s (L j) := by
    simpa [D.owner_bridge bx] using recover x (bx.2.trans (D.bound j))
  have kW : s W=s (L (Fin.last n)) := atBridge (by
    show L (Fin.last n)≤W ∧ W≤R (Fin.last n)
    exact ⟨(D.width _).trans (D.bound _),D.right.ge⟩)
  have rims := (endcaps_iff D (v:=v) (k:=fun j => s (L j))).1 (by simpa [D.left,←kW] using caps)
  have walk (y) (yr : rimRows H Y Z y) {a b : Nat} (bw : b≤W) : segment (v y) a b :=
    fun x _ xb => (edge x (by omega)).1 y yr
  refine ⟨fun y yr x hx => ((col x hx).1 y yr).1,fun y yr x hx => ((col x hx).1 y yr).2,
    fun j => (col (L j) ((D.width j).trans (D.bound j))).2.2.2.2.2,
    fun j => (col (L j) ((D.width j).trans (D.bound j))).2.2.2.2.1,by simpa [D.left] using zero,?_,?_,?_,?_⟩
  · apply (panel_split (by omega)).2
    exact ⟨walk 0 (Or.inl rfl) le_rfl,walk Y (Or.inr (Or.inl rfl)) le_rfl,
      fun x _ hx => by simpa using (col x hx).2.1,rims.1⟩
  · apply (panel_split (by omega)).2
    exact ⟨walk Z (Or.inr (Or.inr (Or.inl rfl))) le_rfl,walk H (Or.inr (Or.inr (Or.inr rfl))) le_rfl,
      fun x _ hx => by simpa using (col x hx).2.2.1,rims.2.1⟩
  · intro j
    apply (panel_split (D.width j)).2
    refine ⟨walk Y (Or.inr (Or.inl rfl)) (D.bound j),walk Z (Or.inr (Or.inr (Or.inl rfl))) (D.bound j),?_,rims.2.2 j⟩
    intro x ax xb
    have bx : bridge L R j x := ⟨ax,xb⟩
    simpa [atBridge bx] using (col x (xb.trans (D.bound j))).2.2.2.1 j bx
  · intro j
    have gap := D.gap j
    have bw := (D.width j.succ).trans (D.bound _)
    let t := L j.succ-1
    have et : L j.succ=t+1 := by dsimp [t]; omega
    have tr : t<W := by omega
    have h := (edge t tr).2.2 j et
    have o := (D.new_owner et).1
    rw [←et,recover t (by omega),o] at h
    exact h

end PEqualNP.Outside.L_lib_2212

namespace PEqualNP.Outside.L_lib_2212

def level (Y Z H : Nat) : Fin 4 → Nat := ![0,Y,Z,H]

def axis (Y Z y : Nat) : Fin 4 := if y=0 then 0 else if y=Y then 1 else if y=Z then 2 else 3

theorem level_rim (Y Z H : Nat) (r : Fin 4) : rimRows H Y Z (level Y Z H r) := by
  fin_cases r <;> simp [level,rimRows]

theorem level_axis {Y Z H y : Nat} (r : rimRows H Y Z y) :
    level Y Z H (axis Y Z y)=y := by
  rcases r with e|e|e|e <;> subst y <;> simp [axis,level] <;> split_ifs <;> simp_all

def signed (b : Nat) (i : Fin (2*b+1)) : Int := (i.val:Int)-b

def packSigned (b : Nat) (z : Int) : Fin (2*b+1) :=
  ⟨(z+b).toNat % (2*b+1),Nat.mod_lt _ (by omega)⟩

theorem signed_pack {b : Nat} {z : Int} (lo : -(b:Int)≤z) (hi : z≤b) :
    signed b (packSigned b z)=z := by
  unfold signed packSigned
  dsimp
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

abbrev Row (m : Nat) := Fin 4 → Fin (2*m+1)
abbrev State (m : Nat) := Row m × Fin (2*(3*m)+1)

def rowValue {m} (Y Z : Nat) (q : Row m) (y : Nat) := signed m (q (axis Y Z y))
def shiftValue {m} (s : State m) := signed (3*m) s.2

def node {W H Y Z n} {L R : Fin (n+1) → Nat} (A : Menus) (x : Nat)
    (s : State (W+H+2)) :=
  columnOK W H Y Z L R A (fun y _ => rowValue Y Z s.1 y) (fun _ => shiftValue s) x

def transition {m n} (H Y Z : Nat) (L : Fin (n+1) → Nat) (U : Fin n → Int → Prop)
    (x : Nat) (q r : State m) :=
  (∀ y, rimRows H Y Z y → UnitStep (rowValue Y Z q.1 y) (rowValue Y Z r.1 y)) ∧
    ((¬∃ j : Fin n, L j.succ=x+1) → shiftValue r=shiftValue q) ∧
    ∀ j : Fin n, L j.succ=x+1 → U j (shiftValue r-shiftValue q)

def caps {W H Y Z : Nat} (A : Menus) (q r : State (W+H+2)) :=
  endcaps W H Y Z A (fun y x => if x=0 then rowValue Y Z q.1 y else rowValue Y Z r.1 y)
    (shiftValue q) (shiftValue r)

def pathOK {W H Y Z n} (L R : Fin (n+1) → Nat) (A : Menus) (U : Fin n → Int → Prop)
    (p : Nat → State (W+H+2)) :=
  shiftValue (p 0)=0 ∧ (∀ x ≤ W, node (Y:=Y) (Z:=Z) (L:=L) (R:=R) A x (p x)) ∧
    (∀ x < W, transition H Y Z L U x (p x) (p (x+1))) ∧ caps (Y:=Y) (Z:=Z) A (p 0) (p W)

theorem Layout.Wpos {W H Y Z n L R} (D : Layout W H Y Z n L R) : 0<W := by
  let j : Fin n := ⟨0,D.nonzero⟩
  have gap := D.gap j
  have bound := (D.width j.succ).trans (D.bound _)
  omega

theorem caps_spec {W H Y Z n L R} (D : Layout W H Y Z n L R) {A : Menus}
    {p : Nat → State (W+H+2)} {v : Nat → Nat → Int} {s : Nat → Int}
    (rows : ∀ y, rimRows H Y Z y → ∀ x≤W, rowValue Y Z (p x).1 y=v y x)
    (shifts : ∀ x≤W, shiftValue (p x)=s x) :
    caps (Y:=Y) (Z:=Z) A (p 0) (p W) ↔ endcaps W H Y Z A v (s 0) (s W) := by
  have small : 0≤W := by omega
  have nonzero := D.Wpos.ne'
  simp only [caps,endcaps,ite_true,ite_eq_right nonzero,shifts _ small,shifts _ le_rfl,
    rows 0 (Or.inl rfl) 0 small,rows 0 (Or.inl rfl) W le_rfl,
    rows Y (Or.inr (Or.inl rfl)) 0 small,rows Y (Or.inr (Or.inl rfl)) W le_rfl,
    rows Z (Or.inr (Or.inr (Or.inl rfl))) 0 small,rows Z (Or.inr (Or.inr (Or.inl rfl))) W le_rfl,
    rows H (Or.inr (Or.inr (Or.inr rfl))) 0 small,rows H (Or.inr (Or.inr (Or.inr rfl))) W le_rfl]

theorem finite_sweep {W H Y Z n L R} (D : Layout W H Y Z n L R) {A U} :
    feasible W H Y Z L R A U ↔ ∃ p, pathOK (W:=W) (H:=H) (Y:=Y) (Z:=Z) L R A U p := by
  constructor
  · intro yes
    obtain ⟨v,k,c⟩ := encode_grid D yes
    let m := W+H+2
    let s := fun x => k (D.owner x)
    let p := fun x => ((fun r : Fin 4 => packSigned m (v (level Y Z H r) x)),packSigned (3*m) (s x))
    have rows (y) (yr : rimRows H Y Z y) (x) (hx : x≤W) : rowValue Y Z (p x).1 y=v y x := by
      obtain ⟨lo,hi⟩ := c.rowBound y yr x hx
      unfold rowValue
      dsimp [p]
      rw [level_axis yr]
      exact signed_pack (by dsimp [m]; omega) (by dsimp [m]; omega)
    have shifts (x) (_ : x≤W) : shiftValue (p x)=s x := by
      have bound := c.shiftBound (D.owner x)
      apply signed_pack <;> dsimp [s,m] <;> omega
    obtain ⟨init,col,edges,finish⟩ := toSweep D c
    refine ⟨p,(shifts 0 (Nat.zero_le _)).trans init,?_,?_,(caps_spec D rows shifts).2 finish⟩
    · intro x hx
      have s' := col x hx
      change columnOK W H Y Z L R A v s x at s'
      rcases s' with ⟨menus,b,t,j,ks,kb⟩
      have ry := rows Y (Or.inr (Or.inl rfl)) x hx
      have rz := rows Z (Or.inr (Or.inr (Or.inl rfl))) x hx
      have r0 := rows 0 (Or.inl rfl) x hx
      have rh := rows H (Or.inr (Or.inr (Or.inr rfl))) x hx
      simpa only [node,columnOK,shifts x hx,ry,rz,r0,rh] using
        (show (∀ y, rimRows H Y Z y → A x y (color (rowValue Y Z (p x).1 y)) ∧
        -((W:Int)+H+2)≤rowValue Y Z (p x).1 y ∧ rowValue Y Z (p x).1 y≤(W:Int)+H+2) ∧ _ from
        ⟨fun y yr => (rows y yr x hx) ▸ menus y yr,b,t,j,ks,kb⟩)
    · intro x hx
      obtain ⟨walk,carry,wind⟩ := edges x hx
      refine ⟨fun y yr => ?_,?_,?_⟩
      · rw [rows y yr x (by omega),rows y yr (x+1) (by omega)]; exact walk y yr
      · intro skip; rw [shifts x (by omega),shifts (x+1) (by omega)]; exact carry skip
      · intro j event; rw [shifts x (by omega),shifts (x+1) (by omega)]; exact wind j event
  · rintro ⟨p,init,col,edges,finish⟩
    let v := fun y x => rowValue Y Z (p x).1 y
    let s := fun x => shiftValue (p x)
    have sweep : sweepOK W H Y Z L R A U v s :=
      ⟨init,col,edges,(caps_spec D (fun _ _ _ _ => rfl) (fun _ _ => rfl)).1 finish⟩
    exact decode_grid D (fromSweep D sweep)

end PEqualNP.Outside.L_lib_2212

namespace PEqualNP.Outside.L_lib_2212
open scoped Classical
open PEqualNP.Outside.L_lib_2212.Bank

variable {m n : Nat} {x : Fin m → Fin n → Bool}
variable {P Q : Type} [Fintype P] [Fintype Q]

noncomputable def nextRow (old : P → Q → Col m) (gate : P → Q → Q → Col m)
    (p : P) (b : Q) : Col m :=
  fun i => decide (∃ a, old p a i = true ∧ gate p a b i = true)

theorem layer {K : Nat} {S : Set (Col m)} (H : Built x K S)
    (unit : (fun _ => false) ∈ S) (prev : P → Q → Col m) (gate : P → Q → Q → Col m)
    (computed : ∀ p a, prev p a ∈ S) (guards : ∀ p a b, gate p a b ∈ S) :
    ∃ T, Built x (K + Fintype.card P * Fintype.card Q * (Fintype.card Q * 2)) T ∧ S ⊆ T ∧
      ∀ p b, nextRow prev gate p b ∈ T := by
  classical
  let out := fun t : P × Q => nextRow prev gate t.1 t.2
  obtain ⟨T,hT,sub,hits⟩ := batch Finset.univ out (Fintype.card Q * 2) H (by
    intro L U hU su t _
    let term := fun a : Q => conj (prev t.1 a) (gate t.1 a t.2)
    obtain ⟨V,hV,uv,terms⟩ := batch Finset.univ term 1 hU (by
      intro k T hT ut a _
      have hg := hT.andGate (ut (su (computed t.1 a))) (ut (su (guards t.1 a t.2)))
      exact ⟨_,hg,Set.subset_insert _ _,Set.mem_insert _ _⟩)
    obtain ⟨Z,hZ,vz,signal⟩ := anyFold Finset.univ term hV (uv (su unit)) terms
    refine ⟨Z,?_,uv.trans vz,?_⟩
    · simpa [Finset.card_univ, Nat.mul_two, Nat.add_assoc] using hZ
    · convert signal using 1
      funext i
      simp [out,nextRow,term,conj])
  exact ⟨T,by simpa [Fintype.card_prod] using hT,sub,fun p b => hits (p,b) (Finset.mem_univ _)⟩

noncomputable def frontier (init : P → Q → Col m) (g : Nat → P → Q → Q → Col m) :
    Nat → P → Q → Col m
  | 0 => init
  | t+1 => nextRow (frontier init g t) (g t)

theorem manyLayers {K : Nat} {S : Set (Col m)} (H : Built x K S)
    (unit : (fun _ => false) ∈ S) (init : P → Q → Col m) (g : Nat → P → Q → Q → Col m)
    (start : ∀ p a, init p a ∈ S) (t : Nat) (guards : ∀ z < t, ∀ p a b, g z p a b ∈ S) :
    ∃ T, Built x (K + t * (Fintype.card P * Fintype.card Q * (Fintype.card Q * 2))) T ∧
      S ⊆ T ∧ ∀ p b, frontier init g t p b ∈ T := by
  induction t with
  | zero => exact ⟨S,by simpa using H,Set.Subset.rfl,start⟩
  | succ t ih =>
    obtain ⟨U,hU,su,wires⟩ := ih (fun z hz => guards z (by omega))
    obtain ⟨V,hV,uv,hits⟩ := layer hU (su unit) (frontier init g t) (g t) wires
      (fun p a b => su (guards t (by omega) p a b))
    exact ⟨V,by simpa [Nat.succ_mul,Nat.add_assoc] using hV,su.trans uv,hits⟩

omit [Fintype P] in
theorem frontier_iff (init : P → Q → Col m) (g : Nat → P → Q → Q → Col m)
    (p : P) (i : Fin m) (t : Nat) (b : Q) :
    frontier init g t p b i = true ↔
      ∃ path : Nat → Q, path t = b ∧ init p (path 0) i = true ∧
        ∀ z < t, g z p (path z) (path (z+1)) i = true := by
  classical
  induction t generalizing b with
  | zero =>
    constructor
    · exact fun h => ⟨fun _ => b,rfl,h,by simp⟩
    · rintro ⟨path,eq,h,_⟩; simpa [frontier,←eq] using h
  | succ t ih =>
    simp only [frontier,nextRow,decide_eq_true_eq]
    constructor
    · rintro ⟨a,h,edge⟩
      obtain ⟨path,enda,start,ok⟩ := (ih a).mp h
      refine ⟨Function.update path (t+1) b,by simp,by simpa using start,?_⟩
      intro z hz
      by_cases eq : z=t
      · subst z; simpa [enda] using edge
      · simpa [Function.update_of_ne (show z ≠ t+1 by omega),
          Function.update_of_ne (show z+1 ≠ t+1 by omega)] using ok z (by omega)
    · rintro ⟨path,eq,h,ok⟩
      exact ⟨path t,(ih _).mpr ⟨path,rfl,h,fun z hz => ok z (by omega)⟩,
        eq ▸ ok t (by omega)⟩

end PEqualNP.Outside.L_lib_2212

namespace PEqualNP.Outside.L_lib_2212

open scoped Classical
open PEqualNP.Outside.L_lib_2212.Bank

structure RimConfig where
  width : Nat
  b0 : Int
  t0 : Int
  bw : Int
  tw : Int
  useL : Prop
  useR : Prop

abbrev RimHeight (B : Nat) := Fin (2*B+1)
abbrev RimState (B : Nat) := RimHeight B × RimHeight B

def rimHeight {B : Nat} (a : RimHeight B) : Int := (a.val : Int)-B

private def heightIndex (B : Nat) (z : Int) : RimHeight B :=
  ⟨min (2*B) (z+B).toNat, by omega⟩

private theorem heightIndex_spec {B : Nat} {z : Int} (lo : -(B:Int) ≤ z) (hi : z ≤ B) :
    rimHeight (heightIndex B z) = z := by
  unfold rimHeight heightIndex
  dsimp
  rw [min_eq_right (by omega)]
  omega

private theorem coverSide {h B : Nat} {b t : Int} {L : Nat → Int} {use : Prop}
    (room : use → -(B:Int)+(h:Int) ≤ b ∧ b ≤ (B:Int)-(h:Int))
    (side : use → Side h b t L) :
    ∃ path : Nat → RimHeight B, ∀ y ≤ h, use → rimHeight (path y) = L y := by
  refine ⟨fun y => heightIndex B (L y),?_⟩
  intro y hy active
  have span := walkSpan (side active).path (Nat.zero_le y) hy
  have init := (side active).start
  have hb := room active
  exact heightIndex_spec (by omega) (by omega)

variable {m n : Nat} {P : Type} {B : Nat}

private def closeEnough (c : RimConfig) (a : RimState B) : Prop :=
  c.useL → c.useR →
    rimHeight a.1 - c.width ≤ rimHeight a.2 ∧ rimHeight a.2 ≤ rimHeight a.1 + c.width

private def bottomAt (c : RimConfig) (a : RimState B) : Prop :=
  (c.useL → rimHeight a.1 = c.b0) ∧ (c.useR → rimHeight a.2 = c.bw)

private def topAt (c : RimConfig) (a : RimState B) : Prop :=
  (c.useL → rimHeight a.1 = c.t0) ∧ (c.useR → rimHeight a.2 = c.tw)

private def moves (c : RimConfig) (a b : RimState B) : Prop :=
  (c.useL → UnitStep (rimHeight a.1) (rimHeight b.1)) ∧
  (c.useR → UnitStep (rimHeight a.2) (rimHeight b.2))

private noncomputable def guardMenu (c : RimConfig) (L R : Nat → Int → Col m)
    (y : Nat) (a : RimState B) : Col m :=
  conj (if c.useL then L y (rimHeight a.1) else fun _ => true)
       (if c.useR then R y (rimHeight a.2) else fun _ => true)

private theorem guardMenu_iff (c : RimConfig) (L R : Nat → Int → Col m)
    (y : Nat) (a : RimState B) (i : Fin m) :
    guardMenu c L R y a i = true ↔
      (c.useL → L y (rimHeight a.1) i = true) ∧
      (c.useR → R y (rimHeight a.2) i = true) := by
  by_cases hl : c.useL <;> by_cases hr : c.useR <;> simp [guardMenu,conj,hl,hr]

private noncomputable def whenTrue (p : Prop) (f : Col m) : Col m :=
  if p then f else fun _ => false

private theorem whenTrue_iff (i : Fin m) (p : Prop) (f : Col m) :
    whenTrue p f i = true ↔ p ∧ f i = true := by
  by_cases hp : p <;> simp [whenTrue,hp]

private theorem whenTrue_mem {S : Set (Col m)} (zero : (fun _ => false)∈S)
    (p : Prop) {f : Col m} (hf : f∈S) : whenTrue p f∈S := by
  by_cases hp : p <;> simp [whenTrue,hp,hf,zero]

private noncomputable def rimInit (c : RimConfig) (L R : Nat → Int → Col m)
    (a : RimState B) : Col m :=
  whenTrue (bottomAt c a ∧ closeEnough c a) (guardMenu c L R 0 a)

private noncomputable def rimNext (c : RimConfig) (L R : Nat → Int → Col m)
    (y : Nat) (a b : RimState B) : Col m :=
  whenTrue (moves c a b ∧ closeEnough c b) (guardMenu c L R (y+1) b)

private theorem rimPath_iff (h : Nat) (c : RimConfig) (L R : Nat → Int → Col m) (i : Fin m)
    (lo : c.useL → -(B:Int)+(h:Int) ≤ c.b0 ∧ c.b0 ≤ (B:Int)-(h:Int))
    (ro : c.useR → -(B:Int)+(h:Int) ≤ c.bw ∧ c.bw ≤ (B:Int)-(h:Int)) :
    (∃ path : Nat → RimState B,
      topAt c (path h) ∧ rimInit c L R (path 0) i = true ∧
      ∀ y < h, rimNext c L R y (path y) (path (y+1)) i = true) ↔
    rimSides c.width h c.b0 c.t0 c.bw c.tw c.useL c.useR
      (fun y z => L y z i = true) (fun y z => R y z i = true) := by
  simp only [rimInit,rimNext,whenTrue_iff,guardMenu_iff]
  constructor
  · rintro ⟨path,top,⟨⟨bot,near0⟩,menu0⟩,steps⟩
    have rows (y : Nat) (hy : y ≤ h) :
        closeEnough c (path y) ∧
          ((c.useL → L y (rimHeight (path y).1) i = true) ∧
           (c.useR → R y (rimHeight (path y).2) i = true)) := by
      cases y with
      | zero => exact ⟨near0,menu0⟩
      | succ y =>
        have next := steps y (by omega)
        exact ⟨next.1.2,next.2⟩
    exact ⟨fun y => rimHeight (path y).1, fun y => rimHeight (path y).2,
      fun hl => ⟨⟨bot.1 hl,top.1 hl,fun y hy => (steps y hy).1.1.1 hl⟩,fun y hy => (rows y hy).2.1 hl⟩,
      fun hr => ⟨⟨bot.2 hr,top.2 hr,fun y hy => (steps y hy).1.1.2 hr⟩,fun y hy => (rows y hy).2.2 hr⟩,
      fun hl hr y hy => (rows y hy).1 hl hr⟩
  · rintro ⟨left,right,l,r,near⟩
    obtain ⟨pl,el⟩ := coverSide lo (fun hl => (l hl).1)
    obtain ⟨pr,er⟩ := coverSide ro (fun hr => (r hr).1)
    let path : Nat → RimState B := fun y => (pl y,pr y)
    have rows (y : Nat) (hy : y ≤ h) :
        closeEnough c (path y) ∧
          ((c.useL → L y (rimHeight (path y).1) i = true) ∧
           (c.useR → R y (rimHeight (path y).2) i = true)) := by
      refine ⟨?_,?_,?_⟩
      · intro hl hr
        change rimHeight (pl y) - c.width ≤ rimHeight (pr y) ∧
          rimHeight (pr y) ≤ rimHeight (pl y) + c.width
        rw [el y hy hl,er y hy hr]
        exact near hl hr y hy
      · intro hl
        simpa only [path, el y hy hl] using (l hl).2 y hy
      · intro hr
        simpa only [path, er y hy hr] using (r hr).2 y hy
    have bot : bottomAt c (path 0) :=
      ⟨fun hl => (el 0 (Nat.zero_le _) hl).trans (l hl).1.start,
       fun hr => (er 0 (Nat.zero_le _) hr).trans (r hr).1.start⟩
    have top : topAt c (path h) :=
      ⟨fun hl => (el h le_rfl hl).trans (l hl).1.finish,fun hr => (er h le_rfl hr).trans (r hr).1.finish⟩
    refine ⟨path,top,⟨⟨bot,(rows 0 (Nat.zero_le _)).1⟩,(rows 0 (Nat.zero_le _)).2⟩,?_⟩
    intro y hy
    have next := rows (y+1) (by omega)
    refine ⟨⟨⟨?_,?_⟩,next.1⟩,next.2⟩
    · intro hl
      simpa only [path,el y (by omega) hl,el (y+1) (by omega) hl] using (l hl).1.path y hy
    · intro hr
      simpa only [path,er y (by omega) hr,er (y+1) (by omega) hr] using (r hr).1.path y hy

theorem buildRimSides [Fintype P] {x : Fin m → Fin n → Bool} {K : Nat} {S : Set (Col m)}
    (built : Built x K S) (zero : (fun _ => false)∈S) (one : (fun _ => true)∈S)
    (h B : Nat) (cfg : P → RimConfig) (left right : P → Nat → Int → Col m)
    (wl : ∀ p y, y ≤ h → ∀ a : RimHeight B, left p y (rimHeight a)∈S)
    (wr : ∀ p y, y ≤ h → ∀ a : RimHeight B, right p y (rimHeight a)∈S)
    (lo : ∀ p, (cfg p).useL → -(B:Int)+(h:Int) ≤ (cfg p).b0 ∧ (cfg p).b0 ≤ (B:Int)-(h:Int))
    (ro : ∀ p, (cfg p).useR → -(B:Int)+(h:Int) ≤ (cfg p).bw ∧ (cfg p).bw ≤ (B:Int)-(h:Int)) :
    let A := Fintype.card P
    let Q := (2*B+1)^2
    ∃ T, Built x (K + ((h+1)*A*Q + h*(A*Q*(Q*2)) + A*Q)) T ∧ S ⊆ T ∧
      ∀ p, (fun i => decide (rimSides (cfg p).width h (cfg p).b0 (cfg p).t0 (cfg p).bw (cfg p).tw
        (cfg p).useL (cfg p).useR (fun y z => left p y z i=true) (fun y z => right p y z i=true)))∈T := by
  classical
  dsimp only
  let menu := fun t : P × Fin (h+1) × RimState B =>
    guardMenu (cfg t.1) (left t.1) (right t.1) t.2.1.val t.2.2
  obtain ⟨U,bu,su,menuHits⟩ := batch Finset.univ menu 1 built (by
    intro k T bt st t _
    obtain ⟨p,y,a⟩ := t
    have li : (if (cfg p).useL then left p y.val (rimHeight a.1) else fun _ => true) ∈ T := by
      by_cases l : (cfg p).useL <;> simp [l,st one,st (wl p y.val (by omega) a.1)]
    have ri : (if (cfg p).useR then right p y.val (rimHeight a.2) else fun _ => true) ∈ T := by
      by_cases r : (cfg p).useR <;> simp [r,st one,st (wr p y.val (by omega) a.2)]
    exact ⟨_,bt.andGate li ri,Set.subset_insert _ _,Set.mem_insert _ _⟩)
  have ready (p : P) (y : Nat) (hy : y ≤ h) (a : RimState B) :
      guardMenu (cfg p) (left p) (right p) y a∈U :=
    menuHits (p,⟨y,by omega⟩,a) (Finset.mem_univ _)
  let init (p : P) := rimInit (B := B) (cfg p) (left p) (right p)
  let step (y : Nat) (p : P) := rimNext (B := B) (cfg p) (left p) (right p) y
  have ini (p : P) (a : RimState B) : init p a ∈ U :=
    whenTrue_mem (su zero) _ (ready p 0 (Nat.zero_le _) a)
  have go (y : Nat) (hy : y < h) (p : P) (a b : RimState B) : step y p a b∈U :=
    whenTrue_mem (su zero) _ (ready p (y+1) (by omega) b)
  obtain ⟨V,bv,uv,front⟩ := manyLayers bu (su zero) init step ini h go
  let tail (p : P) (a : RimState B) := whenTrue (topAt (cfg p) a) (frontier init step h p a)
  let out (p : P) : Col m := fun i => decide (∃ a : RimState B, tail p a i=true)
  obtain ⟨T,bt,vt,hit⟩ := batch Finset.univ out (Fintype.card (RimState B)) bv (by
    intro k Y by' vy p _
    have endWire (a : RimState B) : tail p a∈Y :=
      whenTrue_mem (vy (uv (su zero))) _ (vy (front p a))
    simpa only [Finset.card_univ,Finset.mem_univ,true_and,out] using
      anyFold Finset.univ (tail p) by' (vy (uv (su zero))) (fun a _ => endWire a))
  refine ⟨T,?_,su.trans (uv.trans vt),?_⟩
  · simpa [Fintype.card_prod,pow_two,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm,Nat.add_assoc] using bt
  · intro p
    have same : out p = fun i => decide (rimSides (cfg p).width h (cfg p).b0 (cfg p).t0
        (cfg p).bw (cfg p).tw (cfg p).useL (cfg p).useR
        (fun y z => left p y z i=true) (fun y z => right p y z i=true)) := by
      funext i
      apply Bool.eq_iff_iff.mpr
      simp only [out,decide_eq_true_eq,tail,whenTrue_iff,frontier_iff]
      refine Iff.trans ?_ (rimPath_iff h (cfg p) (left p) (right p) i (lo p) (ro p))
      constructor
      · rintro ⟨a,top,path,eq,bottom,steps⟩
        exact ⟨path,eq ▸ top,bottom,steps⟩
      · rintro ⟨path,top,bottom,steps⟩
        exact ⟨path h,top,path,rfl,bottom,steps⟩
    exact same ▸ hit p (Finset.mem_univ _)

end PEqualNP.Outside.L_lib_2212

namespace PEqualNP.Outside.L_lib_2212

open scoped Classical
open PEqualNP.Outside.L_lib_2212.Bank

abbrev CapParameter (M : Nat) := Row M × State M

def capStateCount (M : Nat) := (4*M+1)^2

noncomputable def capPassCost (M : Nat) :=
  let p := Fintype.card (CapParameter M)
  let q := capStateCount M
  (M+1)*p*q + M*(p*q*(q*2)) + p*q

noncomputable def capCost (M : Nat) := 4*capPassCost M + 3*Fintype.card (CapParameter M)

private theorem rowValueBounds {M Y Z : Nat} (r : Row M) (y : Nat) :
    -(M:Int) ≤ rowValue Y Z r y ∧ rowValue Y Z r y ≤ M := by
  have hi := (r (axis Y Z y)).isLt
  unfold rowValue signed
  omega

private noncomputable def rimSignal {m W : Nat} (A : Fin m → Menus)
    (h y : Nat) (c : RimConfig) : Col m :=
  fun i => decide (rimSides c.width h c.b0 c.t0 c.bw c.tw c.useL c.useR
    (rimMenu (A i) 0 y) (rimMenu (A i) W y))

private theorem leftOnly {w h : Nat} {b t bw tw : Int} {L R : Nat → Int → Prop} :
    rimSides w h b t bw tw True False L R ↔ oneSide h b t L :=
  (sides_separate (by simp)).trans (by simp)

private theorem rightOnly {w h : Nat} {b t bw tw : Int} {L R : Nat → Int → Prop} :
    rimSides w h bw tw b t False True L R ↔ oneSide h b t R :=
  (sides_separate (by simp)).trans (by simp)

noncomputable def endcapSignal {m W H Y Z : Nat} (A : Fin m → Menus)
    (p : CapParameter (W+H+2)) : Col m :=
  fun i => decide (endcaps W H Y Z (A i) (fun y x =>
    if x=0 then rowValue Y Z p.1 y else rowValue Y Z p.2.1 y) 0 (shiftValue p.2))

theorem buildCaps {m n W H Y Z K : Nat} {x : Fin m → Fin n → Bool} {S : Set (Col m)}
    (built : Built x K S) (zero : (fun _ => false)∈S) (one : (fun _ => true)∈S)
    (hw : 0<W) (hy : Y≤Z) (hz : Z≤H) (A : Fin m → Menus)
    (rawMenu : ∀ x ≤ W, ∀ y ≤ H, ∀ z : Int, (fun i => decide (A i x y (color z)))∈S) :
    ∃ T, Built x (K+capCost (W+H+2)) T ∧ S⊆T ∧
      ∀ p, endcapSignal (W:=W) (H:=H) (Y:=Y) (Z:=Z) A p∈T := by
  classical
  let M := W+H+2
  let P := CapParameter M
  let valueL (p : P) := rowValue Y Z p.1
  let valueR (p : P) := rowValue Y Z p.2.1
  let bottom (p : P) : RimConfig := ⟨W,valueL p 0,valueL p Y,valueR p 0,valueR p Y,True,True⟩
  let top (p : P) : RimConfig := ⟨W,valueL p Z,valueL p H,valueR p Z,valueR p H,True,True⟩
  let left (p : P) : RimConfig := ⟨W,valueL p Y,valueL p Z,0,0,True,False⟩
  let right (p : P) : RimConfig := ⟨W,0,0,valueR p Y,valueR p Z+shiftValue p.2,False,True⟩
  have vbL (p : P) (y : Nat) : -(M:Int) ≤ valueL p y ∧ valueL p y ≤ M := rowValueBounds _ _
  have vbR (p : P) (y : Nat) : -(M:Int) ≤ valueR p y ∧ valueR p y ≤ M := rowValueBounds _ _
  have phase {k : Nat} {T : Set (Col m)} (bt : Built x k T) (st : S⊆T)
      (h y : Nat) (fits : y+h≤H) (conf : P → RimConfig)
      (lb : ∀ p, -(M:Int)≤(conf p).b0 ∧ (conf p).b0≤M)
      (rb : ∀ p, -(M:Int)≤(conf p).bw ∧ (conf p).bw≤M) :
      ∃ U, Built x (k+capPassCost M) U ∧ T⊆U ∧ ∀ p, rimSignal (W:=W) A h y (conf p)∈U := by
    let l (_ : P) (t : Nat) (z : Int) : Col m := fun i => decide (A i 0 (y+t) (color z))
    let r (_ : P) (t : Nat) (z : Int) : Col m := fun i => decide (A i W (y+t) (color z))
    have hm : h≤M := by dsimp [M]; omega
    obtain ⟨U,bu,tu,mem⟩ :=
      buildRimSides bt (st zero) (st one) h (2*M) conf l r
        (fun p t ht a => st (rawMenu 0 (by omega) (y+t) (by omega) (rimHeight a)))
        (fun p t ht a => st (rawMenu W le_rfl (y+t) (by omega) (rimHeight a)))
        (fun p _ => by obtain ⟨ll,lh⟩ := lb p; exact ⟨by omega,by omega⟩)
        (fun p _ => by obtain ⟨rl,rh⟩ := rb p; exact ⟨by omega,by omega⟩)
    have size : k+((h+1)*Fintype.card P*(2*(2*M)+1)^2 +
          h*(Fintype.card P*(2*(2*M)+1)^2*((2*(2*M)+1)^2*2)) +
          Fintype.card P*(2*(2*M)+1)^2) ≤ k+capPassCost M := by
      unfold capPassCost capStateCount
      rw [show 2*(2*M)+1=4*M+1 by omega]
      change k + _ ≤ k + ((M+1)*Fintype.card P*(4*M+1)^2 +
        M*(Fintype.card P*(4*M+1)^2*((4*M+1)^2*2)) + Fintype.card P*(4*M+1)^2)
      gcongr
    refine ⟨U,bu.relax size Set.Subset.rfl,tu,fun p => ?_⟩
    have eq : (fun i => decide (rimSides (conf p).width h
        (conf p).b0 (conf p).t0 (conf p).bw (conf p).tw (conf p).useL (conf p).useR
        (fun y z => l p y z i=true) (fun y z => r p y z i=true))) =
        rimSignal (W:=W) A h y (conf p) := by
      funext i
      apply Bool.eq_iff_iff.mpr
      simp only [l,r,decide_eq_true_eq,rimSignal]
      rfl
    exact eq ▸ mem p
  obtain ⟨T₁,b₁,s₁,m₁⟩ := phase built Set.Subset.rfl Y 0 (by omega) bottom
    (fun p => vbL p 0) (fun p => vbR p 0)
  obtain ⟨T₂,b₂,s₂,m₂⟩ := phase b₁ s₁ (H-Z) Z (by omega) top
    (fun p => vbL p Z) (fun p => vbR p Z)
  obtain ⟨T₃,b₃,s₃,m₃⟩ := phase b₂ (s₁.trans s₂) (Z-Y) Y (by omega) left
    (fun p => vbL p Y) (fun p => by change -(M:Int)≤0 ∧ 0≤(M:Int); omega)
  obtain ⟨T₄,b₄,s₄,m₄⟩ := phase b₃ (s₁.trans (s₂.trans s₃)) (Z-Y) Y (by omega) right
    (fun p => by change -(M:Int)≤0 ∧ 0≤(M:Int); omega) (fun p => vbR p Y)
  obtain ⟨T,bt,s,mem⟩ := batch Finset.univ (endcapSignal (W:=W) (H:=H) (Y:=Y) (Z:=Z) A) 3 b₄ (by
    intro k U bu tu p _
    have a := tu (s₄ (s₃ (s₂ (m₁ p))))
    have b := tu (s₄ (s₃ (m₂ p)))
    have c := tu (s₄ (m₃ p))
    have d := tu (m₄ p)
    have cd := bu.andGate c d
    have bcd := cd.andGate (Set.mem_insert_of_mem _ b) (Set.mem_insert _ _)
    have abcd := bcd.andGate (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ a)) (Set.mem_insert _ _)
    have eq : conj (rimSignal (W:=W) A Y 0 (bottom p))
          (conj (rimSignal (W:=W) A (H-Z) Z (top p))
            (conj (rimSignal (W:=W) A (Z-Y) Y (left p)) (rimSignal (W:=W) A (Z-Y) Y (right p)))) =
          endcapSignal (W:=W) (H:=H) (Y:=Y) (Z:=Z) A p := by
      funext i
      apply Bool.eq_iff_iff.mpr
      simp only [conj,Bool.and_eq_true,rimSignal,endcapSignal,decide_eq_true_eq,endcaps,
        bottom,top,left,right,valueL,valueR,ite_true,ite_false,Nat.ne_of_gt hw,add_zero,leftOnly,rightOnly]
    exact ⟨_,abcd,(Set.subset_insert _ _).trans ((Set.subset_insert _ _).trans (Set.subset_insert _ _)),
      eq ▸ Set.mem_insert _ _⟩)
  refine ⟨T,?_,s₁.trans (s₂.trans (s₃.trans (s₄.trans s))),fun p => mem p (Finset.mem_univ _)⟩
  have eq : K+capPassCost M+capPassCost M+capPassCost M+capPassCost M+
      Fintype.card P*3 = K+capCost M := by
    unfold capCost
    change _ = K+(4*capPassCost M + 3*Fintype.card P)
    ring
  simp only [Finset.card_univ] at bt
  change Built x (K+capPassCost M+capPassCost M+capPassCost M+capPassCost M+Fintype.card P*3) T at bt
  rw [eq] at bt
  exact bt

end PEqualNP.Outside.L_lib_2212

namespace PEqualNP.Outside.L_lib_2212

open scoped Classical
open PEqualNP.Outside.L_lib_2212.Bank

variable {W H Y Z n : Nat} {L R : Fin (n+1) → Nat}
variable {samples inputs : Nat} {raw : Fin samples → Fin inputs → Bool}

noncomputable def nodeBit (L R : Fin (n+1) → Nat) (A : Fin samples → Menus)
    (x : Nat) (q : State (W+H+2)) : Col samples :=
  fun i => decide (node (Y:=Y) (Z:=Z) (L:=L) (R:=R) (A i) x q)

noncomputable def transBit (H Y Z : Nat) (L : Fin (n+1) → Nat) (U : Fin samples → Fin n → Int → Prop)
    {m : Nat} (x : Nat) (q r : State m) : Col samples :=
  fun i => decide (transition H Y Z L (U i) x q r)

theorem node_split (A : Menus) (x : Nat) (q : State (W+H+2)) :
    node (Y:=Y) (Z:=Z) (L:=L) (R:=R) A x q ↔
      node (Y:=Y) (Z:=Z) (L:=L) (R:=R) (fun _ _ _ => True) x q ∧
      ∀ r : Fin 4, A x (level Y Z H r) (color (rowValue Y Z q.1 (level Y Z H r))) := by
  constructor
  · rintro ⟨ys,tail⟩
    exact ⟨⟨fun y yr => ⟨trivial,(ys y yr).2⟩,tail⟩,
      fun r => (ys _ (level_rim Y Z H r)).1⟩
  · rintro ⟨⟨ys,tail⟩,menu⟩
    exact ⟨fun y yr => ⟨by simpa [level_axis yr] using menu (axis Y Z y),(ys y yr).2⟩,tail⟩

theorem buildNodeBits (D : Layout W H Y Z n L R) (A : Fin samples → Menus) {K S}
    (built : Built raw K S) (zero : (fun _ => false)∈S) (one : (fun _ => true)∈S)
    (rawA : ∀ x≤W, ∀ y≤H, ∀ z : Fin 3, (fun i => decide (A i x y z))∈S) :
    ∃ T, Built raw (K + (W+1)*Fintype.card (State (W+H+2))*4) T ∧ S⊆T ∧
      ∀ x≤W, ∀ q, nodeBit (W:=W) (H:=H) (Y:=Y) (Z:=Z) L R A x q∈T := by
  classical
  let h := fun t : Fin (W+1) × State (W+H+2) => nodeBit (W:=W) (H:=H) (Y:=Y) (Z:=Z) L R A t.1 t.2
  obtain ⟨T,bt,st,hit⟩ := batch Finset.univ h 4 built (by
    intro k U bu su t _
    obtain ⟨x,q⟩ := t
    let pins := fun r : Fin 4 => fun i => decide (A i x (level Y Z H r) (color (rowValue Y Z q.1 (level Y Z H r))))
    have rh (r : Fin 4) : level Y Z H r ≤ H := by
      have yr := level_rim Y Z H r
      have tall := D.tall
      have upper := D.upper
      rcases yr with e|e|e|e <;> omega
    obtain ⟨V,bv,uv,tests⟩ := allFold Finset.univ pins bu (su one)
      (fun r _ => su (rawA _ (by omega) _ (rh r) _))
    let valid := node (Y:=Y) (Z:=Z) (L:=L) (R:=R) (fun _ _ _ => True) x q
    refine ⟨V,by simpa using bv,uv,?_⟩
    by_cases ok : valid
    · convert tests using 1
      funext i
      apply Bool.eq_iff_iff.mpr
      simp only [h,nodeBit,decide_eq_true_eq,Finset.mem_univ,true_implies,pins]
      exact (node_split _ _ _).trans (and_iff_right ok)
    · have eq : h (x,q) = (fun _ => false) := by
        funext i
        change decide (node (Y:=Y) (Z:=Z) (L:=L) (R:=R) (A i) x q)=false
        exact decide_eq_false (fun yes => ok (node_split _ _ _ |>.mp yes).1)
      exact eq ▸ uv (su zero))
  exact ⟨T,by simpa [Fintype.card_prod] using bt,st,fun x hx q => hit (⟨x,by omega⟩,q) (Finset.mem_univ _)⟩

theorem trans_ready (D : Layout W H Y Z n L R) (U : Fin samples → Fin n → Int → Prop)
    {S : Set (Col samples)} (zero : (fun _ => false)∈S) (one : (fun _ => true)∈S)
    (rawU : ∀ j z, (fun i => decide (U i j z))∈S)
    {m : Nat} (x : Nat) (q r : State m) : transBit H Y Z L U x q r∈S := by
  classical
  let static := transition H Y Z L (fun _ _ => True) x q r
  by_cases ok : static
  · by_cases ex : ∃ j : Fin n, L j.succ=x+1
    · obtain ⟨j,evt⟩ := ex
      have eq : transBit H Y Z L U x q r=fun i => decide (U i j (shiftValue r-shiftValue q)) := by
        funext i
        apply Bool.eq_iff_iff.mpr
        simp only [transBit,decide_eq_true_eq]
        constructor
        · intro h; exact h.2.2 j evt
        · intro h
          refine ⟨ok.1,ok.2.1,?_⟩
          intro l el
          have js := D.strict.injective (evt.trans el.symm)
          have same := Fin.succ_inj.mp js
          simpa [←same] using h
      rw [eq]
      exact rawU _ _
    · have eq : transBit H Y Z L U x q r=fun _ => true := by
        funext i
        exact decide_eq_true ⟨ok.1,ok.2.1,fun j ev => (ex ⟨j,ev⟩).elim⟩
      exact eq ▸ one
  · have eq : transBit H Y Z L U x q r=fun _ => false := by
      funext i
      exact decide_eq_false (fun h => ok ⟨h.1,h.2.1,fun _ _ => trivial⟩)
    exact eq ▸ zero

end PEqualNP.Outside.L_lib_2212

namespace PEqualNP.Outside.L_lib_2212

open scoped Classical
open PEqualNP.Outside.L_lib_2212.Bank

def horizontalCost (W m : Nat) :=
  let P := Fintype.card (Row m)
  let Q := Fintype.card (State m)
  (W+1)*Q*4 + W*Q*Q + W*(P*Q*(Q*2)) + P*Q*2

noncomputable abbrev capBit {W H Y Z samples : Nat} (A : Fin samples → Menus) (p : Row (W+H+2))
    (q : State (W+H+2)) : Col samples := endcapSignal (W:=W) (H:=H) (Y:=Y) (Z:=Z) A (p,q)

theorem emitHorizontal {W H Y Z n : Nat} {L R : Fin (n+1) → Nat} (D : Layout W H Y Z n L R)
    {samples inputs : Nat} {raw : Fin samples → Fin inputs → Bool} {K S} (built : Built raw K S)
    (zero : (fun _ => false)∈S) (one : (fun _ => true)∈S)
    (A : Fin samples → Menus) (U : Fin samples → Fin n → Int → Prop)
    (rawA : ∀ x≤W, ∀ y≤H, ∀ z : Fin 3, (fun i => decide (A i x y z))∈S)
    (rawU : ∀ j z, (fun i => decide (U i j z))∈S)
    (cap : ∀ p q, capBit (W:=W) (H:=H) (Y:=Y) (Z:=Z) A p q∈S) :
    ∃ T, Built raw (K + horizontalCost W (W+H+2)) T ∧
      (fun i => decide (feasible W H Y Z L R (A i) (U i)))∈T := by
  classical
  let m := W+H+2
  let N := nodeBit (W:=W) (H:=H) (Y:=Y) (Z:=Z) L R A
  let E := transBit H Y Z L U (m:=m)
  let g (x : Nat) (_ : Row m) (a b : State m) := conj (E x a b) (N (x+1) b)
  let ini (p : Row m) (a : State m) := if a.1=p ∧ shiftValue a=0 then N 0 a else fun _ => false
  obtain ⟨B,hB,sb,nodes⟩ := buildNodeBits D A built zero one rawA
  let move := fun t : Fin W × State m × State m => conj (E t.1 t.2.1 t.2.2) (N (t.1+1) t.2.2)
  obtain ⟨C,hC,bc,moves⟩ := batch Finset.univ move 1 hB (by
    intro k T bt st t _
    obtain ⟨x,a,b⟩ := t
    have e := st (sb (trans_ready D U zero one rawU x a b))
    have v := st (nodes (x+1) (by omega) b)
    exact ⟨_,bt.andGate e v,Set.subset_insert _ _,Set.mem_insert _ _⟩)
  have start (p : Row m) (q : State m) : ini p q∈C := by
    by_cases ok : q.1=p ∧ shiftValue q=0 <;> simp [ini,ok,bc (nodes 0 (by omega) q),bc (sb zero),N]
  have gr (x : Nat) (hx:x<W) (p : Row m) (a b : State m) : g x p a b∈C :=
    moves (⟨x,hx⟩,a,b) (Finset.mem_univ _)
  obtain ⟨F,hF,cf,front⟩ := manyLayers hC (bc (sb zero)) ini g start W gr
  let endSignal := fun t : Row m × State m => conj (frontier ini g W t.1 t.2)
    (capBit (W:=W) (H:=H) (Y:=Y) (Z:=Z) A t.1 t.2)
  obtain ⟨J,hJ,fj,joined⟩ := batch Finset.univ endSignal 1 hF (by
    intro k T bt ft t _
    have a := ft (front t.1 t.2)
    have b := ft (cf (bc (sb (cap t.1 t.2))))
    exact ⟨_,bt.andGate a b,Set.subset_insert _ _,Set.mem_insert _ _⟩)
  obtain ⟨T,bt,_,hit⟩ := anyFold Finset.univ endSignal hJ (fj (cf (bc (sb zero)))) joined
  refine ⟨T,?_,?_⟩
  · convert bt using 1
    simp [horizontalCost,Fintype.card_prod,m,Nat.mul_assoc,Nat.add_assoc,Nat.mul_two]
  · convert hit using 1
    funext i
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Finset.mem_univ,true_and,endSignal,conj,Bool.and_eq_true,
      capBit,endcapSignal,frontier_iff,finite_sweep D]
    constructor
    · rintro ⟨p,h0,cols,edges,terminal⟩
      refine ⟨((p 0).1,p W),⟨p,rfl,?_,?_⟩,?_⟩
      · simp only [ini,h0,and_self,ite_true,N,nodeBit,decide_eq_true_eq]
        exact cols 0 (by omega)
      · intro x hx
        simpa only [g,conj,E,N,transBit,nodeBit,Bool.and_eq_true,decide_eq_true_eq] using
          (And.intro (edges x hx) (cols (x+1) (by omega)))
      · simpa [caps,h0] using terminal
    · rintro ⟨⟨first,last⟩,⟨p,eq,begin,steps⟩,finish⟩
      have h0 : (p 0).1=first ∧ shiftValue (p 0)=0 := by
        by_contra bad
        simp [ini,bad] at begin
      have cols (x) (hx : x≤W) : node (W:=W) (H:=H) (Y:=Y) (Z:=Z) (L:=L) (R:=R) (A i) x (p x) := by
        cases x with
        | zero => simpa [ini,h0,N,nodeBit] using begin
        | succ x =>
          have h := steps x (by omega)
          exact (show _ ∧ node (W:=W) (H:=H) (Y:=Y) (Z:=Z) (L:=L) (R:=R) (A i) (x+1) (p (x+1)) by
            simpa only [g,conj,E,N,transBit,nodeBit,Bool.and_eq_true,decide_eq_true_eq] using h).2
      refine ⟨p,h0.2,cols,?_,?_⟩
      · intro x hx
        have h := steps x hx
        exact (show transition H Y Z L (U i) x (p x) (p (x+1)) ∧ _ by
          simpa only [g,conj,E,N,transBit,nodeBit,Bool.and_eq_true,decide_eq_true_eq] using h).1
      · simpa [caps,h0.1,h0.2,eq] using finish

end PEqualNP.Outside.L_lib_2212

namespace PEqualNP.Outside.L_lib_2212
open scoped Classical
open PEqualNP.Outside.L_lib_2212.Bank

def flattenPair {m n : Nat} (a : Fin m → Fin n → Bool) : Fin (m*n) → Bool :=
  fun k => a (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

theorem flattenPair_at {m n : Nat} (a : Fin m → Fin n → Bool) (i : Fin m) (j : Fin n) :
    flattenPair a (finProdFinEquiv (i,j))=a i j := by simp [flattenPair]

theorem flattenPair_list {m n : Nat} (a : Fin m → Fin n → Bool) :
    List.ofFn (flattenPair a) = (List.ofFn fun i => List.ofFn (a i)).flatten := by
  rw [List.ofFn_mul]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  convert flattenPair_at a i j using 1
  apply congrArg (flattenPair a)
  apply Fin.ext
  dsimp [finProdFinEquiv]
  ac_rfl

abbrev Sample (W H n m : Nat) := (Fin (W+1) → Fin (H+1) → Fin 3 → Bool) × (Fin n → Fin (2*m+1) → Bool)
abbrev wiresN (W H n m : Nat) := (W+1)*((H+1)*3) + (n*(2*m+1)+2)

def bits {W H n m : Nat} (s : Sample W H n m) : Fin (wiresN W H n m) → Bool :=
  Fin.append (flattenPair fun x => flattenPair (s.1 x))
    (Fin.append (flattenPair s.2) ![false,true])

theorem bits_list {W H n m : Nat} (s : Sample W H n m) :
    List.ofFn (bits s) =
      (List.ofFn fun x => (List.ofFn fun y => List.ofFn (s.1 x y)).flatten).flatten ++
      (List.ofFn fun j => List.ofFn (s.2 j)).flatten ++ [false,true] := by
  unfold bits
  rw [List.ofFn_fin_append,List.ofFn_fin_append,flattenPair_list,flattenPair_list]
  simp only [flattenPair_list,List.append_assoc]
  rfl

def colorPin {W H : Nat} (n m : Nat) (x : Fin (W+1)) (y : Fin (H+1)) (c : Fin 3) :
    Fin (wiresN W H n m) := Fin.castAdd _ (finProdFinEquiv (x,finProdFinEquiv (y,c)))

def labelPin (W H : Nat) {n m : Nat} (j : Fin n) (z : Fin (2*m+1)) :
    Fin (wiresN W H n m) := Fin.natAdd _ (Fin.castAdd _ (finProdFinEquiv (j,z)))

def constPin (W H n m : Nat) (b : Fin 2) : Fin (wiresN W H n m) := Fin.natAdd _ (Fin.natAdd _ b)

theorem bits_color {W H n m} (s : Sample W H n m) (x y c) :
    bits s (colorPin n m x y c)=s.1 x y c := by simp [bits,colorPin,flattenPair_at]

theorem bits_label {W H n m} (s : Sample W H n m) (j z) :
    bits s (labelPin W H j z)=s.2 j z := by simp [bits,labelPin,flattenPair_at]

theorem bits_constant {W H n m} (s : Sample W H n m) (b : Fin 2) :
    bits s (constPin W H n m b)=![false,true] b := by simp [bits,constPin]

def colorMenu {W H n m} (s : Sample W H n m) : Menus := fun x y c =>
  ∃ (hx : x≤W) (hy : y≤H), s.1 ⟨x,by omega⟩ ⟨y,by omega⟩ c = true

def windMenu {W H n m} (s : Sample W H n m) (j : Fin n) (w : Int) :=
  ∃ z : Fin (2*m+1), s.2 j z = true ∧ w = 6*((z.val:Int)-(m:Int))

theorem windIndex_unique {m : Nat} {w : Int} {i j : Fin (2*m+1)}
    (a : w=6*((i.val:Int)-(m:Int))) (b : w=6*((j.val:Int)-(m:Int))) : i=j :=
  Fin.ext (by omega)

theorem colorMenu_at {W H n m} (s : Sample W H n m) (x : Fin (W+1)) (y : Fin (H+1)) (c : Fin 3) :
    colorMenu s x.val y.val c ↔ s.1 x y c=true := by
  constructor
  · rintro ⟨_,_,h⟩; exact h
  · intro h; exact ⟨by omega,by omega,h⟩

end PEqualNP.Outside.L_lib_2212

namespace PEqualNP.Outside.L_lib_2212
open scoped Classical
open PEqualNP.Outside.L_lib_2212.Bank

noncomputable def unpack (W H n m : Nat) : Fin (Fintype.card (Sample W H n m)) ≃ Sample W H n m :=
  (Fintype.equivFin _).symm

noncomputable def boardInputs (W H n m : Nat) (i : Fin (Fintype.card (Sample W H n m))) :=
  bits (unpack W H n m i)

def pins {k v : Nat} (x : Fin k → Fin v → Bool) : Set (Col k) :=
  Set.range fun j : Fin v => fun i => x i j

theorem input_tests (W H n m : Nat) :
    let raw := boardInputs W H n m
    let sample := unpack W H n m
    (fun _ => false) ∈ pins raw ∧ (fun _ => true) ∈ pins raw ∧
    (∀ x≤W, ∀ y≤H, ∀ z : Fin 3, (fun i => decide (colorMenu (sample i) x y z))∈pins raw) ∧
    (∀ j w, (fun i => decide (windMenu (sample i) j w))∈pins raw) := by
  classical
  dsimp only
  refine ⟨⟨constPin W H n m 0,?_⟩,⟨constPin W H n m 1,?_⟩,?_,?_⟩
  · funext i; exact bits_constant _ 0
  · funext i; exact bits_constant _ 1
  · intro x hx y hy c
    let xf : Fin (W+1) := ⟨x,by omega⟩
    let yf : Fin (H+1) := ⟨y,by omega⟩
    use colorPin n m xf yf c
    funext i
    change bits (unpack W H n m i) (colorPin n m xf yf c)=_
    rw [bits_color]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact (colorMenu_at _ xf yf c).symm
  · intro j w
    by_cases ex : ∃ z : Fin (2*m+1), w=6*((z.val:Int)-m)
    · obtain ⟨z,eq⟩ := ex
      use labelPin W H j z
      funext i
      change bits (unpack W H n m i) (labelPin W H j z)=_
      rw [bits_label]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · intro yes; exact ⟨z,yes,eq⟩
      · rintro ⟨v,yes,eq'⟩
        have vz := windIndex_unique eq' eq
        simpa [vz] using yes
    · use constPin W H n m 0
      funext i
      change bits (unpack W H n m i) (constPin W H n m 0)=_
      rw [bits_constant]
      symm
      apply decide_eq_false
      rintro ⟨z,_,eq⟩
      exact ex ⟨z,eq⟩

end PEqualNP.Outside.L_lib_2212

namespace PEqualNP.Outside.L_lib_2212

theorem total_cost {W m : Nat} (wm : W ≤ m) (pos : 0 < m) :
    capCost m + horizontalCost W m ≤ (32*m)^20 := by
  have mono : horizontalCost W m ≤ horizontalCost m m := by unfold horizontalCost; dsimp only; gcongr
  apply (Nat.add_le_add_left mono (capCost m)).trans
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  simp [capCost,capPassCost,capStateCount,CapParameter,horizontalCost,Row,State,Fintype.card_prod]
  ring_nf
  omega

end PEqualNP.Outside.L_lib_2212

namespace PEqualNP.Outside.L_lib_2212
open scoped Classical
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open PEqualNP.Outside.L_lib_2212.Bank

theorem synthesized {W H Y Z n : Nat} {L R : Fin (n+1) → Nat} (D : Layout W H Y Z n L R) :
    let m := W+H+2
    ∃ T : Circuit, Monotone2 T ∧ ReadsBack (wiresN W H n m) T ∧
      T.output < wiresN W H n m + T.size ∧ T.size ≤ (32*m)^20 ∧
      ∀ s : Sample W H n m, (T.wires (List.ofFn (bits s))).getD T.output false=true ↔
        feasible W H Y Z L R (colorMenu s) (windMenu s) := by
  classical
  let m := W+H+2
  let samples := unpack W H n m
  let raw := boardInputs W H n m
  let A := fun i => colorMenu (samples i)
  let U := fun i => windMenu (samples i)
  obtain ⟨zero,one,colors,labels⟩ := input_tests W H n m
  have begin : Built raw 0 (pins raw) := start
  have tall := D.tall
  have upper := D.upper
  obtain ⟨S,built,sub,caps⟩ := buildCaps (W:=W) (H:=H) (Y:=Y) (Z:=Z) begin zero one D.Wpos (by omega) (by omega) A
    (fun x hx y hy z => colors x hx y hy (color z))
  obtain ⟨T,done,hit⟩ := emitHorizontal D built (sub zero) (sub one) A U
    (fun x hx y hy z => sub (colors x hx y hy z)) (fun j z => sub (labels j z))
    (fun p q => caps (p,q))
  obtain ⟨gs,mono,back,size,wires⟩ := done
  obtain ⟨out,outLess,spec⟩ := wires _ hit
  refine ⟨⟨gs,out⟩,mono,back,outLess,?_,?_⟩
  · change gs.length ≤ (32*m)^20
    have budget := total_cost (W:=W) (m:=m) (by dsimp [m]; omega) (by dsimp [m]; omega)
    exact size.trans (by simpa [m] using budget)
  · intro s
    let i := samples.symm s
    have h := congrFun spec i
    change ((Circuit.mk gs 0).wires (List.ofFn (bits (samples i)))).getD out false =
      decide (feasible W H Y Z L R (colorMenu (samples i)) (windMenu (samples i))) at h
    have eq : samples i=s := samples.apply_symm_apply s
    rw [eq] at h
    change ((Circuit.mk gs 0).wires (List.ofFn (bits s))).getD out false=true ↔ _
    rw [h,decide_eq_true_eq]

end PEqualNP.Outside.L_lib_2212

open PEqualNP.Outside.L_lib_2212

theorem PEqualNP.Outside.L_lib_2212 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ W H Y Z n : Nat, 0 < n → 0 < Y → Y+2 ≤ Z → Z < H →
  ∀ L R : Fin (n+1) → Nat, L 0 = 0 → R (Fin.last n) = W →
  (∀ j, L j ≤ R j) → (∀ j : Fin n, R j.castSucc + 2 ≤ L j.succ) →
  let C := Nat → Nat → Fin 3
  let bridge := fun (j : Fin (n+1)) (x : Nat) => L j ≤ x ∧ x ≤ R j
  let mesh := fun (x y : Nat) => x ≤ W ∧ y ≤ H ∧ (y ≤ Y ∨ Z ≤ y ∨ ∃ j, bridge j x)
  let proper := fun (f : C) => ∀ x y, mesh x y →
    (mesh (x+1) y → f x y ≠ f (x+1) y) ∧ (mesh x (y+1) → f x y ≠ f x (y+1))
  let step := fun (u v : Fin 3) => if (u.val+1) % 3 = v.val then (1 : Int) else -1
  let wind := fun (f : C) (j : Fin n) =>
    let a := R j.castSucc
    let b := L j.succ
    (∑ t ∈ Finset.range (b-a), (step (f (a+t) Y) (f (a+t+1) Y) - step (f (a+t) Z) (f (a+t+1) Z))) +
    (∑ t ∈ Finset.range (Z-Y), (step (f b (Y+t)) (f b (Y+t+1)) - step (f a (Y+t)) (f a (Y+t+1))))
  let X := Fin (W+1)
  let V := Fin (H+1)
  let m := W+H+2
  let Label := Fin (2*m+1)
  let inputs := 3*(W+1)*(H+1) + n*(2*m+1) + 2
  ∃ T : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 T ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack inputs T ∧
    T.output < inputs+T.size ∧ T.size ≤ (32*m)^20 ∧
    ∀ (A : X → V → Fin 3 → Bool) (U : Fin n → Label → Bool),
      let colors := (List.ofFn (fun x : X => (List.ofFn (fun y : V => List.ofFn (A x y))).flatten)).flatten
      let labels := (List.ofFn (fun j : Fin n => List.ofFn (U j))).flatten
      ((T.wires (colors ++ labels ++ [false,true])).getD T.output false = true ↔
       ∃ f : C, proper f ∧
         (∀ (x : X) (y : V), (x.val = 0 ∨ x.val = W ∨ y.val = 0 ∨ y.val = Y ∨ y.val = Z ∨ y.val = H) →
            A x y (f x.val y.val) = true) ∧
         ∀ j, ∃ z : Label, U j z = true ∧ wind f j = 6*((z.val : Int)-(m : Int)))) := by
  classical
  intro W H Y Z n hn hy gap hz L R hl hr ordered space
  let D : Layout W H Y Z n L R := ⟨hn,hy,gap,hz,hl,hr,ordered,space⟩
  let m := W+H+2
  obtain ⟨T,mono,back,out,size,spec⟩ := synthesized D
  have count : wiresN W H n m=3*(W+1)*(H+1)+n*(2*m+1)+2 := by unfold wiresN; ring
  dsimp only [m] at count
  rw [count] at back out
  refine ⟨T,mono,back,out,size,?_⟩
  intro A U
  have computation := spec (A,U)
  rw [bits_list] at computation
  have agree (u v : Fin 3) (d : Decidable ((u.val+1) % 3 = v.val)) :
      @ite Int ((u.val+1) % 3 = v.val) d 1 (-1) = step u v := by
    by_cases h : (u.val+1) % 3 = v.val <;> simp [step,h]
  apply computation.trans
  constructor
  · rintro ⟨f,ok,allowed,wind⟩
    refine ⟨f,ok,?_,by simpa only [windMenu,postedWind,agree] using wind⟩
    intro x y boundary
    exact (colorMenu_at (A,U) x y _).mp (allowed x (by omega) y (by omega) boundary)
  · rintro ⟨f,ok,allowed,wind⟩
    refine ⟨f,ok,?_,by simpa only [windMenu,postedWind,agree] using wind⟩
    intro x hx y hy boundary
    let xf : Fin (W+1) := ⟨x,by omega⟩
    let yf : Fin (H+1) := ⟨y,by omega⟩
    exact (colorMenu_at (A,U) xf yf _).mpr (allowed xf yf boundary)
