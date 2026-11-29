import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Basic
import Mathlib.Logic.Relation
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Int.ConditionallyCompleteOrder
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

-- Physical wall and height correspondence from merged upstream proof L-lib-2777, PR #66664.

namespace PEqualNP.Outside.L_lib_2803.Plane
abbrev V (m : Nat) := Fin (m+1) × Fin (m+1)
abbrev E (m : Nat) := V m × Bool
abbrev Color := Nat → Nat → Fin 3
def ok {m} (e : E m) := if e.2 then e.1.2.val < m else e.1.1.val < m
def X {m} (p : V m) := 120*p.2.val+20
def Y {m} (p : V m) := 120*p.1.val+60*(p.2.val % 2)+20
def other {m} (p : V m) := 120*p.1.val+60*((p.2.val+1) % 2)+20
def W (m : Nat) := 120*m+100
def cx {m} (e : E m) := X e.1+(if e.2 then 60 else 0)
def cy {m} (e : E m) := if e.2 then 120*e.1.1.val+51 else Y e.1+61
def core (m x y : Nat) := ∀ e : E m,ok e → ¬(cx e-8<x ∧ x<cx e+8 ∧ y=cy e)
def live (m x y : Nat) := core m x y ∨ ∃ e : E m,ok e ∧ x=cx e ∧ y=cy e
def track {m} (e : E m) (x y : Nat) := if e.2 then
  (y=Y e.1 ∧ X e.1≤x ∧ x≤cx e) ∨ (y=other e.1 ∧ cx e≤x ∧ x≤X e.1+120) ∨
  (x=cx e ∧ min (Y e.1) (other e.1)≤y ∧ y ≤ max (Y e.1) (other e.1))
  else x=X e.1 ∧ Y e.1≤y ∧ y≤Y e.1+120
def pin (m x y : Nat) := (x+y) % 2=0 ∧ core m x y ∧ ((∃ p : V m,x=X p ∧ y=Y p) ∨ ∃ e : E m,ok e ∧ track e x y)
def step (u v : Fin 3) : Int := if (u.val+1) % 3=v.val then 1 else -1
def east (f : Color) (x y : Nat) := step (f x y) (f (x+1) y)
def north (f : Color) (x y : Nat) := step (f x y) (f x (y+1))
def rim (f : Color) (x z y t : Nat) := (∑ j∈Finset.range (z-x),east f (x+j) y) +
  (∑ j∈Finset.range (t-y),north f z (y+j)) - (∑ j∈Finset.range (z-x),east f (x+j) t) -
  (∑ j∈Finset.range (t-y),north f x (y+j))
def next {m} (e : E m) (p : V m) := if e.2 then e.1.1=p.1 ∧ p.2.val=e.1.2.val+1 else e.1.2=p.2 ∧ p.1.val=e.1.1.val+1
def forward {m} (e : E m) := e.2=false ∨ e.1.2.val % 2=0
def legal (m : Nat) (f : Color) := ∀ x≤W m,∀ y≤W m,live m x y →
  (x<W m → live m (x+1) y → f x y ≠ f (x+1) y) ∧ (y<W m → live m x (y+1) → f x y≠f x (y+1))
def labels {m} (z : E m → Int) := ∃ k : V m → Int,∀ e,ok e → ∀ p,next e p → z e=if e.2=false ∨ e.1.2.val % 2=0 then k e.1-k p else k p-k e.1
def walls {m} (z : E m → Int) := ∃ f : Color, legal m f ∧ (∀ x≤W m,∀ y≤W m,pin m x y → f x y=0) ∧
  ∀ e,ok e → rim f (cx e-8) (cx e+8) (cy e-1) (cy e+1)=0 ∧ rim f (cx e-8) (cx e) (cy e-1) (cy e+1)=6*z e
end PEqualNP.Outside.L_lib_2803.Plane

namespace PEqualNP.Outside.L_lib_2803.Plane
def checkHeight (x y : Nat) : Int := ((x+y) % 2 : Nat)
def checkColor (x y : Nat) : Fin 3 := ⟨(x+y) % 2,by omega⟩
theorem checkEdges (x y : Nat) :
    east checkColor x y = checkHeight (x+1) y - checkHeight x y ∧
    north checkColor x y = checkHeight x (y+1) - checkHeight x y := by
  unfold east north step checkColor checkHeight
  dsimp
  split_ifs <;> omega
theorem telescope (g : Nat → Int) (a n : Nat) :
    (∑ j∈Finset.range n, (g (a+j+1)-g (a+j)))=g (a+n)-g a := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih]; simp [Nat.add_assoc]
theorem checkRim {a b y t : Nat} (ab : a≤b) (yt : y≤t) :
    rim checkColor a b y t = 0 := by
  unfold rim
  simp_rw [(checkEdges _ _).1,(checkEdges _ _).2]
  rw [telescope (fun x => checkHeight x y),telescope (checkHeight b),
      telescope (fun x => checkHeight x t),telescope (checkHeight a)]
  rw [show a+(b-a)=b by omega,show y+(t-y)=t by omega]
  ring
theorem zeroCase {m} {z : E m → Int} (zero : ∀ e, ok e → z e=0) : labels z ∧ walls z := by
  constructor
  · refine ⟨fun _ => 0,?_⟩
    intro e he p _
    simp [zero e he]
  · refine ⟨checkColor,?_,?_,?_⟩
    · intro x hx y hy ha
      constructor <;> intro _ _ eq <;> have h := congrArg Fin.val eq <;> simp [checkColor] at h <;> omega
    · intro x hx y hy hp
      apply Fin.ext
      exact hp.1
    · intro e he
      constructor
      · apply checkRim <;> omega
      · rw [zero e he,Int.mul_zero]; apply checkRim <;> omega
end PEqualNP.Outside.L_lib_2803.Plane

namespace PEqualNP.Outside.L_lib_2803.Plane
theorem evenCore (m x y : Nat) (h : y % 2=0) : core m x y := by
  rintro ⟨⟨r,c⟩,b⟩ _ ⟨_,_,e⟩
  cases b <;> simp [cy,Y] at e <;> omega
theorem xlow {m} (e : E m) : 8 ≤ cx e := by rcases e with ⟨⟨r,c⟩,b⟩; cases b <;> simp [cx,X] <;> omega
theorem leftCore (m y : Nat) : core m 0 y := by intro e _ h; omega
theorem wallSep {m} (e d : E m) (h : cy d=cy e) : cx d=cx e ∨ cx d+16 ≤ cx e ∨ cx e+16 ≤ cx d := by
  rcases e with ⟨⟨r,c⟩,b⟩
  rcases d with ⟨⟨u,v⟩,t⟩
  cases b <;> cases t <;> simp [cx,cy,X,Y] at * <;> omega
theorem endsCore {m} (e : E m) : core m (cx e-8) (cy e) ∧ core m (cx e+8) (cy e) := by
  constructor <;> intro d hd ⟨l,r,h⟩ <;> have := wallSep e d h.symm <;> omega
theorem wallBounds {m} (e : E m) (ok' : ok e) : cx e+8 ≤ W m ∧ 1 ≤ cy e ∧ cy e+1 ≤ W m ∧ cy e % 2=1 := by
  rcases e with ⟨⟨r,c⟩,b⟩
  have rc := r.isLt
  have cc := c.isLt
  cases b <;> simp [cx,cy,X,Y,W,ok] at * <;> omega
def row (f : Color) (x y : Nat) := ∑ i∈Finset.range x,east f i y
def vert (f : Color) (x y : Nat) := ∑ i∈Finset.range y,north f x i
theorem rangeDiff (f : Nat → Int) {a b : Nat} (ab : a ≤ b) :
    (∑ j∈Finset.range (b-a),f (a+j))=(∑ i∈Finset.range b,f i)-(∑ i∈Finset.range a,f i) := by
  have h := Finset.sum_range_add f a (b-a)
  rw [Nat.add_sub_of_le ab] at h
  omega
theorem rimEq (f : Color) {a b y t : Nat} (ab : a ≤ b) (yt : y ≤ t) :
    rim f a b y t=(row f b y-row f a y)+(vert f b t-vert f b y)-
      (row f b t-row f a t)-(vert f a t-vert f a y) := by
  unfold rim row vert
  rw [rangeDiff (fun x => east f x y) ab,rangeDiff (north f b) yt,rangeDiff (fun x => east f x t) ab,rangeDiff (north f a) yt]
theorem splitX (f : Color) {a b c y t : Nat} (ab : a ≤ b) (bc : b ≤ c) (yt : y ≤ t) :
    rim f a c y t=rim f a b y t+rim f b c y t := by rw [rimEq _ (ab.trans bc) yt,rimEq _ ab yt,rimEq _ bc yt]; ring
theorem splitY (f : Color) {a b y s t : Nat} (ab : a ≤ b) (ys : y ≤ s) (st : s ≤ t) :
    rim f a b y t=rim f a b y s+rim f a b s t := by rw [rimEq _ ab (ys.trans st),rimEq _ ab ys,rimEq _ ab st]; ring
theorem square (f : Color) {m x y : Nat} (law : legal m f) (hx : x<W m) (hy : y<W m)
    (a : live m x y) (b : live m (x+1) y) (c : live m (x+1) (y+1)) (d : live m x (y+1)) :
    rim f x (x+1) y (y+1)=0 := by
  have cycle : ∀ a b c d : Fin 3,a≠b → b≠c → d≠c → a≠d → step a b+step b c-step d c-step a d=0 := by decide
  simpa [rim,east,north] using cycle _ _ _ _ ((law x hx.le y hy.le a).1 hx b)
    ((law _ hx _ hy.le b).2 hy c) ((law _ hx.le _ hy d).1 hx c) ((law _ hx.le _ hy.le a).2 hy d)
theorem bandZero {m} {f : Color} (law : legal m f)
    (whole : ∀ e : E m,ok e → rim f (cx e-8) (cx e+8) (cy e-1) (cy e+1)=0)
    {y} (even : y % 2=0) (yw : y+2 ≤ W m) (x) (xw : x ≤ W m) (safe : core m x (y+1)) :
    rim f 0 x y (y+2)=0 := by
  classical
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    cases x with
    | zero => simp [rim]
    | succ x =>
      by_cases prev : core m x (y+1)
      · have r0 := ih x (by omega) (by omega) prev
        have b0 (a : Nat) : live m a y := Or.inl (evenCore _ _ _ even)
        have b2 (a : Nat) : live m a (y+2) := Or.inl (evenCore _ _ _ (by omega))
        have hx : x<W m := by omega
        have low := square f law hx (by omega : y<W m) (b0 _) (b0 _) (Or.inl safe) (Or.inl prev)
        have high := square f law hx (by omega : y+1<W m) (Or.inl prev) (Or.inl safe) (b2 _) (b2 _)
        rw [splitX f (b:=x) (by omega) (by omega) (by omega),r0,
          splitY f (s:=y+1) (by omega) (by omega) (by omega),low,high]
        simp
      · unfold core at prev
        push_neg at prev
        obtain ⟨e,he,hl,hr,eq⟩ := prev
        have bound := xlow e
        have nxt := safe e he
        have right : x+1=cx e+8 := by omega
        have bot : cy e-1=y := by omega
        have top : cy e+1=y+2 := by omega
        have left : core m (cx e-8) (y+1) := by rw [eq]; exact (endsCore e).1
        have rest := ih (cx e-8) (by omega) (by omega) left
        have hrim := whole e he
        rw [bot,top] at hrim
        rw [right,splitX f (b:=cx e-8) (by omega) (by omega) (by omega),rest,hrim]
        simp
end PEqualNP.Outside.L_lib_2803.Plane

namespace PEqualNP.Outside.L_lib_2803.Plane
def height (f : Color) (x y : Nat) : Int := vert f 0 y + row f x y
theorem bandRise {m} {f : Color} (law : legal m f)
    (whole : ∀ e : E m,ok e → rim f (cx e-8) (cx e+8) (cy e-1) (cy e+1)=0)
    {x y : Nat} (ev : y % 2=0) (yw : y+2 ≤ W m) (xw : x ≤ W m) (safe : core m x (y+1)) :
    height f x (y+2)-height f x y=north f x y+north f x (y+1) := by
  have r := bandZero law whole ev yw x xw safe
  rw [rimEq _ (Nat.zero_le _) (by omega)] at r
  simp only [row,Finset.range_zero,Finset.sum_empty] at r
  have d : vert f x (y+2)=vert f x y+north f x y+north f x (y+1) := by
    simp [vert,Finset.sum_range_succ]
  unfold height row
  omega
theorem returnStep (a b : Fin 3) (h : a≠b) : step a b+step b a=0 := by
  revert a b
  decide
theorem pairEast {m x y} {f : Color} (law : legal m f)
    (xw : x+2 ≤ W m) (yw : y ≤ W m) (ev : y % 2=0) (eq : f (x+2) y=f x y) :
    height f (x+2) y=height f x y := by
  have a := (law x (by omega) y yw (Or.inl (evenCore _ _ _ ev))).1
    (by omega) (Or.inl (evenCore _ _ _ ev))
  have z := returnStep _ _ a
  unfold height row east
  simp only [Finset.sum_range_succ]
  rw [eq]
  omega
theorem pairNorth {m x y} {f : Color} (law : legal m f)
    (whole : ∀ e : E m,ok e → rim f (cx e-8) (cx e+8) (cy e-1) (cy e+1)=0)
    (xw : x ≤ W m) (yw : y+2 ≤ W m) (ev : y % 2=0) (safe : core m x (y+1))
    (eq : f x (y+2)=f x y) : height f x (y+2)=height f x y := by
  have r := bandRise law whole ev yw xw safe
  have a := (law x xw y (by omega) (Or.inl (evenCore _ _ _ ev))).2 (by omega) (Or.inl safe)
  have z := returnStep _ _ a
  unfold north at r
  rw [eq] at r
  omega
theorem halfRise {m} {f : Color} (law : legal m f)
    (whole : ∀ e : E m,ok e → rim f (cx e-8) (cx e+8) (cy e-1) (cy e+1)=0)
    (e : E m) (he : ok e) (eq : f (cx e) (cy e+1)=f (cx e) (cy e-1)) :
    rim f (cx e-8) (cx e) (cy e-1) (cy e+1)=height f (cx e) (cy e-1)-height f (cx e) (cy e+1) := by
  obtain ⟨wx,lo,wy,odd⟩ := wallBounds e he
  let b := cy e-1
  have hb : b+1=cy e := by dsimp [b]; omega
  have ht : b+2=cy e+1 := by omega
  have ev : b % 2=0 := by omega
  have left := bandZero law whole ev (by omega) (cx e-8) (by omega) (hb ▸ (endsCore e).1)
  have add := splitX f (a:=0) (b:=cx e-8) (c:=cx e) (y:=b) (t:=b+2) (by omega) (by omega) (by omega)
  rw [left,zero_add] at add
  have liveMid : live m (cx e) (b+1) := by rw [hb]; exact Or.inr ⟨e,he,rfl,rfl⟩
  have ne := (law (cx e) (by omega) b (by omega) (Or.inl (evenCore _ _ _ ev))).2 (by omega) liveMid
  have z := returnStep _ _ ne
  have eq' : f (cx e) (b+2)=f (cx e) b := by rw [ht]; exact eq
  have d : vert f (cx e) (b+2)=vert f (cx e) b := by
    simp only [vert,Finset.sum_range_succ,north]
    rw [eq']
    omega
  change rim f (cx e-8) (cx e) b (cy e+1)=height f (cx e) b-height f (cx e) (cy e+1)
  rw [←ht,←add,rimEq _ (Nat.zero_le _) (by omega),d]
  simp only [height,row,Finset.range_zero,Finset.sum_empty]
  ring
end PEqualNP.Outside.L_lib_2803.Plane

namespace PEqualNP.Outside.L_lib_2803.Plane
theorem evenWalk (g : Nat → Int) {a b : Nat} (ab : a ≤ b) (ae : a % 2=0) (be : b % 2=0)
    (step2 : ∀ j, a ≤ j → j+2 ≤ b → j % 2=0 → g (j+2)=g j) : g a=g b := by
  have walk (k : Nat) (h : a+2*k ≤ b) : g (a+2*k)=g a := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show a+2*(k+1)=(a+2*k)+2 by omega,step2 _ (by omega) (by omega) (by omega)]
      exact ih (by omega)
  obtain ⟨k,hk⟩ : ∃ k, b=a+2*k := ⟨(b-a)/2,by omega⟩
  exact hk ▸ (walk k (by omega)).symm
theorem evenWalkBoth (g : Nat → Int) {a b : Nat} (ae : a % 2=0) (be : b % 2=0)
    (step2 : ∀ j, min a b ≤ j → j+2 ≤ max a b → j % 2=0 → g (j+2)=g j) : g a=g b := by
  rcases le_total a b with h|h
  · exact evenWalk g h ae be (by simpa [min_eq_left h,max_eq_right h] using step2)
  · exact (evenWalk g h be ae (by simpa [min_eq_right h,max_eq_left h] using step2)).symm
theorem evenX {m} (p : V m) : X p % 2=0 := by unfold X; omega
theorem evenY {m} (p : V m) : Y p % 2=0 := by unfold Y; omega
theorem evenCx {m} (e : E m) : cx e % 2=0 := by rcases e with ⟨p,b⟩; cases b <;> simp [cx,X] <;> omega
theorem vertexBounds {m} (p : V m) : X p ≤ W m ∧ Y p ≤ W m := by
  obtain ⟨r,c⟩ := p
  have rh := r.isLt
  have ch := c.isLt
  simp [X,Y,W]
  omega
theorem rowTrack {m} (e : E m) (p : V m) (incident : p=e.1 ∨ next e p)
    {j} (hj : min (X p) (cx e) ≤ j) (jh : j ≤ max (X p) (cx e)) :
    track e j (Y p) := by
  rcases e with ⟨⟨r,c⟩,b⟩
  rcases p with ⟨s,t⟩
  rcases incident with eq|hn
  · cases eq
    cases b <;> simp [X,Y,track,cx,other] at * <;> omega
  · cases b <;> simp [next] at hn <;> obtain ⟨eq,h⟩ := hn <;> subst_vars <;>
      simp [track,cx,X,Y,other,h] at * <;> omega
def bottom {m} (e : E m) := if e.2 then 120*e.1.1.val+20 else Y e.1
def topY {m} (e : E m) := if e.2 then 120*e.1.1.val+80 else Y e.1+120
theorem columnTrack {m} (e : E m) {j} (hj : bottom e ≤ j) (jh : j ≤ topY e) : track e (cx e) j := by
  rcases e with ⟨⟨r,c⟩,b⟩
  cases b <;> simp [track,cx,Y,X,other,bottom,topY] at * <;> omega
theorem columnSafe {m} (e : E m) {j} (hj : bottom e ≤ j) (jh : j ≤ topY e) (hne : j≠cy e) :
    core m (cx e) j := by
  rintro ⟨⟨s,t⟩,d⟩ _ ⟨hl,hr,hj'⟩
  rcases e with ⟨⟨r,c⟩,b⟩
  cases b <;> cases d <;> simp [cx,cy,Y,X,bottom,topY] at * <;> omega
theorem levels {m} (e : E m) (p : V m) (hn : next e p) :
    (if e.2=false ∨ e.1.2.val % 2=0 then Y e.1=bottom e ∧ Y p=topY e
      else Y e.1=topY e ∧ Y p=bottom e) := by
  rcases e with ⟨⟨r,c⟩,b⟩
  rcases p with ⟨s,t⟩
  cases b <;> simp [next] at hn <;> obtain ⟨eq,h⟩ := hn <;> subst_vars <;>
    simp [Y,bottom,topY,h] <;> (try split) <;> omega
theorem columnLimits {m} (e : E m) (he : ok e) :
    bottom e % 2=0 ∧ topY e % 2=0 ∧ bottom e ≤ cy e-1 ∧ cy e+1 ≤ topY e ∧ topY e ≤ W m := by
  rcases e with ⟨⟨r,c⟩,b⟩
  have rh := r.isLt
  have ch := c.isLt
  cases b <;> simp [bottom,topY,Y,cy,W,ok] at * <;> omega
end PEqualNP.Outside.L_lib_2803.Plane

namespace PEqualNP.Outside.L_lib_2803.Plane
def fixedPins {m} (f : Color) := ∀ x ≤ W m,∀ y ≤ W m,pin m x y → f x y=0
def wholeWall {m} (f : Color) := ∀ e : E m,ok e → rim f (cx e-8) (cx e+8) (cy e-1) (cy e+1)=0
theorem fromTrack {m} {f : Color} (fixed : fixedPins (m:=m) f) (e : E m) (he : ok e)
    {x y} (xw : x ≤ W m) (yw : y ≤ W m) (ex : x % 2=0) (ey : y % 2=0) (tr : track e x y) : f x y=0 :=
  fixed x xw y yw ⟨by omega,evenCore _ _ _ ey,Or.inr ⟨e,he,tr⟩⟩
theorem rowJoin {m} {f : Color} (law : legal m f) (fixed : fixedPins (m:=m) f)
    (e : E m) (he : ok e) (p : V m) (inc : p=e.1 ∨ next e p) :
    height f (X p) (Y p)=height f (cx e) (Y p) := by
  have ⟨px,py⟩ := vertexBounds p
  have ⟨wx,_,_⟩ := wallBounds e he
  apply evenWalkBoth (fun j => height f j (Y p)) (evenX p) (evenCx e)
  intro j hj jh ej
  have pinAt (k : Nat) (lo : min (X p) (cx e) ≤ k) (hi : k ≤ max (X p) (cx e)) (ek : k % 2=0) : f k (Y p)=0 :=
    fromTrack fixed e he (by omega) py ek (evenY p) (rowTrack e p inc lo hi)
  exact pairEast law (by omega) py (evenY p) (by rw [pinAt (j+2) (by omega) jh (by omega),pinAt j hj (by omega) ej])
theorem columnJoin {m} {f : Color} (law : legal m f) (whole : wholeWall (m:=m) f) (fixed : fixedPins (m:=m) f)
    (e : E m) (he : ok e) :
    height f (cx e) (bottom e)=height f (cx e) (cy e-1) ∧
    height f (cx e) (cy e+1)=height f (cx e) (topY e) ∧
    f (cx e) (cy e+1)=f (cx e) (cy e-1) := by
  obtain ⟨wx,lo,wy,odd⟩ := wallBounds e he
  obtain ⟨eb,et,lb,ut,tw⟩ := columnLimits e he
  have pinAt (k : Nat) (lo : bottom e ≤ k) (hi : k ≤ topY e) (ek : k % 2=0) : f (cx e) k=0 :=
    fromTrack fixed e he (by omega) (by omega) (evenCx e) ek (columnTrack e lo hi)
  have pair (j : Nat) (lo : bottom e ≤ j) (hi : j+2 ≤ topY e) (ev : j % 2=0) (valid : j+1≠cy e) :
      height f (cx e) (j+2)=height f (cx e) j :=
    pairNorth law whole (by omega) (by omega) ev (columnSafe e (by omega) (by omega) valid)
      (by rw [pinAt (j+2) (by omega) hi (by omega),pinAt j lo (by omega) ev])
  constructor
  · apply evenWalk (height f (cx e)) lb eb (by omega)
    intro j l h ev
    exact pair _ l (by omega) ev (by omega)
  constructor
  · apply evenWalk (height f (cx e)) ut (by omega) et
    intro j l h ev
    exact pair _ (by omega) h ev (by omega)
  · rw [pinAt _ (by omega) ut (by omega),pinAt _ lb (by omega) (by omega)]
theorem necessary {m} {z : E m → Int} (w : walls z) : labels z := by
  obtain ⟨f,law,fixed,rims⟩ := w
  have whole : wholeWall (m:=m) f := fun e he => (rims e he).1
  refine ⟨fun p => height f (X p) (Y p) / 6,?_⟩
  intro e he p hn
  have a := rowJoin law fixed e he e.1 (Or.inl rfl)
  have b := rowJoin law fixed e he p (Or.inr hn)
  obtain ⟨l,u,eq⟩ := columnJoin law whole fixed e he
  have r := halfRise law whole e he eq
  have score := (rims e he).2
  have orient := levels e p hn
  split <;> rename_i cond <;> simp [cond] at orient <;> obtain ⟨v1,v2⟩ := orient <;>
    rw [v1] at a <;> rw [v2] at b <;> dsimp only <;> rw [v1,v2] <;> omega
end PEqualNP.Outside.L_lib_2803.Plane

namespace PEqualNP.Outside.L_lib_2803.Plane
abbrev Plane := Nat → Nat → Int
def shade (h : Int) : Fin 3 := ⟨(h % 3).toNat,by omega⟩
theorem shadeStep {a b : Int} (s : b-a=1 ∨ b-a= -1) :
    shade a≠shade b ∧ step (shade a) (shade b)=b-a := by
  constructor
  · intro eq
    have := congrArg Fin.val eq
    simp [shade] at this
    omega
  · unfold step shade
    dsimp
    split <;> omega
noncomputable def fill (m : Nat) (h : Plane) : Color := by
  classical
  exact fun x y => if core m x y then shade (h x y) else 1
theorem fillCore {m} {h : Plane} {x y} (hc : core m x y) : fill m h x y=shade (h x y) := by
  classical
  simp [fill,hc]
theorem fillGap {m} {h : Plane} {x y} (hc : ¬core m x y) : fill m h x y=1 := by
  classical
  simp [fill,hc]
def slope (m : Nat) (h : Plane) := ∀ x y, core m x y →
  (core m (x+1) y → h (x+1) y-h x y=1 ∨ h (x+1) y-h x y= -1) ∧
  (core m x (y+1) → h x (y+1)-h x y=1 ∨ h x (y+1)-h x y= -1)
theorem horizCore {m x y} (a : live m x y) (b : live m (x+1) y) : core m x y ∧ core m (x+1) y := by
  have eliminate (e : E m) (he : ok e) (yy : y=cy e) (xx : x=cx e ∨ x+1=cx e) :
      False := by
    have bound := xlow e
    rcases xx with xx|xx
    · rcases b with hc|⟨d,hd,hx,hy⟩
      · exact hc e he ⟨by omega,by omega,yy⟩
      · have := wallSep e d (hy.symm.trans yy)
        omega
    · rcases a with hc|⟨d,hd,hx,hy⟩
      · exact hc e he ⟨by omega,by omega,yy⟩
      · have := wallSep e d (hy.symm.trans yy)
        omega
  constructor
  · rcases a with a|⟨e,he,x',y'⟩
    · exact a
    · exact (eliminate e he y' (Or.inl x')).elim
  · rcases b with b|⟨e,he,x',y'⟩
    · exact b
    · exact (eliminate e he y' (Or.inr x')).elim
theorem nearPin {m} (e : E m) (he : ok e) {y : Nat} (near : y+1=cy e ∨ y=cy e+1) : pin m (cx e) y := by
  obtain ⟨_,lo,_,odd⟩ := wallBounds e he
  obtain ⟨_,_,lb,ut,_⟩ := columnLimits e he
  have ev : y % 2=0 := by omega
  have ex := evenCx e
  exact ⟨by omega,evenCore _ _ _ ev,Or.inr ⟨e,he,columnTrack e (by omega) (by omega)⟩⟩
theorem legalFill {m} {h : Plane} (sl : slope m h)
    (pins : ∀ x y,pin m x y → shade (h x y)=0) : legal m (fill m h) := by
  intro x _ y _ live0
  constructor
  · intro _ live1
    obtain ⟨a,b⟩ := horizCore live0 live1
    rw [fillCore a,fillCore b]
    exact (shadeStep ((sl _ _ a).1 b)).1
  · intro _ live1
    by_cases a : core m x y
    · by_cases b : core m x (y+1)
      · rw [fillCore a,fillCore b]
        exact (shadeStep ((sl _ _ a).2 b)).1
      · obtain ⟨e,he,hx,hy⟩ := live1.resolve_left b
        have p : pin m x y := hx ▸ nearPin e he (Or.inl hy)
        rw [fillCore a,fillGap b,pins _ _ p]
        decide
    · obtain ⟨e,he,hx,hy⟩ := live0.resolve_left a
      have p : pin m x (y+1) := by rw [hx]; exact nearPin e he (Or.inr (by omega))
      rw [fillGap a,fillCore p.2.1,pins _ _ p]
      decide
end PEqualNP.Outside.L_lib_2803.Plane

namespace PEqualNP.Outside.L_lib_2803.Plane
theorem fillRow {m} {h : Plane} (sl : slope m h) {a b y : Nat} (ab : a ≤ b) (ev : y % 2=0) :
    (∑ j∈Finset.range (b-a), east (fill m h) (a+j) y)=h b y-h a y := by
  have edge (i : Nat) : east (fill m h) i y=h (i+1) y-h i y := by
    have u := evenCore m i y ev
    have v := evenCore m (i+1) y ev
    unfold east
    rw [fillCore u,fillCore v]
    exact (shadeStep ((sl _ _ u).1 v)).2
  simp_rw [edge]
  rw [telescope (fun k => h k y),show a+(b-a)=b by omega]
theorem fillSide {m} {h : Plane} (sl : slope m h) {x y : Nat} (ev : y % 2=0) (safe : core m x (y+1)) :
    (∑ j∈Finset.range 2,north (fill m h) x (y+j))=h x (y+2)-h x y := by
  have u := evenCore m x y ev
  have v := evenCore m x (y+2) (by omega)
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,Nat.add_zero,zero_add,north]
  rw [fillCore u,fillCore safe,fillCore v,(shadeStep ((sl _ _ u).2 safe)).2,(shadeStep ((sl _ _ safe).2 v)).2]
  ring
theorem gapMid {m} (e : E m) (he : ok e) : ¬core m (cx e) (cy e) := by
  intro hc
  have lo := xlow e
  exact hc e he ⟨by omega,by omega,rfl⟩
theorem recoverRim {m} {h : Plane} (sl : slope m h)
    (pins : ∀ x y,pin m x y → shade (h x y)=0) (e : E m) (he : ok e) :
    rim (fill m h) (cx e-8) (cx e+8) (cy e-1) (cy e+1)=0 ∧
    rim (fill m h) (cx e-8) (cx e) (cy e-1) (cy e+1)=h (cx e) (cy e-1)-h (cx e) (cy e+1) := by
  obtain ⟨wx,lo,wy,odd⟩ := wallBounds e he
  let b := cy e-1
  have hb : b+1=cy e := by dsimp [b]; omega
  have ht : b+2=cy e+1 := by omega
  have ev : b % 2=0 := by omega
  have e2 : (b+2) % 2=0 := by omega
  have l := fillSide sl ev (x:=cx e-8) (by rw [hb]; exact (endsCore e).1)
  have u := fillSide sl ev (x:=cx e+8) (by rw [hb]; exact (endsCore e).2)
  have pn := nearPin e he (Or.inl hb)
  have pt := nearPin e he (Or.inr ht)
  have center : (∑ j∈Finset.range 2,north (fill m h) (cx e) (b+j))=0 := by
    simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,Nat.add_zero,zero_add,north]
    rw [fillCore pn.2.1,fillCore pt.2.1,show fill m h (cx e) (b+1)=1 by rw [hb]; exact fillGap (gapMid e he),pins _ _ pn,pins _ _ pt]
    decide
  change rim _ _ _ b (cy e+1)=0 ∧ rim _ _ _ b (cy e+1)=h _ b-h _ (cy e+1)
  rw [←ht]
  unfold rim
  simp only [show b+2-b=2 by omega]
  rw [fillRow sl (by omega) ev,fillRow sl (by omega) e2,fillRow sl (by omega) ev,fillRow sl (by omega) e2,l,u,center]
  constructor <;> ring
end PEqualNP.Outside.L_lib_2803.Plane

namespace PEqualNP.Outside.L_lib_2803.Plane
abbrev Pt := Nat × Nat
def par (p : Pt) : Int := ((p.1+p.2) % 2 : Nat)
def unitStep (p q : Pt) := (p.1=q.1 ∧ (p.2+1=q.2 ∨ q.2+1=p.2)) ∨
  (p.2=q.2 ∧ (p.1+1=q.1 ∨ q.1+1=p.1))
def near (m : Nat) (p q : Pt) := core m p.1 p.2 ∧ core m q.1 q.2 ∧ unitStep p q
def trip (m n : Nat) (a b : Pt) := ∃ P : Nat → Pt,P 0=a ∧ P n=b ∧ ∀ i < n,near m (P i) (P (i+1))
theorem nearSymm {m a b} (e : near m a b) : near m b a := by
  obtain ⟨ac,bc,step'⟩ := e
  exact ⟨bc,ac,by unfold unitStep at *; tauto⟩
theorem nearPar {m a b} (e : near m a b) : (par b-par a) % 2=1 ∧ par b ≤ par a+1 := by
  have d := e.2.2
  unfold unitStep at d
  unfold par
  omega
theorem tripZero (m) (p : Pt) : trip m 0 p p := ⟨fun _ => p,rfl,rfl,by omega⟩
theorem tripNext {m n a b c} (t : trip m n a b) (e : near m b c) : trip m (n+1) a c := by
  obtain ⟨P,ha,hb,edges⟩ := t
  refine ⟨fun i => if i ≤ n then P i else c,by simp [ha],by simp,?_⟩
  intro i hi
  by_cases ei : i=n
  · subst i; simpa [hb] using e
  · simpa [show i ≤ n by omega,show i+1 ≤ n by omega] using edges i (by omega)
theorem tripParity {m n a b} (t : trip m n a b) : ((n:Int)-(par b-par a)) % 2=0 := by
  obtain ⟨P,ha,hb,edges⟩ := t
  have all (i) (hi : i ≤ n) : ((i:Int)-(par (P i)-par (P 0))) % 2=0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have u := ih (by omega)
      have v := (nearPar (edges i (by omega))).1
      push_cast
      omega
  simpa [ha,hb] using all n le_rfl
theorem extendPins {m} (tag : V m → Pt → Prop) (k : V m → Int)
    (even : ∀ p a,tag p a → par a=0)
    (compatible : ∀ p q a b n, tag p a → tag q b → trip m n a b → 6*k q-6*k p ≤ n) :
    ∃ h : Plane,slope m h ∧ ∀ p a,tag p a → h a.1 a.2=6*k p := by
  classical
  let vals := Finset.univ.image (fun p => 6*k p)
  have nonemp : vals.Nonempty := Finset.univ_nonempty.image _
  let low := vals.min' nonemp
  let up := 2*(vals.max' nonemp)
  let cap := 2*|vals.max' nonemp|
  have lower (p) : low ≤ 6*k p := Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ p))
  have upper (p) : 6*k p ≤ cap := by
    have v := Finset.le_max' vals (6*k p) (Finset.mem_image_of_mem _ (Finset.mem_univ p))
    have w := le_abs_self (vals.max' nonemp)
    have w' := abs_nonneg (vals.max' nonemp)
    dsimp [cap]; omega
  let S (b : Pt) : Set Int := {t | t=cap+par b ∨ ∃ p a n,tag p a ∧ trip m n a b ∧ t=6*k p+n}
  let H (b : Pt) := sInf (S b)
  have inhabited (b) : (S b).Nonempty := ⟨_,Or.inl rfl⟩
  have bounded (b) : BddBelow (S b) := by
    refine ⟨min cap low,?_⟩
    intro z hz
    rcases hz with eq|⟨p,a,n,_,_,eq⟩
    · have pp : 0 ≤ par b := by unfold par; omega
      omega
    · have := lower p
      omega
  have attained (b) : H b ∈ S b := Int.csInf_mem (inhabited b) (bounded b)
  have minimize (b) (z) (hz : z ∈ S b) : H b ≤ z := csInf_le (bounded b) hz
  have adjUp (a b) (e : near m a b) : H b ≤ H a+1 := by
    rcases attained a with eq|⟨p,s,n,tagged,t,eq⟩
    · have h := minimize b _ (Or.inl rfl)
      have v := (nearPar e).2
      omega
    · have h := minimize b _ (Or.inr ⟨p,s,n+1,tagged,tripNext t e,rfl⟩)
      push_cast at h
      omega
  have hp (b) : (H b-par b) % 2=0 := by
    rcases attained b with eq|⟨p,a,n,tagged,t,eq⟩
    · rw [eq]; dsimp [cap]; omega
    · have wt := tripParity t
      have ev := even p a tagged
      omega
  have edge (a b) (e : near m a b) : H b-H a=1 ∨ H b-H a= -1 := by
    have L := adjUp b a (nearSymm e)
    have U := adjUp a b e
    have ei := (nearPar e).1
    have p := hp a
    have q := hp b
    omega
  refine ⟨fun x y => H (x,y),?_,?_⟩
  · intro x y ac
    exact ⟨fun bc => edge (x,y) (x+1,y) ⟨ac,bc,Or.inr ⟨rfl,Or.inl rfl⟩⟩,
      fun bc => edge (x,y) (x,y+1) ⟨ac,bc,Or.inl ⟨rfl,Or.inl rfl⟩⟩⟩
  · intro p b tagB
    change H b=6*k p
    have top := minimize b _ (Or.inr ⟨p,b,0,tagB,tripZero m b,rfl⟩)
    rcases attained b with eq|⟨q,a,n,tagA,t,eq⟩
    · have h := upper p
      have e := even p b tagB
      omega
    · have h := compatible q p a b n tagA tagB t
      omega
end PEqualNP.Outside.L_lib_2803.Plane

namespace PEqualNP.Outside.L_lib_2803.Plane
def shape {m} (p : V m) (x y : Nat) : Prop :=
  (x=X p ∧ y+58 ≥ Y p ∧ y ≤ Y p+60) ∨
  (y=Y p ∧ x ≤ X p+60 ∧ X p ≤ x+60) ∨
  ((x=X p+60 ∨ x+60=X p) ∧
    (if p.2.val % 2=0 then Y p ≤ y ∧ y ≤ Y p+30 else y ≤ Y p ∧ Y p ≤ y+28))
def cluster {m} (p : V m) (a : Pt) := a.1 % 2=0 ∧ a.2 % 2=0 ∧ shape p a.1 a.2
def successor {m} (e : E m) (he : ok e) : V m :=
  match e with
  | ((r,c),true) => (r,⟨c.val+1,by simp [ok] at he; omega⟩)
  | ((r,c),false) => (⟨r.val+1,by simp [ok] at he; omega⟩,c)
theorem successorNext {m} (e : E m) (he : ok e) : next e (successor e he) := by
  rcases e with ⟨p,b⟩
  cases b <;> simp [next,successor]
set_option maxHeartbeats 1200000 in
theorem trackShapes {m} (e : E m) (p : V m) (hn : next e p) {x y}
    (tr : track e x y) (safe : core m x y) (he : ok e) (ev : (x+y) % 2=0) :
    cluster e.1 (x,y) ∨ cluster p (x,y) := by
  have cut := safe e he
  rcases e with ⟨⟨r,c⟩,b⟩
  rcases p with ⟨s,t⟩
  cases b <;> simp [next] at hn <;> obtain ⟨eq,h⟩ := hn <;> cases eq <;>
    by_cases hc : c.val % 2=0
  all_goals first | have hn' : (c.val+1) % 2=1 := by omega | have hn' : (c.val+1) % 2=0 := by omega
  all_goals simp [cluster,shape,track,cx,cy,other,Y,X,h,hc,hn'] at * <;> omega
theorem pinCovered {m x y} (pinned : pin m x y) : ∃ p : V m, cluster p (x,y) := by
  obtain ⟨ev,safe,⟨p,hx,hy⟩|⟨e,he,tr⟩⟩ := pinned
  · subst x; subst y
    exact ⟨p,evenX p,evenY p,Or.inl ⟨rfl,by omega,by omega⟩⟩
  · obtain a|a := trackShapes e _ (successorNext e he) tr safe he ev
    · exact ⟨_,a⟩
    · exact ⟨_,a⟩
theorem tipOwners {m} (e : E m) (p : V m) (hn : next e p) :
    if e.2=false ∨ e.1.2.val % 2=0 then
      cluster e.1 (cx e,cy e-1) ∧ cluster p (cx e,cy e+1)
    else cluster p (cx e,cy e-1) ∧ cluster e.1 (cx e,cy e+1) := by
  rcases e with ⟨⟨r,c⟩,b⟩
  rcases p with ⟨s,t⟩
  cases b <;> simp [next] at hn <;> obtain ⟨eq,h⟩ := hn <;> cases eq <;>
    simp [cluster,shape,cx,cy,Y,X,h] <;> (repeat' split) <;> omega
end PEqualNP.Outside.L_lib_2803.Plane

namespace PEqualNP.Outside.L_lib_2803.Plane
def delta (a b : Nat) : Int := |(a:Int)-b|
def man (p q : Pt) := delta p.1 q.1+delta p.2 q.2
def coarse {m} (p q : V m) := delta p.1.val q.1.val+delta p.2.val q.2.val
theorem tripBound {m n a b} (t : trip m n a b) : man a b ≤ n := by
  obtain ⟨P,ha,hb,edges⟩ := t
  have all (i) (hi : i ≤ n) : man (P 0) (P i) ≤ i := by
    induction i with
    | zero => simp [man,delta]
    | succ i ih =>
      have prev := ih (by omega)
      have edge := (edges i (by omega)).2.2
      unfold unitStep at edge
      unfold man delta at *
      rcases edge with ⟨eq,h|h⟩|⟨eq,h|h⟩ <;> rw [←eq] <;> push_cast <;> simp only [abs_eq_max_neg] at * <;> omega
  simpa [ha,hb] using all n le_rfl
theorem alongFin {m} (f : Fin (m+1) → Int)
    (edge : ∀ a b : Fin (m+1), b.val=a.val+1 → |f b-f a| ≤ 1) (a b : Fin (m+1)) :
    |f b-f a| ≤ delta a.val b.val := by
  have walk (n : Nat) (i j : Fin (m+1)) (eq : j.val=i.val+n) : |f j-f i| ≤ n := by
    induction n generalizing j with
    | zero =>
      have : j=i := Fin.ext (by omega)
      simp [this]
    | succ n ih =>
      let p : Fin (m+1) := ⟨i.val+n,by have := j.isLt; omega⟩
      have prev := ih p rfl
      have last := edge p j (by dsimp [p]; omega)
      push_cast
      simp only [abs_le] at *
      omega
  rcases le_total a.val b.val with ab|ba
  · have d := walk (b.val-a.val) a b (by omega)
    unfold delta; simp only [abs_le,abs_eq_max_neg] at *; omega
  · have d := walk (a.val-b.val) b a (by omega)
    unfold delta; simp only [abs_le,abs_eq_max_neg] at *; omega
theorem coarseBound {m} {k : V m → Int} {z : E m → Int}
    (hz : ∀ e,ok e → |z e| ≤ 1)
    (ke : ∀ e,ok e → ∀ p,next e p → z e=if e.2=false ∨ e.1.2.val % 2=0 then k e.1-k p else k p-k e.1)
    (p q : V m) : k q-k p ≤ coarse p q := by
  have unit (e : E m) (he : ok e) (w : V m) (hn : next e w) : |k w-k e.1| ≤ 1 := by
    have eq := ke e he w hn
    have bound := hz e he
    split at eq <;> simp only [abs_le] at * <;> omega
  have aa := alongFin (fun i => k (i,p.2)) (fun a b h => unit ((a,p.2),false)
    (by have := b.isLt; simp [ok]; omega) (b,p.2) (by simp [next,h])) p.1 q.1
  have bb := alongFin (fun i => k (q.1,i)) (fun a b h => unit ((q.1,a),true)
    (by have := b.isLt; simp [ok]; omega) (q.1,b) (by simp [next,h])) p.2 q.2
  simp only [abs_le,Prod.mk.eta] at aa bb
  unfold coarse
  omega
end PEqualNP.Outside.L_lib_2803.Plane

namespace PEqualNP.Outside.L_lib_2803.Plane
theorem boxShape {m} {p : V m} {a : Pt} (s : cluster p a) :
    a.1 ≤ X p+60 ∧ X p ≤ a.1+60 ∧ a.2 ≤ Y p+60 ∧ Y p ≤ a.2+60 := by
  have sh := s.2.2
  unfold shape at sh
  split at sh <;> omega
theorem farShape {m} {p q : V m} {a b : Pt} (s : cluster p a) (t : cluster q b)
    (far : 3 ≤ coarse p q) : 6*coarse p q ≤ man a b := by
  have A := boxShape s
  have B := boxShape t
  simp only [coarse,man,delta,abs_eq_max_neg,X,Y] at *
  omega
theorem nearBox {m} {p : V m} {a : Pt} (s : cluster p a) (off : a.1≠X p) :
    (if p.2.val % 2=0 then Y p ≤ a.2 ∧ a.2 ≤ Y p+30 else a.2 ≤ Y p ∧ Y p ≤ a.2+28) := by
  have sh := s.2.2
  unfold shape at sh
  split <;> split at sh <;> omega
theorem twoShape {m} {p q : V m} {a b : Pt} (s : cluster p a) (t : cluster q b)
    (two : coarse p q=2) : 12 ≤ man a b := by
  by_contra! close
  have A := boxShape s
  have B := boxShape t
  have off : a.1≠X p ∧ b.1≠X q := by
    simp only [coarse,man,delta,abs_eq_max_neg,X,Y] at *
    omega
  have u := nearBox s off.1
  have v := nearBox t off.2
  simp only [coarse,man,delta,abs_eq_max_neg,X,Y] at *
  split at u <;> split at v <;> omega
set_option maxHeartbeats 1200000 in
theorem closeEdge {m} (e : E m) (p : V m) (hn : next e p) {a b : Pt}
    (s : cluster e.1 a) (t : cluster p b) (nearby : man a b < 6) :
    a.1=cx e ∧ b.1=cx e ∧ ((a.2 < cy e ∧ cy e < b.2) ∨ (b.2 < cy e ∧ cy e < a.2)) := by
  have A := s.2.2
  have B := t.2.2
  rcases e with ⟨⟨r,c⟩,dir⟩
  rcases p with ⟨u,v⟩
  cases dir <;> simp [next] at hn <;> obtain ⟨eq,h⟩ := hn <;> cases eq <;>
    by_cases hc : c.val % 2=0
  all_goals first | have hn' : (c.val+1) % 2=1 := by omega | have hn' : (c.val+1) % 2=0 := by omega
  all_goals simp only [man,delta,abs_eq_max_neg] at nearby
  all_goals simp [shape,X,Y,cx,cy,h,hc,hn'] at A B ⊢ <;> omega
end PEqualNP.Outside.L_lib_2803.Plane

namespace PEqualNP.Outside.L_lib_2803.Plane
theorem wallBlock {m n} (e : E m) (he : ok e) {a b : Pt} (t : trip m n a b)
    (small : n < 6) (xa : a.1=cx e)
    (sides : (a.2 < cy e ∧ cy e < b.2) ∨ (b.2 < cy e ∧ cy e < a.2)) : False := by
  obtain ⟨P,ha,hb,edges⟩ := t
  have positive : 0 < n := by
    by_contra! h
    have eq : n=0 := by omega
    rw [eq,ha] at hb
    subst b
    omega
  have miss (i) (hi : i ≤ n) : (P i).2 ≠ cy e := by
    have coreAt : core m (P i).1 (P i).2 := by
      by_cases less : i<n
      · exact (edges i less).1
      · have eq : i-1+1=i := by omega
        exact eq ▸ (edges (i-1) (by omega)).2.1
    intro hit
    have pref : trip m i a (P i) := ⟨P,ha,rfl,fun j hj => edges j (by omega)⟩
    have bound := tripBound pref
    have stop := coreAt e he
    have low := xlow e
    simp only [man,delta,abs_eq_max_neg] at bound
    exact stop ⟨by omega,by omega,hit⟩
  have same (i) (hi : i ≤ n) : ((P i).2 < cy e ↔ a.2 < cy e) := by
    induction i with
    | zero => rw [ha]
    | succ i ih =>
      have prev := ih (by omega)
      have dn := (edges i (by omega)).2.2
      have ma := miss i (by omega)
      have mb := miss (i+1) hi
      unfold unitStep at dn
      omega
  have last := same n le_rfl
  rw [hb] at last
  omega
theorem oneEdge {m} (p q : V m) (one : coarse p q=1) :
    (∃ dir,ok (p,dir) ∧ next (p,dir) q) ∨ (∃ dir,ok (q,dir) ∧ next (q,dir) p) := by
  obtain ⟨r,c⟩ := p
  obtain ⟨s,t⟩ := q
  have r' := r.isLt
  have c' := c.isLt
  have s' := s.isLt
  have t' := t.isLt
  simp [coarse,delta,abs_eq_max_neg] at one
  by_cases rs : r=s
  · subst s
    by_cases ct : c.val+1=t.val
    · exact Or.inl ⟨true,by simp [ok]; omega,by simp [next]; omega⟩
    · exact Or.inr ⟨true,by simp [ok]; omega,by simp [next]; omega⟩
  · have rr : r.val≠s.val := fun h => rs (Fin.ext h)
    have ct : c=t := Fin.ext (by omega)
    subst t
    by_cases up : r.val+1=s.val
    · exact Or.inl ⟨false,by simp [ok]; omega,by simp [next]; omega⟩
    · exact Or.inr ⟨false,by simp [ok]; omega,by simp [next]; omega⟩
theorem separation {m n} {p q : V m} {a b : Pt} (s : cluster p a) (u : cluster q b)
    (t : trip m n a b) : 6*coarse p q ≤ n := by
  have M := tripBound t
  by_contra! short
  by_cases far : 3 ≤ coarse p q
  · have F := farShape s u far
    omega
  by_cases two : coarse p q=2
  · have T := twoShape s u two
    omega
  have one : coarse p q=1 := by omega
  have small : n<6 := by omega
  rcases oneEdge p q one with ⟨d,he,hn⟩|⟨d,he,hn⟩
  · have L := closeEdge (p,d) q hn s u (by omega)
    exact wallBlock (p,d) he t small L.1 L.2.2
  · have sym : man b a=man a b := by simp only [man,delta,abs_sub_comm]
    have L := closeEdge (q,d) p hn u s (by omega)
    exact wallBlock (q,d) he t small L.2.1 L.2.2.symm
end PEqualNP.Outside.L_lib_2803.Plane

namespace PEqualNP.Outside.L_lib_2803.Plane
theorem sufficient {m} {z : E m → Int} (hz : ∀ e,ok e → |z e| ≤ 1) (l : labels z) : walls z := by
  obtain ⟨k,ke⟩ := l
  have parity (p : V m) (a : Pt) (s : cluster p a) : par a=0 := by
    obtain ⟨ex,ey,_⟩ := s
    unfold par
    omega
  have compat (p q : V m) (a b : Pt) (n : Nat) (s : cluster p a) (u : cluster q b)
      (t : trip m n a b) : 6*k q-6*k p ≤ n := by
    have c := coarseBound hz ke p q
    have d := separation s u t
    omega
  obtain ⟨h,sl,tagged⟩ := extendPins cluster k parity compat
  have pins (x y : Nat) (pi : pin m x y) : shade (h x y)=0 := by
    obtain ⟨p,s⟩ := pinCovered pi
    have exactH := tagged p (x,y) s
    change h x y=6*k p at exactH
    apply Fin.ext
    simp [shade,exactH,Int.mul_emod]
  refine ⟨fill m h,legalFill sl pins,?_,?_⟩
  · intro x _ y _ pi
    rw [fillCore pi.2.1,pins _ _ pi]
  · intro e he
    obtain ⟨full,half⟩ := recoverRim sl pins e he
    refine ⟨full,?_⟩
    let p := successor e he
    have hn : next e p := successorNext e he
    have owners := tipOwners e p hn
    have diff := ke e he p hn
    rw [half]
    split at diff <;> rename_i cond <;> simp [cond] at owners <;>
      have bot := tagged _ _ owners.1 <;> have top := tagged _ _ owners.2 <;>
      dsimp only at bot top <;> omega
end PEqualNP.Outside.L_lib_2803.Plane



namespace PEqualNP.Outside.L_lib_2803
abbrev Side (n k : Nat) := 8*n*k
abbrev Site (n k : Nat) := Fin (Side n k+1) × Fin (Side n k+1)
abbrev Wall (n k : Nat) := Site n k × Bool
abbrev Signs (k n : Nat) := Fin k → Bool → Fin n → Bool → Bool
def validW {n k : Nat} (e : Wall n k) := if e.2 then e.1.2.val < Side n k else e.1.1.val < Side n k
def nextW {n k : Nat} (e : Wall n k) (p : Site n k) := if e.2 then
  e.1.1 = p.1 ∧ p.2.val = e.1.2.val+1 else e.1.2 = p.2 ∧ p.1.val = e.1.1.val+1
def district (k n c : Nat) := min (c / (8*n)) (k-1)
def groupW (n k : Nat) (v : Site n k) :=
  if 3 ≤ v.1.val ∨ (1 ≤ v.1.val ∧ v.2.val % 4 = 2) then district k n v.2.val + 1 else 0
def signedAt {k n : Nat} (x : Signs k n) (c : Nat) (right : Bool) (d : Int) :=
  ∃ (a : Fin k) (b : Bool) (i : Fin n),
    c = 4*(2*n*a.val + (if b then n else 0) + i.val) + (if right then 3 else 1) ∧
    d = (if right then -1 else 1) * (if x a b i right then 1 else -1)
def menuW {k n : Nat} (x : Signs k n) (e : Wall n k) (d : Int) :=
  let y := e.1.1.val
  let c := e.1.2.val
  let s := c % 4
  d.natAbs ≤ 1 ∧
  (if e.2 then
    if y=0 then d=0 else if y=1 then True else if y=2 then
      (if s=1 ∨ s=2 then True else d=0)
    else if district k n c = district k n (c+1) then d=0 else True
  else if y=0 then
    if s=0 then d=0 else if s=1 then signedAt x c false d else
      if s=2 then True else d.natAbs=1
  else if y=1 then
    if s=0 then d=0 else if s=1 then d.natAbs=1 else
      if s=3 then signedAt x c true d else
      if (c/4) % (2*n) < n then d.natAbs=1 else d=0
  else if y=2 then (if s=2 then d.natAbs=1 else True)
  else d=0)
def linkW {k n : Nat} (x : Signs k n) (a b : Site n k) := ∃ e : Wall n k, validW e ∧
  ((e.1 = a ∧ nextW e b) ∨ (e.1 = b ∧ nextW e a)) ∧
  ∀ d d', menuW x e d → menuW x e d' → d % 2 = d' % 2
end PEqualNP.Outside.L_lib_2803


namespace PEqualNP.Outside.L_lib_2803.Column

def base {k n : Nat} (a : Fin k) (b : Bool) (i : Fin n) : Nat :=
  4*(2*n*a.val + (if b then n else 0) + i.val)

theorem read_column {k n : Nat} (a : Fin k) (b : Bool) (i : Fin n) (s : Fin 4) :
    let c := base a b i + s.val
    c < 8*n*k ∧ c/(8*n) = a.val ∧ c % 4 = s.val ∧
      (c/4) % (2*n) = (if b then n else 0) + i.val := by
  let r := (if b then n else 0) + i.val
  have hi := i.isLt
  have hr : r < 2*n := by cases b <;> dsimp [r] <;> omega
  have hs := s.isLt
  have remainder : 4*r+s.val < 8*n := by omega
  have normalize : base a b i+s.val = 8*n*a.val + (4*r+s.val) := by
    unfold base r
    ring
  have pos : 0 < 8*n := by omega
  have div4 : (base a b i+s.val)/4 = 2*n*a.val+r := by
    unfold base r
    rw [Nat.mul_add_div (by decide : 0<4), Nat.div_eq_of_lt hs]
    omega
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · rw [normalize]
    have h := Nat.mul_le_mul_left (8*n) a.isLt
    rw [Nat.mul_succ] at h
    omega
  · rw [normalize,Nat.mul_add_div pos,Nat.div_eq_of_lt remainder,Nat.add_zero]
  · unfold base
    rw [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hs]
  · rw [div4,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hr]

theorem cover {k n : Nat} (hn : 0 < n) {c : Nat} (hc : c < 8*n*k) :
    ∃ (a : Fin k) (b : Bool) (i : Fin n) (s : Fin 4), c = base a b i+s.val := by
  let q := c/4
  let r := q % (2*n)
  let a := q/(2*n)
  have hr : r < 2*n := Nat.mod_lt _ (by omega)
  have ha : a < k := by
    unfold a q
    rw [Nat.div_div_eq_div_mul]
    apply Nat.div_lt_of_lt_mul
    convert hc using 1 <;> ring
  have hq := Nat.mod_add_div q (2*n)
  change r+2*n*a=q at hq
  have hh := Nat.mod_add_div c 4
  change c % 4+4*q=c at hh
  let s : Fin 4 := ⟨c % 4,Nat.mod_lt _ (by decide)⟩
  by_cases h : r<n
  · refine ⟨⟨a,ha⟩,false,⟨r,h⟩,s,?_⟩
    change c=4*(2*n*a+0+r)+c % 4
    omega
  · refine ⟨⟨a,ha⟩,true,⟨r-n,by omega⟩,s,?_⟩
    change c=4*(2*n*a+n+(r-n))+c % 4
    omega

end PEqualNP.Outside.L_lib_2803.Column


namespace PEqualNP.Outside.L_lib_2803.Path
open Relation

theorem segment {V : Type*} {r : V → V → Prop} (f : Nat → V) {a b : Nat} (le : a ≤ b)
    (step : ∀ i, a ≤ i → i < b → r (f i) (f (i+1))) :
    ReflTransGen r (f a) (f b) := by
  induction b, le using Nat.le_induction with
  | base => exact .refl
  | succ b h ih =>
    exact (ih (fun i lo hi => step i lo (by omega))).tail (step b h (by omega))

theorem backward {V : Type*} {r : V → V → Prop} (sym : ∀ {u v}, r u v → r v u)
    {u v : V} (p : ReflTransGen r u v) : ReflTransGen r v u := by
  induction p with
  | refl => exact .refl
  | tail _ e ih => exact (ReflTransGen.single (sym e)).trans ih

theorem connect {V : Type*} {r : V → V → Prop} (sym : ∀ {u v}, r u v → r v u)
    (v : Nat → Nat → V) (upper : Nat) (h : 3 ≤ upper)
    (d : Nat → Nat) (mono : ∀ {a b}, a ≤ b → d a ≤ d b)
    (vert : ∀ y c, y < upper → c ≤ upper →
      (if y=0 then c % 4 ≠ 2 else if y=2 then c % 4=2 else True) → r (v y c) (v (y+1) c))
    (top : ∀ c, c < upper → r (v 0 c) (v 0 (c+1)))
    (rail : ∀ c, c < upper → d c=d (c+1) → r (v 3 c) (v 3 (c+1))) :
    let g := fun y c : Nat => if 3 ≤ y ∨ (1 ≤ y ∧ c % 4=2) then d c+1 else 0
    ∀ y c z e, y ≤ upper → c ≤ upper → z ≤ upper → e ≤ upper → g y c=g z e →
      ReflTransGen r (v y c) (v z e) := by
  classical
  let high := fun y c : Nat => 3 ≤ y ∨ (1 ≤ y ∧ c % 4=2)
  have lowPath y c (hy : y≤upper) (hc : c≤upper) (hl : ¬ high y c) :
      ReflTransGen r (v 0 c) (v y c) := by
    apply segment (fun i => v i c) (Nat.zero_le _)
    intro i _ hi
    apply vert i c (by omega) hc
    dsimp [high] at hl
    split <;> rename_i he
    · omega
    · split <;> simp_all <;> omega
  have highPath y c (hy : y≤upper) (hc : c≤upper) (hh : high y c) :
      ReflTransGen r (v 3 c) (v y c) := by
    dsimp [high] at hh
    by_cases he : 3≤y
    · apply segment (fun i => v i c) he
      intro i lo hi
      apply vert i c (by omega) hc
      simp [show i ≠ 0 by omega, show i ≠ 2 by omega]
    · apply backward sym
      apply segment (fun i => v i c) (by omega)
      intro i lo hi
      apply vert i c (by omega) hc
      split <;> first | exact True.intro | omega | (split <;> first | exact True.intro | omega)
  have railPath c e (hc : c≤upper) (he : e≤upper) (same : d c=d e) :
      ReflTransGen r (v 3 c) (v 3 e) := by
    have go (a b : Nat) (le : a≤b) (hb : b≤upper) (eq : d a=d b) :
        ReflTransGen r (v 3 a) (v 3 b) := by
      apply segment (v 3) le
      intro i lo hi
      apply rail i (by omega)
      have h1 := mono lo
      have h2 := mono (show i+1≤b by omega)
      have h3 := mono (show i≤i+1 by omega)
      omega
    rcases Nat.le_total c e with h | h
    · exact go c e h he same
    · exact backward sym (go e c h hc same.symm)
  dsimp only
  intro y c z e hy hc hz he eq
  change (if high y c then d c+1 else 0)=(if high z e then d e+1 else 0) at eq
  split at eq <;> split at eq <;> try omega
  · rename_i hh hh'
    exact ((backward sym (highPath y c hy hc hh)).trans (railPath c e hc he (by omega))).trans
      (highPath z e hz he hh')
  · rename_i hl hl'
    have root c (hc : c≤upper) := segment (v 0) (Nat.zero_le c) (fun i _ hi => top i (by omega))
    exact ((backward sym ((root c hc).trans (lowPath y c hy hc hl))).trans
      ((root e he).trans (lowPath z e hz he hl')))

end PEqualNP.Outside.L_lib_2803.Path




namespace PEqualNP.Outside.L_lib_2803

private theorem signedOdd {k n c d} {x : Signs k n} {b : Bool} (h : signedAt x c b d) :
    d % 2=1 := by
  obtain ⟨a,b',i,_,rfl⟩ := h
  cases b <;> cases x a b' i _ <;> decide

private def rigid {n k : Nat} (e : Wall n k) : Prop :=
  let y := e.1.1.val
  let c := e.1.2.val
  if e.2 then
    if y=0 then True else if y=1 then False else if y=2 then ¬(c % 4=1 ∨ c % 4=2)
    else district k n c = district k n (c+1)
  else if y=0 then c % 4 ≠ 2 else if y=2 then c % 4=2 else True

private theorem rigid_iff {n k} (x : Signs k n) (e : Wall n k) :
    (∀ d d', menuW x e d → menuW x e d' → d % 2=d' % 2) ↔ rigid e := by
  rcases e with ⟨⟨y,c⟩,b⟩
  have odd (d : Int) (hd : d.natAbs=1) : d % 2=1 := by omega
  constructor
  · intro h
    have h0 := h 0 1
    unfold menuW at h0
    unfold rigid
    cases b <;> dsimp only at * <;>
      split_ifs at * <;> simp_all <;> omega
  · intro hr d d' hd hd'
    unfold menuW at hd hd'
    unfold rigid at hr
    rcases hd with ⟨_,hd⟩
    rcases hd' with ⟨_,hd'⟩
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hd hd' hr <;>
      split_ifs at hd hd' hr <;>
      first | omega | exact (signedOdd hd).trans (signedOdd hd').symm |
        exact (odd d hd).trans (odd d' hd').symm

end PEqualNP.Outside.L_lib_2803



namespace PEqualNP.Outside.L_lib_2803

private theorem sameGroup {n k} {x : Signs k n} {u v : Site n k} (h : linkW x u v) :
    groupW n k u = groupW n k v := by
  obtain ⟨e,_,or,par⟩ := h
  have hr := (rigid_iff x e).1 par
  have edge (p : Site n k) (hn : nextW e p) : groupW n k e.1 = groupW n k p := by
    obtain ⟨⟨y,c⟩,b⟩ := e
    obtain ⟨z,d⟩ := p
    unfold nextW at hn
    unfold rigid at hr
    unfold groupW
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at *
    · obtain ⟨rfl,hz⟩ := hn
      split <;> split <;> first | rfl | (split_ifs at hr <;> omega)
    · obtain ⟨rfl,hd⟩ := hn
      rw [hd]
      split <;> split <;> first | rfl | (split_ifs at hr <;> omega)
  rcases or with ⟨rfl,q⟩ | ⟨rfl,q⟩
  · exact edge _ q
  · exact (edge _ q).symm

end PEqualNP.Outside.L_lib_2803




namespace PEqualNP.Outside.L_lib_2803

private def node (n k y c : Nat) : Site n k :=
  (⟨min y (Side n k), Nat.lt_succ_of_le (Nat.min_le_right ..)⟩,
   ⟨min c (Side n k), Nat.lt_succ_of_le (Nat.min_le_right ..)⟩)

theorem components {k n : Nat} (hk : 1≤k) (hn : 1≤n) (x : Signs k n) :
    (∀ a b, Relation.ReflTransGen (linkW x) a b ↔ groupW n k a = groupW n k b) ∧
    (∀ j : Fin (k+1), ∃ v, groupW n k v = j.val) := by
  have size : 3 ≤ Side n k := by
    have t := Nat.mul_le_mul_left (8*n) hk
    dsimp [Side]
    omega
  let v := node n k
  have row y c (hy : y ≤ Side n k) : (v y c).1.val=y := Nat.min_eq_left hy
  have col y c (hc : c ≤ Side n k) : (v y c).2.val=c := Nat.min_eq_left hc
  have sym {u v} (h : linkW x u v) : linkW x v u := by
    obtain ⟨e,he,p,q⟩ := h
    exact ⟨e,he,p.symm,q⟩
  have vert y c (hy : y < Side n k) (hc : c ≤ Side n k)
      (hr : if y=0 then c % 4 ≠ 2 else if y=2 then c % 4=2 else True) :
      linkW x (v y c) (v (y+1) c) := by
    refine ⟨(v y c,false),?_,Or.inl ⟨rfl,?_⟩,(rigid_iff x _).2 ?_⟩
    · simpa [validW,row y c (Nat.le_of_lt hy)] using hy
    · exact ⟨rfl,by simp [row (y+1) c hy, row y c (Nat.le_of_lt hy)]⟩
    · simpa [rigid,row y c (Nat.le_of_lt hy),col y c hc] using hr
  have horiz (y c : Nat) (hy : y ≤ Side n k) (hc : c < Side n k)
      (hr : rigid (n:=n) (k:=k) (v y c,true)) : linkW x (v y c) (v y (c+1)) := by
    refine ⟨(v y c,true),?_,Or.inl ⟨rfl,?_⟩,(rigid_iff x _).2 hr⟩
    · simpa [validW,col y c (Nat.le_of_lt hc)] using hc
    · exact ⟨rfl,by simp [col y (c+1) hc, col y c (Nat.le_of_lt hc)]⟩
  have top c (hc : c < Side n k) := horiz 0 c (by omega) hc
    (by simp [rigid,row 0 c (Nat.zero_le _)])
  have rail c (hc : c < Side n k) (eq : district k n c = district k n (c+1)) :=
    horiz 3 c size hc (by simpa [rigid,row 3 c size,col 3 c (Nat.le_of_lt hc)] using eq)
  have monot {a b : Nat} (le : a ≤ b) : district k n a ≤ district k n b :=
    by have hh : a/(8*n) ≤ b/(8*n) := Nat.div_le_div_right le; unfold district; omega
  have addr (p : Site n k) : v p.1.val p.2.val=p := by
    apply Prod.ext <;> apply Fin.ext
    · exact row _ _ (Nat.le_of_lt_succ p.1.isLt)
    · exact col _ _ (Nat.le_of_lt_succ p.2.isLt)
  constructor
  · intro a b
    constructor
    · intro p
      induction p with
      | refl => rfl
      | tail _ e ih => exact ih.trans (sameGroup e)
    · intro eq
      simpa only [addr] using Path.connect (r:=linkW x) (@sym) v (Side n k) size
        (district k n) (@monot) vert top rail a.1.val a.2.val b.1.val b.2.val
        (Nat.le_of_lt_succ a.1.isLt) (Nat.le_of_lt_succ a.2.isLt)
        (Nat.le_of_lt_succ b.1.isLt) (Nat.le_of_lt_succ b.2.isLt) eq
  · intro j
    by_cases hj : j.val=0
    · exact ⟨v 0 0,by simp [groupW,row 0 0 (Nat.zero_le _),hj]⟩
    · let a := j.val-1
      have ha : a ≤ k-1 := by dsimp [a]; have := j.isLt; omega
      have hb : 8*n*a ≤ Side n k := Nat.mul_le_mul_left _ (by omega)
      have div : 8*n*a / (8*n) = a := by
        have pos : 0 < 8*n := by omega
        simpa using Nat.mul_add_div pos a 0
      exact ⟨v 3 (8*n*a), by
        simp [groupW,row 3 _ size,col 3 _ hb,district,div,Nat.min_eq_left ha,a,hj]
        omega⟩

end PEqualNP.Outside.L_lib_2803



namespace PEqualNP.Outside.L_lib_2803

def tone (b : Bool) : Int := if b then 1 else -1
def rail (sel : Bool) : Int := if sel then 0 else 1
def level (sel bank l r : Bool) (y s : Nat) : Int :=
  if y=0 then 0 else if y=1 then
    if s=0 then 0 else if s=1 then -tone l else if s=2 then
      (if bank=sel then -tone l else 0) else -tone r
  else if y=2 then
    if s=2 then (if sel then (if bank then -tone l else 1) else 0) else 0
  else rail sel

abbrev vertTest (bank l r : Bool) (y s : Nat) (d : Int) :=
  d.natAbs ≤ 1 ∧
  (if y=0 then if s=0 then d=0 else if s=1 then d=tone l else if s=2 then True else d.natAbs=1
   else if y=1 then if s=0 then d=0 else if s=1 then d.natAbs=1 else if s=3 then d= -tone r
     else if bank=false then d.natAbs=1 else d=0
   else if y=2 then (if s=2 then d.natAbs=1 else True) else d=0)

abbrev horizTest (y s : Nat) (same : Prop) [Decidable same] (d : Int) :=
  d.natAbs ≤ 1 ∧
  (if y=0 then d=0 else if y=1 then True else if y=2 then
    (if s=1 ∨ s=2 then True else d=0) else if same then d=0 else True)

private theorem testVfinite : ∀ sel bank l r : Bool, (bank=sel → l=r) →
    ∀ (y s : Fin 4), vertTest bank l r y.val s.val
      (level sel bank l r y.val s.val - level sel bank l r (y.val+1) s.val) := by decide

private theorem testV (sel bank l r : Bool) (h : bank=sel → l=r) (y s : Nat) (hs : s<4) :
    vertTest bank l r y s (level sel bank l r y s-level sel bank l r (y+1) s) := by
  by_cases hy : y<4
  · exact testVfinite sel bank l r h ⟨y,hy⟩ ⟨s,hs⟩
  · simp [vertTest,level,show y≠0 by omega,show y≠1 by omega,show y≠2 by omega,
      show y+1≠2 by omega]

private theorem testHfinite : ∀ sel bank l r : Bool, (bank=sel → l=r) →
    ∀ (y : Fin 4) (s : Fin 3), horizTest y.val s.val True
      (level sel bank l r y.val s.val-level sel bank l r y.val (s.val+1)) := by decide

private theorem testH (sel bank l r : Bool) (h : bank=sel → l=r) (y s : Nat) (hs : s<3) :
    horizTest y s True (level sel bank l r y s-level sel bank l r y (s+1)) := by
  by_cases hy : y<4
  · exact testHfinite sel bank l r h ⟨y,hy⟩ ⟨s,hs⟩
  · simp [horizTest,level,show y≠0 by omega,show y≠1 by omega,show y≠2 by omega]

private theorem testBoundaryFinite : ∀ (sel bank l r sel' bank' l' r' : Bool) (y : Fin 4),
    horizTest y.val 3 (sel=sel') (level sel bank l r y.val 3-level sel' bank' l' r' y.val 0) := by decide

private theorem testBoundary (sel bank l r sel' bank' l' r' : Bool) (y : Nat) :
    horizTest y 3 (sel=sel') (level sel bank l r y 3 - level sel' bank' l' r' y 0) := by
  by_cases hy : y<4
  · exact testBoundaryFinite _ _ _ _ _ _ _ _ ⟨y,hy⟩
  · have h := testBoundaryFinite sel bank l r sel' bank' l' r' 3
    simpa [horizTest,level,show y≠0 by omega,show y≠1 by omega,show y≠2 by omega] using h

def VMenu {k n : Nat} (x : Signs k n) (y c : Nat) (d : Int) :=
  d.natAbs ≤ 1 ∧
  (if y=0 then if c % 4=0 then d=0 else if c % 4=1 then signedAt x c false d
     else if c % 4=2 then True else d.natAbs=1
   else if y=1 then if c % 4=0 then d=0 else if c % 4=1 then d.natAbs=1
     else if c % 4=3 then signedAt x c true d else if (c/4) % (2*n)<n then d.natAbs=1 else d=0
   else if y=2 then (if c % 4=2 then d.natAbs=1 else True) else d=0)
abbrev HMenu (k n y c : Nat) (d : Int) := horizTest y (c % 4) (district k n c=district k n (c+1)) d
def Field {k n : Nat} (x : Signs k n) := ∃ h : Nat → Nat → Int,
  (∀ y < Side n k, ∀ c ≤ Side n k, VMenu x y c (h y c-h (y+1) c)) ∧
  ∀ y ≤ Side n k, ∀ c < Side n k, HMenu k n y c (h y c-h y (c+1))

private theorem horizontal_neg {k n y c : Nat} {d : Int} :
    HMenu k n y c (-d) ↔ HMenu k n y c d := by simp [HMenu,horizTest]

private def fld {k n : Nat} (hk : 0<k) (hn : 0<n) (x : Signs k n)
    (sel : Fin k → Bool) (y c : Nat) : Int :=
  let a : Fin k := ⟨district k n c,(by unfold district; have := Nat.min_le_right (c/(8*n)) (k-1); omega)⟩
  let b := decide (n ≤ (c/4) % (2*n))
  let i : Fin n := ⟨(c/4) % n,Nat.mod_lt _ hn⟩
  level (sel a) b (x a b i false) (x a b i true) y (c % 4)

private theorem fld_base {k n : Nat} (hk : 0<k) (hn : 0<n) (x : Signs k n)
    (sel : Fin k → Bool) (a : Fin k) (b : Bool) (i : Fin n) {s : Nat} (hs : s<4) (y : Nat) :
    fld hk hn x sel y (Column.base a b i+s) =
      level (sel a) b (x a b i false) (x a b i true) y s := by
  have rd := Column.read_column a b i (⟨s,hs⟩ : Fin 4)
  dsimp only at rd
  obtain ⟨_,hd,hr,hb⟩ := rd
  have hdist : district k n (Column.base a b i+s) = a.val := by
    simp [district,hd,Nat.min_eq_left (by have := a.isLt; omega : a.val≤k-1)]
  have hi : ((Column.base a b i+s)/4) % n = i.val := by
    have hdvd : n ∣ 2*n := ⟨2,by omega⟩
    rw [← Nat.mod_mod_of_dvd _ hdvd,hb]
    cases b <;> simp [Nat.mod_eq_of_lt i.isLt]
  unfold fld
  have hbk : decide (n ≤ ((Column.base a b i+s)/4) % (2*n)) = b := by
    rw [hb]; cases b <;> simp [Nat.not_le_of_lt i.isLt]
  simp only [hbk,hr]
  congr 2 <;> first | exact Fin.ext hdist | exact Fin.ext hi


private theorem of_signed {k n : Nat} (x : Signs k n) (a : Fin k) (b : Bool) (i : Fin n)
    (right : Bool) {d : Int} :
    signedAt x (Column.base a b i + (if right then 3 else 1)) right d ↔
      d = (if right then -1 else 1) * tone (x a b i right) := by
  constructor
  · rintro ⟨a',b',i',eq,hd⟩
    have e : Column.base a b i = Column.base a' b' i' := by
      change Column.base a b i + _ = Column.base a' b' i'+_ at eq
      omega
    have l := Column.read_column a b i 0
    have r := Column.read_column a' b' i' 0
    simp only [Fin.val_zero,Nat.add_zero,e] at l r
    have ha : a=a' := Fin.ext (l.2.1.symm.trans r.2.1)
    have hbi := l.2.2.2.symm.trans r.2.2.2
    have hb : b=b' := by
      have h1 := i.isLt; have h2 := i'.isLt
      cases b <;> cases b' <;> simp_all <;> omega
    subst b'; subst a'
    have hi : i=i' := Fin.ext (by omega)
    subst i'
    exact hd
  · intro hd
    exact ⟨a,b,i,rfl,hd⟩

private theorem vcanonical {k n : Nat} (x : Signs k n) (a : Fin k) (b : Bool)
    (i : Fin n) {s : Nat} (hs : s<4) (y : Nat) (d : Int) :
    VMenu x y (Column.base a b i+s) d ↔ vertTest b (x a b i false) (x a b i true) y s d := by
  obtain ⟨_,_,hr,hb⟩ := Column.read_column a b i (⟨s,hs⟩ : Fin 4)
  dsimp only at hr hb
  have hb' : ((Column.base a b i+s)/4) % (2*n)<n ↔ b=false := by
    rw [hb]; cases b <;> simp [i.isLt]
  simp only [VMenu,vertTest,hr,hb']
  by_cases h1 : s=1
  · subst s
    have h : signedAt x (Column.base a b i+1) false d ↔ d=tone (x a b i false) := by
      simpa using of_signed x a b i false (d:=d)
    simp [h]
  by_cases h3 : s=3
  · subst s
    have h : signedAt x (Column.base a b i+3) true d ↔ d= -tone (x a b i true) := by
      simpa using of_signed x a b i true (d:=d)
    simp [h,h1]
  simp [h1,h3]

private theorem level_zero (sel bank l r : Bool) (y : Nat) :
    level sel bank l r y 0 = if y<3 then 0 else rail sel := by
  by_cases h : y<3
  · interval_cases y <;> rfl
  · simp [level,h,show y≠0 by omega,show y≠1 by omega,show y≠2 by omega]

private theorem fld_zero {k n : Nat} (hk : 0<k) (hn : 0<n) (x : Signs k n)
    (sel : Fin k → Bool) (y c : Nat) (hc : c % 4=0) :
    fld hk hn x sel y c = if y<3 then 0 else
      rail (sel ⟨district k n c,by unfold district; have := Nat.min_le_right (c/(8*n)) (k-1); omega⟩) := by
  simp only [fld,hc,level_zero]

private theorem construct_field {k n : Nat} (hk : 0<k) (hn : 0<n) (x : Signs k n)
    (good : ∀ a, ∃ b, ∀ i, x a b i false = x a b i true) : Field x := by
  classical
  choose sel hsel using good
  refine ⟨fld hk hn x sel,?_,?_⟩
  · intro y hy c hc
    obtain lt | rfl := lt_or_eq_of_le hc
    · obtain ⟨a,b,i,s,rfl⟩ := Column.cover hn lt
      rw [fld_base hk hn x sel a b i s.isLt,fld_base hk hn x sel a b i s.isLt,
        vcanonical x a b i s.isLt]
      apply testV
      · rintro rfl
        exact hsel a i
      · exact s.isLt
    · have hz : Side n k % 4 = 0 := by
        rw [show Side n k = 4*(2*n*k) by dsimp [Side]; ring]; simp
      rw [fld_zero hk hn x sel y _ hz,fld_zero hk hn x sel (y+1) _ hz]
      have rr (b : Bool) : (rail b).natAbs ≤ 1 := by cases b <;> decide
      simp only [VMenu,hz,ite_true]
      split_ifs <;> simp_all [rail] <;> split_ifs <;> omega
  · intro y hy c hc
    obtain ⟨a,b,i,s,rfl⟩ := Column.cover hn hc
    obtain ⟨_,hd,hm,_⟩ := Column.read_column a b i s
    have hd0 : district k n (Column.base a b i+s.val) = a.val := by
      simp [district,hd,Nat.min_eq_left (by have := a.isLt; omega : a.val≤k-1)]
    have agree : b=sel a → x a b i false=x a b i true := by rintro rfl; exact hsel a i
    rw [fld_base hk hn x sel a b i s.isLt]
    by_cases small : s.val<3
    · have hs : s.val+1<4 := by omega
      obtain ⟨_,hd',_,_⟩ := Column.read_column a b i (⟨s.val+1,hs⟩:Fin 4)
      have next := fld_base hk hn x sel a b i hs y
      have deq : district k n (Column.base a b i+s.val) =
          district k n (Column.base a b i+s.val+1) := by
        simp only [district,hd,Nat.add_assoc,hd']
      simpa only [HMenu,hm,deq,eq_self_iff_true,Nat.add_assoc,next] using
        (testH (sel a) b (x a b i false) (x a b i true) agree y s.val small)
    · have hs : s.val=3 := by have := s.isLt; omega
      have zero : (Column.base a b i+s.val+1) % 4=0 := by omega
      let c := Column.base a b i+s.val+1
      let a' : Fin k := ⟨district k n c,by dsimp [district]; have := Nat.min_le_right (c/(8*n)) (k-1); omega⟩
      have val0 : fld hk hn x sel y c = level (sel a') false false false y 0 := by
        rw [fld_zero hk hn x sel y c zero]
        rw [level_zero]
      have h := testBoundary (sel a) b (x a b i false) (x a b i true) (sel a') false false false y
      have same : district k n (Column.base a b i+s.val)=district k n c → sel a=sel a' :=
        fun e => congrArg sel (Fin.ext (hd0.symm.trans e))
      change horizTest y _ (district k n (Column.base a b i+s.val)=district k n c)
        (level (sel a) b (x a b i false) (x a b i true) y s.val-fld hk hn x sel y c)
      rw [val0,hm,hs]
      unfold horizTest at *
      split_ifs at * <;> simp_all


private theorem diff_bounds {d : Int} (h : d.natAbs ≤ 1) : -1 ≤ d ∧ d ≤ 1 := by
  have ha := Int.le_natAbs (a:=d)
  have hb := Int.le_natAbs (a:= -d)
  rw [Int.natAbs_neg] at hb
  omega

private theorem force_bank (b l r : Bool) (T R A B S U : Int)
    (hb : b = decide ((R-T) % 2 = 0))
    (h₁ : T-A=tone l) (h₂ : B-T= -tone r)
    (h₃ : (A-S).natAbs≤1) (h₄ : (S-B).natAbs≤1)
    (h₅ : (U-R).natAbs=1) (h₆ : if b=false then (S-U).natAbs=1 else S-U=0) : l=r := by
  obtain ⟨h₇,h₈⟩ := diff_bounds h₃
  obtain ⟨h₉,h₁₀⟩ := diff_bounds h₄
  rw [Int.natAbs_eq_iff] at h₅
  cases b <;> cases l <;> cases r <;> simp_all [tone,Int.natAbs_eq_iff] <;> omega

private theorem extract_field {k n : Nat} (hk : 0<k) (hn : 0<n) (x : Signs k n)
    (field : Field x) : ∀ a, ∃ b, ∀ i, x a b i false = x a b i true := by
  obtain ⟨H,hv,hh⟩ := field
  have hm : 3 ≤ Side n k := by
    have h := Nat.mul_le_mul (show 8 ≤ 8*n by omega) (show 1 ≤ k by omega)
    dsimp [Side]; omega
  have top (c : Nat) : c ≤ Side n k → H 0 c=H 0 0 := by
    induction c with
    | zero => simp
    | succ c ih =>
      intro hc
      have e := (hh 0 (by omega) c (by omega)).2
      change H 0 c-H 0 (c+1)=0 at e
      have e' := ih (by omega)
      omega
  have buffer (c : Nat) (hc : c≤Side n k) (he : c % 4=0) : H 2 c=H 0 0 := by
    have vv := (hv 0 (by omega) c hc).2
    have ww := (hv 1 (by omega) c hc).2
    simp [he] at vv ww
    have tt := top c hc
    omega
  have dmono {a b : Nat} (h : a≤b) : district k n a≤district k n b := by
    exact min_le_min_right _ (Nat.div_le_div_right h)
  have span (c₀ c : Nat) : c₀≤c → c≤Side n k → district k n c₀=district k n c →
      H 3 c₀=H 3 c := by
    induction c with
    | zero =>
      intro hc _ _
      have eq : c₀=0 := by omega
      rw [eq]
    | succ c ih =>
      intro hc hb hd
      by_cases h : c₀=c+1
      · simp [h]
      have le₀ : c₀≤c := by omega
      have hd' : district k n c₀=district k n c := by
        have h1 := dmono le₀
        have h2 := dmono (Nat.le_succ c)
        exact le_antisymm h1 (by rw [hd]; exact h2)
      have eq := hd'.symm.trans hd
      have e := (hh 3 hm c (by omega)).2
      simp [eq] at e
      have := ih le₀ (by omega) hd'
      omega
  intro a
  let ref := Column.base a false (⟨0,hn⟩ : Fin n)
  let b := decide ((H 3 ref-H 0 0) % 2=0)
  refine ⟨b,?_⟩
  intro i
  let C := Column.base a b i
  have rd (s : Nat) (hs : s<4) := Column.read_column a b i (⟨s,hs⟩ : Fin 4)
  have r0 := rd 0 (by decide)
  have r1 := rd 1 (by decide)
  have r2 := rd 2 (by decide)
  have r3 := rd 3 (by decide)
  change C+0<Side n k ∧ _ ∧ (C+0) % 4=0 ∧ _ at r0
  change C+1<Side n k ∧ _ ∧ (C+1) % 4=1 ∧ _ at r1
  change C+2<Side n k ∧ _ ∧ (C+2) % 4=2 ∧ _ at r2
  change C+3<Side n k ∧ _ ∧ (C+3) % 4=3 ∧ _ at r3
  have lt := r3.1
  have c0 := r0.2.2.1
  have c3 := r3.2.2.1
  have refread := Column.read_column a false (⟨0,hn⟩ : Fin n) 0
  change ref+0<Side n k ∧ (ref+0)/(8*n)=a.val ∧ _ at refread
  have refbound := refread.1
  have refdist : district k n ref=district k n (C+2) := by
    have h0 : ref/(8*n)=a.val := by simpa using refread.2.1
    have h2 : (C+2)/(8*n)=a.val := r2.2.1
    simp [district,h0,h2]
  have same : H 3 (C+2)=H 3 ref := by
    rcases le_total ref (C+2) with h|h
    · exact (span _ _ h (by omega) refdist).symm
    · exact span _ _ h (by omega) refdist.symm
  have vert (y s : Nat) (hy : y < Side n k) (hs : s<4) :
      vertTest b (x a b i false) (x a b i true) y s (H y (C+s)-H (y+1) (C+s)) :=
    (vcanonical x a b i hs _ _).mp (hv y hy _ (by omega))
  have A := (vert 0 1 (by omega) (by decide)).2
  have B := (vert 1 3 (by omega) (by decide)).2
  have U := (vert 2 2 (by omega) (by decide)).2
  have S := (vert 1 2 (by omega) (by decide)).2
  change H 0 (C+1)-H 1 (C+1)=tone (x a b i false) at A
  change H 1 (C+3)-H 2 (C+3)= -tone (x a b i true) at B
  change (H 2 (C+2)-H 3 (C+2)).natAbs=1 at U
  change (if b=false then (H 1 (C+2)-H 2 (C+2)).natAbs=1 else H 1 (C+2)-H 2 (C+2)=0) at S
  rw [top _ (by omega)] at A
  have eo := (hh 2 (by omega) (C+3) (by omega)).2
  simp [c3] at eo
  have eb := buffer (C+4) (by omega) (by omega)
  have eq : H 2 (C+3)=H 2 (C+4) := sub_eq_zero.mp eo
  have z := eq.trans eb
  rw [z] at B
  rw [same] at U
  exact force_bank b _ _ (H 0 0) (H 3 ref) (H 1 (C+1)) (H 1 (C+3))
    (H 1 (C+2)) (H 2 (C+2)) rfl A B (hh 1 (by omega) (C+1) (by omega)).1
    (hh 1 (by omega) (C+2) (by omega)).1 U S


def GridLabels {n k : Nat} (z : Wall n k → Int) := ∃ h : Site n k → Int,
  ∀ e, validW e → ∀ p, nextW e p →
    z e = if e.2=false ∨ e.1.2.val % 2=0 then h e.1-h p else h p-h e.1

private def atSite (n k y c : Nat) : Site n k :=
  (⟨min y (Side n k),by omega⟩,⟨min c (Side n k),by omega⟩)

private theorem label_field {n k : Nat} (x : Signs k n) :
    (∃ z : Wall n k → Int, (∀ e, validW e → menuW x e (z e)) ∧ GridLabels z) ↔ Field x := by
  constructor
  · rintro ⟨z,hm,H,hz⟩
    refine ⟨fun y c => H (atSite n k y c),?_,?_⟩
    · intro y hy c hc
      let v := atSite n k y c
      let w := atSite n k (y+1) c
      have vy : v.1.val=y := Nat.min_eq_left (by omega)
      have vc : v.2.val=c := Nat.min_eq_left hc
      have wy : w.1.val=y+1 := Nat.min_eq_left (by omega)
      have val : validW (k:=k) (n:=n) (v,false) := by change v.1.val < _; omega
      have nx : nextW (k:=k) (n:=n) (v,false) w := by
        exact ⟨rfl,wy.trans (congrArg Nat.succ vy).symm⟩
      have he := hz (v,false) val w nx
      have m := hm (v,false) val
      change z (v,false)=H v-H w at he
      change VMenu x v.1.val v.2.val _ at m
      rwa [he,vy,vc] at m
    · intro y hy c hc
      let v := atSite n k y c
      let w := atSite n k y (c+1)
      have vy : v.1.val=y := Nat.min_eq_left hy
      have vc : v.2.val=c := Nat.min_eq_left (by omega)
      have wc : w.2.val=c+1 := Nat.min_eq_left (by omega)
      have val : validW (k:=k) (n:=n) (v,true) := by change v.2.val < _; omega
      have nx : nextW (k:=k) (n:=n) (v,true) w := by
        exact ⟨rfl,wc.trans (congrArg Nat.succ vc).symm⟩
      have he := hz (v,true) val w nx
      have m := hm (v,true) val
      change z (v,true)=(if true=false ∨ v.2.val % 2=0 then H v-H w else H w-H v) at he
      change HMenu k n v.1.val v.2.val _ at m
      rw [he,vy,vc] at m
      by_cases even : c % 2=0
      · simpa [even] using m
      · have neg := (horizontal_neg (k:=k) (n:=n) (y:=y) (c:=c) (d:=H v-H w)).mp
        apply neg
        simpa [even,neg_sub] using m
  · rintro ⟨H,hv,hh⟩
    let z : Wall n k → Int := fun e =>
      let y := e.1.1.val
      let c := e.1.2.val
      if e.2 then if c % 2=0 then H y c-H y (c+1) else H y (c+1)-H y c
      else H y c-H (y+1) c
    refine ⟨z,?_,fun v => H v.1.val v.2.val,?_⟩
    · rintro ⟨⟨y,c⟩,b⟩ he
      cases b with
      | false => exact hv y.val he c.val (by have := c.isLt; omega)
      | true =>
        have h := hh y.val (by have := y.isLt; omega) c.val he
        change HMenu k n y.val c.val (if c.val % 2=0 then _ else _)
        split_ifs
        · exact h
        · simpa [neg_sub] using (horizontal_neg.mpr h)
    · rintro ⟨⟨y,c⟩,b⟩ _ ⟨y',c'⟩ he
      cases b with
      | false =>
        change c=c' ∧ y'.val=y.val+1 at he
        obtain ⟨rfl,hy⟩ := he
        simp [z,hy]
      | true =>
        change y=y' ∧ c'.val=c.val+1 at he
        obtain ⟨rfl,hc⟩ := he
        simp [z,hc]



private theorem realize {k n : Nat} (hk : 0<k) (hn : 0<n) (x : Signs k n) :
    (∃ z : Wall n k → Int, (∀ e, validW e → menuW x e (z e)) ∧ Plane.walls z) ↔
      ∀ a, ∃ b, ∀ i, x a b i false=x a b i true := by
  constructor
  · rintro ⟨z,hm,hw⟩
    exact extract_field hk hn x ((label_field x).mp ⟨z,hm,Plane.necessary hw⟩)
  · intro h
    obtain ⟨z,hm,hl⟩ := (label_field x).mpr (construct_field hk hn x h)
    refine ⟨z,hm,Plane.sufficient ?_ hl⟩
    intro e he
    exact abs_le.mpr (diff_bounds (hm e he).1)


end PEqualNP.Outside.L_lib_2803

open PEqualNP.Outside.L_lib_2803 in
theorem PEqualNP.Outside.L_lib_2803 : ∀ k n : Nat, 1 ≤ k → 1 ≤ n →
  let m := 8*n*k
  let V := Fin (m+1) × Fin (m+1)
  let I := V × Bool
  let valid := fun e : I => if e.2 then e.1.2.val < m else e.1.1.val < m
  let X := fun p : V => 120*p.2.val+20
  let Y := fun p : V => 120*p.1.val+60*(p.2.val % 2)+20
  let other := fun p : V => 120*p.1.val+60*((p.2.val+1) % 2)+20
  let W := 120*m+100
  let cx := fun e : I => X e.1 + (if e.2 then 60 else 0)
  let cy := fun e : I => if e.2 then 120*e.1.1.val+51 else Y e.1+61
  let core := fun (x y : Nat) => ∀ e : I, valid e → ¬(cx e-8 < x ∧ x < cx e+8 ∧ y = cy e)
  let live := fun (x y : Nat) => core x y ∨ ∃ e : I, valid e ∧ x = cx e ∧ y = cy e
  let track := fun (e : I) (x y : Nat) => if e.2 then
    (y = Y e.1 ∧ X e.1 ≤ x ∧ x ≤ cx e) ∨
    (y = other e.1 ∧ cx e ≤ x ∧ x ≤ X e.1+120) ∨
    (x = cx e ∧ min (Y e.1) (other e.1) ≤ y ∧ y ≤ max (Y e.1) (other e.1))
    else x = X e.1 ∧ Y e.1 ≤ y ∧ y ≤ Y e.1+120
  let pin := fun (x y : Nat) => (x+y) % 2 = 0 ∧ core x y ∧
    ((∃ p : V, x = X p ∧ y = Y p) ∨ ∃ e : I, valid e ∧ track e x y)
  let step := fun (u v : Fin 3) => if (u.val+1) % 3 = v.val then (1 : Int) else -1
  let rim := fun (f : Nat → Nat → Fin 3) (x z y t : Nat) =>
    (∑ j ∈ Finset.range (z-x), step (f (x+j) y) (f (x+j+1) y)) +
    (∑ j ∈ Finset.range (t-y), step (f z (y+j)) (f z (y+j+1))) -
    (∑ j ∈ Finset.range (z-x), step (f (x+j) t) (f (x+j+1) t)) -
    (∑ j ∈ Finset.range (t-y), step (f x (y+j)) (f x (y+j+1)))
  let next := fun (e : I) (p : V) => if e.2 then
    e.1.1 = p.1 ∧ p.2.val = e.1.2.val+1 else e.1.2 = p.2 ∧ p.1.val = e.1.1.val+1
  let base := fun (a : Fin k) (b : Bool) (i : Fin n) =>
    4*(2*n*a.val + (if b then n else 0) + i.val)
  let district := fun c : Nat => min (c / (8*n)) (k-1)
  let group := fun v : V =>
    if 3 ≤ v.1.val ∨ (1 ≤ v.1.val ∧ v.2.val % 4 = 2)
    then district v.2.val + 1 else 0
  ∀ x : Fin k → Bool → Fin n → Bool → Bool,
    let sign := fun (c : Nat) (right : Bool) (d : Int) =>
      ∃ a b i, c = base a b i + (if right then 3 else 1) ∧
        d = (if right then -1 else 1) * (if x a b i right then 1 else -1)
    let menu := fun (e : I) (d : Int) =>
      let y := e.1.1.val
      let c := e.1.2.val
      let s := c % 4
      d.natAbs ≤ 1 ∧
      (if e.2 then
        if y = 0 then d = 0 else if y = 1 then True else if y = 2 then
          (if s = 1 ∨ s = 2 then True else d = 0)
        else if district c = district (c+1) then d = 0 else True
      else if y = 0 then
        if s = 0 then d = 0 else if s = 1 then sign c false d else
          if s = 2 then True else d.natAbs = 1
      else if y = 1 then
        if s = 0 then d = 0 else if s = 1 then d.natAbs = 1 else
          if s = 3 then sign c true d else
          if (c / 4) % (2*n) < n then d.natAbs = 1 else d = 0
      else if y = 2 then (if s = 2 then d.natAbs = 1 else True)
      else d = 0)
    let link := fun a b : V => ∃ e : I, valid e ∧
      ((e.1 = a ∧ next e b) ∨ (e.1 = b ∧ next e a)) ∧
      ∀ d d', menu e d → menu e d' → d % 2 = d' % 2
    (∀ a b, Relation.ReflTransGen link a b ↔ group a = group b) ∧
    (∀ j : Fin (k+1), ∃ v, group v = j.val) ∧
    ((∃ z : I → Int, (∀ e, valid e → menu e (z e)) ∧
      (∃ f : Nat → Nat → Fin 3,
      (∀ x ≤ W, ∀ y ≤ W, live x y →
        (x < W → live (x+1) y → f x y ≠ f (x+1) y) ∧ (y < W → live x (y+1) → f x y ≠ f x (y+1))) ∧
      (∀ x ≤ W, ∀ y ≤ W, pin x y → f x y = 0) ∧
      ∀ e : I, valid e →
        rim f (cx e-8) (cx e+8) (cy e-1) (cy e+1) = 0 ∧
        let s := rim f (cx e-8) (cx e) (cy e-1) (cy e+1)
        s = 6*z e)) ↔ ∀ a, ∃ b, ∀ i, x a b i false = x a b i true) := by
  intro k n hk hn
  dsimp only
  intro x
  exact ⟨(components hk hn x).1,(components hk hn x).2,realize hk hn x⟩
