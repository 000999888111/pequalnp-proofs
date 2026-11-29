import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_lib_2777
abbrev V (m : Nat) := Fin (m+1) × Fin (m+1)
abbrev E (m : Nat) := V m × Bool
abbrev Color := Nat → Nat → Fin 3
def ok {m} (e : E m) := if e.2 then e.1.2.val < m else e.1.1.val < m
def X {m} (p : V m) := 120*p.2.val+20
def Y {m} (p : V m) := 120*p.1.val+60*(p.2.val % 2)+20
def other {m} (p : V m) := 120*p.1.val+60*((p.2.val+1)%2)+20
def W (m : Nat) := 120*m+100
def cx {m} (e : E m) := X e.1+(if e.2 then 60 else 0)
def cy {m} (e : E m) := if e.2 then 120*e.1.1.val+51 else Y e.1+61
def core (m x y : Nat) := ∀ e : E m,ok e → ¬(cx e-8<x ∧ x<cx e+8 ∧ y=cy e)
def live (m x y : Nat) := core m x y ∨ ∃ e : E m,ok e ∧ x=cx e ∧ y=cy e
def track {m} (e : E m) (x y : Nat) := if e.2 then
  (y=Y e.1 ∧ X e.1≤x ∧ x≤cx e) ∨ (y=other e.1 ∧ cx e≤x ∧ x≤X e.1+120) ∨
  (x=cx e ∧ min (Y e.1) (other e.1)≤y ∧ y ≤ max (Y e.1) (other e.1))
  else x=X e.1 ∧ Y e.1≤y ∧ y≤Y e.1+120
def pin (m x y : Nat) := (x+y)%2=0 ∧ core m x y ∧ ((∃ p : V m,x=X p ∧ y=Y p) ∨ ∃ e : E m,ok e ∧ track e x y)
def step (u v : Fin 3) : Int := if (u.val+1)%3=v.val then 1 else -1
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
end PEqualNP.Outside.L_lib_2777

namespace PEqualNP.Outside.L_lib_2777
def checkHeight (x y : Nat) : Int := ((x+y)%2 : Nat)
def checkColor (x y : Nat) : Fin 3 := ⟨(x+y)%2,by omega⟩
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
end PEqualNP.Outside.L_lib_2777

namespace PEqualNP.Outside.L_lib_2777
theorem evenCore (m x y : Nat) (h : y%2=0) : core m x y := by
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
theorem wallBounds {m} (e : E m) (ok' : ok e) : cx e+8 ≤ W m ∧ 1 ≤ cy e ∧ cy e+1 ≤ W m ∧ cy e%2=1 := by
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
    {y} (even : y%2=0) (yw : y+2 ≤ W m) (x) (xw : x ≤ W m) (safe : core m x (y+1)) :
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
end PEqualNP.Outside.L_lib_2777

namespace PEqualNP.Outside.L_lib_2777
def height (f : Color) (x y : Nat) : Int := vert f 0 y + row f x y
theorem bandRise {m} {f : Color} (law : legal m f)
    (whole : ∀ e : E m,ok e → rim f (cx e-8) (cx e+8) (cy e-1) (cy e+1)=0)
    {x y : Nat} (ev : y%2=0) (yw : y+2 ≤ W m) (xw : x ≤ W m) (safe : core m x (y+1)) :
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
    (xw : x+2 ≤ W m) (yw : y ≤ W m) (ev : y%2=0) (eq : f (x+2) y=f x y) :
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
    (xw : x ≤ W m) (yw : y+2 ≤ W m) (ev : y%2=0) (safe : core m x (y+1))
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
  have ev : b%2=0 := by omega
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
end PEqualNP.Outside.L_lib_2777

namespace PEqualNP.Outside.L_lib_2777
theorem evenWalk (g : Nat → Int) {a b : Nat} (ab : a ≤ b) (ae : a%2=0) (be : b%2=0)
    (step2 : ∀ j, a ≤ j → j+2 ≤ b → j%2=0 → g (j+2)=g j) : g a=g b := by
  have walk (k : Nat) (h : a+2*k ≤ b) : g (a+2*k)=g a := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show a+2*(k+1)=(a+2*k)+2 by omega,step2 _ (by omega) (by omega) (by omega)]
      exact ih (by omega)
  obtain ⟨k,hk⟩ : ∃ k, b=a+2*k := ⟨(b-a)/2,by omega⟩
  exact hk ▸ (walk k (by omega)).symm
theorem evenWalkBoth (g : Nat → Int) {a b : Nat} (ae : a%2=0) (be : b%2=0)
    (step2 : ∀ j, min a b ≤ j → j+2 ≤ max a b → j%2=0 → g (j+2)=g j) : g a=g b := by
  rcases le_total a b with h|h
  · exact evenWalk g h ae be (by simpa [min_eq_left h,max_eq_right h] using step2)
  · exact (evenWalk g h be ae (by simpa [min_eq_right h,max_eq_left h] using step2)).symm
theorem evenX {m} (p : V m) : X p%2=0 := by unfold X; omega
theorem evenY {m} (p : V m) : Y p%2=0 := by unfold Y; omega
theorem evenCx {m} (e : E m) : cx e%2=0 := by rcases e with ⟨p,b⟩; cases b <;> simp [cx,X] <;> omega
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
    bottom e%2=0 ∧ topY e%2=0 ∧ bottom e ≤ cy e-1 ∧ cy e+1 ≤ topY e ∧ topY e ≤ W m := by
  rcases e with ⟨⟨r,c⟩,b⟩
  have rh := r.isLt
  have ch := c.isLt
  cases b <;> simp [bottom,topY,Y,cy,W,ok] at * <;> omega
end PEqualNP.Outside.L_lib_2777

namespace PEqualNP.Outside.L_lib_2777
def fixedPins {m} (f : Color) := ∀ x ≤ W m,∀ y ≤ W m,pin m x y → f x y=0
def wholeWall {m} (f : Color) := ∀ e : E m,ok e → rim f (cx e-8) (cx e+8) (cy e-1) (cy e+1)=0
theorem fromTrack {m} {f : Color} (fixed : fixedPins (m:=m) f) (e : E m) (he : ok e)
    {x y} (xw : x ≤ W m) (yw : y ≤ W m) (ex : x%2=0) (ey : y%2=0) (tr : track e x y) : f x y=0 :=
  fixed x xw y yw ⟨by omega,evenCore _ _ _ ey,Or.inr ⟨e,he,tr⟩⟩
theorem rowJoin {m} {f : Color} (law : legal m f) (fixed : fixedPins (m:=m) f)
    (e : E m) (he : ok e) (p : V m) (inc : p=e.1 ∨ next e p) :
    height f (X p) (Y p)=height f (cx e) (Y p) := by
  have ⟨px,py⟩ := vertexBounds p
  have ⟨wx,_,_⟩ := wallBounds e he
  apply evenWalkBoth (fun j => height f j (Y p)) (evenX p) (evenCx e)
  intro j hj jh ej
  have pinAt (k : Nat) (lo : min (X p) (cx e) ≤ k) (hi : k ≤ max (X p) (cx e)) (ek : k%2=0) : f k (Y p)=0 :=
    fromTrack fixed e he (by omega) py ek (evenY p) (rowTrack e p inc lo hi)
  exact pairEast law (by omega) py (evenY p) (by rw [pinAt (j+2) (by omega) jh (by omega),pinAt j hj (by omega) ej])
theorem columnJoin {m} {f : Color} (law : legal m f) (whole : wholeWall (m:=m) f) (fixed : fixedPins (m:=m) f)
    (e : E m) (he : ok e) :
    height f (cx e) (bottom e)=height f (cx e) (cy e-1) ∧
    height f (cx e) (cy e+1)=height f (cx e) (topY e) ∧
    f (cx e) (cy e+1)=f (cx e) (cy e-1) := by
  obtain ⟨wx,lo,wy,odd⟩ := wallBounds e he
  obtain ⟨eb,et,lb,ut,tw⟩ := columnLimits e he
  have pinAt (k : Nat) (lo : bottom e ≤ k) (hi : k ≤ topY e) (ek : k%2=0) : f (cx e) k=0 :=
    fromTrack fixed e he (by omega) (by omega) (evenCx e) ek (columnTrack e lo hi)
  have pair (j : Nat) (lo : bottom e ≤ j) (hi : j+2 ≤ topY e) (ev : j%2=0) (valid : j+1≠cy e) :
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
end PEqualNP.Outside.L_lib_2777

namespace PEqualNP.Outside.L_lib_2777
abbrev Plane := Nat → Nat → Int
def shade (h : Int) : Fin 3 := ⟨(h%3).toNat,by omega⟩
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
  have ev : y%2=0 := by omega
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
end PEqualNP.Outside.L_lib_2777

namespace PEqualNP.Outside.L_lib_2777
theorem fillRow {m} {h : Plane} (sl : slope m h) {a b y : Nat} (ab : a ≤ b) (ev : y%2=0) :
    (∑ j∈Finset.range (b-a), east (fill m h) (a+j) y)=h b y-h a y := by
  have edge (i : Nat) : east (fill m h) i y=h (i+1) y-h i y := by
    have u := evenCore m i y ev
    have v := evenCore m (i+1) y ev
    unfold east
    rw [fillCore u,fillCore v]
    exact (shadeStep ((sl _ _ u).1 v)).2
  simp_rw [edge]
  rw [telescope (fun k => h k y),show a+(b-a)=b by omega]
theorem fillSide {m} {h : Plane} (sl : slope m h) {x y : Nat} (ev : y%2=0) (safe : core m x (y+1)) :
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
  have ev : b%2=0 := by omega
  have e2 : (b+2)%2=0 := by omega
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
end PEqualNP.Outside.L_lib_2777

namespace PEqualNP.Outside.L_lib_2777
abbrev Pt := Nat × Nat
def par (p : Pt) : Int := ((p.1+p.2)%2 : Nat)
def unitStep (p q : Pt) := (p.1=q.1 ∧ (p.2+1=q.2 ∨ q.2+1=p.2)) ∨
  (p.2=q.2 ∧ (p.1+1=q.1 ∨ q.1+1=p.1))
def near (m : Nat) (p q : Pt) := core m p.1 p.2 ∧ core m q.1 q.2 ∧ unitStep p q
def trip (m n : Nat) (a b : Pt) := ∃ P : Nat → Pt,P 0=a ∧ P n=b ∧ ∀ i < n,near m (P i) (P (i+1))
theorem nearSymm {m a b} (e : near m a b) : near m b a := by
  obtain ⟨ac,bc,step'⟩ := e
  exact ⟨bc,ac,by unfold unitStep at *; tauto⟩
theorem nearPar {m a b} (e : near m a b) : (par b-par a)%2=1 ∧ par b ≤ par a+1 := by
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
theorem tripParity {m n a b} (t : trip m n a b) : ((n:Int)-(par b-par a))%2=0 := by
  obtain ⟨P,ha,hb,edges⟩ := t
  have all (i) (hi : i ≤ n) : ((i:Int)-(par (P i)-par (P 0)))%2=0 := by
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
  have hp (b) : (H b-par b)%2=0 := by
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
end PEqualNP.Outside.L_lib_2777

namespace PEqualNP.Outside.L_lib_2777
def shape {m} (p : V m) (x y : Nat) : Prop :=
  (x=X p ∧ y+58 ≥ Y p ∧ y ≤ Y p+60) ∨
  (y=Y p ∧ x ≤ X p+60 ∧ X p ≤ x+60) ∨
  ((x=X p+60 ∨ x+60=X p) ∧
    (if p.2.val % 2=0 then Y p ≤ y ∧ y ≤ Y p+30 else y ≤ Y p ∧ Y p ≤ y+28))
def cluster {m} (p : V m) (a : Pt) := a.1%2=0 ∧ a.2%2=0 ∧ shape p a.1 a.2
def successor {m} (e : E m) (he : ok e) : V m :=
  match e with
  | ((r,c),true) => (r,⟨c.val+1,by simp [ok] at he; omega⟩)
  | ((r,c),false) => (⟨r.val+1,by simp [ok] at he; omega⟩,c)
theorem successorNext {m} (e : E m) (he : ok e) : next e (successor e he) := by
  rcases e with ⟨p,b⟩
  cases b <;> simp [next,successor]
set_option maxHeartbeats 1200000 in
theorem trackShapes {m} (e : E m) (p : V m) (hn : next e p) {x y}
    (tr : track e x y) (safe : core m x y) (he : ok e) (ev : (x+y)%2=0) :
    cluster e.1 (x,y) ∨ cluster p (x,y) := by
  have cut := safe e he
  rcases e with ⟨⟨r,c⟩,b⟩
  rcases p with ⟨s,t⟩
  cases b <;> simp [next] at hn <;> obtain ⟨eq,h⟩ := hn <;> cases eq <;>
    by_cases hc : c.val % 2=0
  all_goals first | have hn' : (c.val+1)%2=1 := by omega | have hn' : (c.val+1)%2=0 := by omega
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
end PEqualNP.Outside.L_lib_2777

namespace PEqualNP.Outside.L_lib_2777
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
end PEqualNP.Outside.L_lib_2777

namespace PEqualNP.Outside.L_lib_2777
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
  all_goals first | have hn' : (c.val+1)%2=1 := by omega | have hn' : (c.val+1)%2=0 := by omega
  all_goals simp only [man,delta,abs_eq_max_neg] at nearby
  all_goals simp [shape,X,Y,cx,cy,h,hc,hn'] at A B ⊢ <;> omega
end PEqualNP.Outside.L_lib_2777

namespace PEqualNP.Outside.L_lib_2777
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
end PEqualNP.Outside.L_lib_2777

namespace PEqualNP.Outside.L_lib_2777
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
end PEqualNP.Outside.L_lib_2777

open PEqualNP.Outside.L_lib_2777 in
theorem PEqualNP.Outside.L_lib_2777 : (∀ m : Nat,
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
  let forward := fun e : I => e.2 = false ∨ e.1.2.val % 2 = 0
  ∀ z : I → Int, (∀ e, valid e → |z e| ≤ 1) →
    ((∃ k : V → Int, ∀ e, valid e → ∀ p, next e p →
      z e = (if forward e then k e.1 - k p else k p - k e.1)) ↔
    ∃ f : Nat → Nat → Fin 3,
      (∀ x ≤ W, ∀ y ≤ W, live x y →
        (x < W → live (x+1) y → f x y ≠ f (x+1) y) ∧ (y < W → live x (y+1) → f x y ≠ f x (y+1))) ∧
      (∀ x ≤ W, ∀ y ≤ W, pin x y → f x y = 0) ∧
      ∀ e : I, valid e →
        rim f (cx e-8) (cx e+8) (cy e-1) (cy e+1) = 0 ∧
        let s := rim f (cx e-8) (cx e) (cy e-1) (cy e+1)
        s = 6*z e)) := by
  intro m v i valid xp yp op endp px py inside on route fixed sg around nb fw z hz
  change labels z ↔ walls z
  exact ⟨sufficient hz,necessary⟩
