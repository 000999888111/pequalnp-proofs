import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_lib_2679_aux.Phys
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
end PEqualNP.Outside.L_lib_2679_aux.Phys

namespace PEqualNP.Outside.L_lib_2679_aux.Phys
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
end PEqualNP.Outside.L_lib_2679_aux.Phys

namespace PEqualNP.Outside.L_lib_2679_aux.Phys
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
end PEqualNP.Outside.L_lib_2679_aux.Phys

namespace PEqualNP.Outside.L_lib_2679_aux.Phys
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
end PEqualNP.Outside.L_lib_2679_aux.Phys

namespace PEqualNP.Outside.L_lib_2679_aux.Phys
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
end PEqualNP.Outside.L_lib_2679_aux.Phys

namespace PEqualNP.Outside.L_lib_2679_aux.Phys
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
end PEqualNP.Outside.L_lib_2679_aux.Phys

namespace PEqualNP.Outside.L_lib_2679_aux.Phys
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
end PEqualNP.Outside.L_lib_2679_aux.Phys

namespace PEqualNP.Outside.L_lib_2679_aux.Phys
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
end PEqualNP.Outside.L_lib_2679_aux.Phys

namespace PEqualNP.Outside.L_lib_2679_aux.Phys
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
end PEqualNP.Outside.L_lib_2679_aux.Phys

namespace PEqualNP.Outside.L_lib_2679_aux.Phys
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
end PEqualNP.Outside.L_lib_2679_aux.Phys

namespace PEqualNP.Outside.L_lib_2679_aux.Phys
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
end PEqualNP.Outside.L_lib_2679_aux.Phys

namespace PEqualNP.Outside.L_lib_2679_aux.Phys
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
end PEqualNP.Outside.L_lib_2679_aux.Phys

namespace PEqualNP.Outside.L_lib_2679_aux.Phys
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
end PEqualNP.Outside.L_lib_2679_aux.Phys

namespace PEqualNP.Outside.L_lib_2679_aux.Phys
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
end PEqualNP.Outside.L_lib_2679_aux.Phys
namespace PEqualNP.Outside.L_lib_2679_aux.Tiles

abbrev rel (k : Nat) (p q : Fin 3) : Prop := (k = 1 → p = q) ∧ (k = 2 → p ≠ q)

def labHT : List (List Nat) := [[0, 0, 1, 0, 1, 0, 1, 0, 0, 0],
  [0, 0, 2, 0, 2, 0, 2, 0, 3, 0],
  [1, 0, 1, 0, 1, 0, 1, 0, 1, 0],
  [1, 0, 2, 1, 0, 1, 2, 0, 1, 0],
  [1, 0, 1, 2, 1, 0, 1, 0, 1, 0],
  [1, 0, 2, 1, 0, 1, 2, 0, 1, 0],
  [1, 0, 1, 2, 1, 0, 1, 0, 1, 0],
  [0, 0, 2, 0, 2, 0, 2, 0, 0, 0],
  [0, 0, 1, 0, 1, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

def labVT : List (List Nat) := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 1, 1, 1, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 2, 1, 2, 1, 0, 1, 2, 1, 0],
  [0, 0, 2, 2, 0, 2, 0, 0, 0, 0],
  [1, 2, 1, 2, 1, 2, 1, 2, 1, 0],
  [0, 0, 2, 2, 0, 2, 0, 0, 0, 0],
  [1, 2, 1, 0, 1, 2, 1, 2, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 1, 1, 1, 1, 0, 0, 0]]

def labH (x y : Nat) : Nat := (labHT.getD x []).getD y 0

def labV (x y : Nat) : Nat := (labVT.getD x []).getD y 0

def extT : List (List (List (Fin 3))) := [[[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 2, 0, 1, 0, 1, 0, 0, 0], [0, 0, 2, 2, 1, 1, 1, 1, 0, 0], [0, 0, 1, 2, 0, 1, 2, 0, 0, 0], [0, 0, 1, 1, 0, 0, 2, 2, 0, 0], [0, 0, 2, 1, 2, 0, 1, 0, 0, 0], [0, 0, 2, 2, 2, 2, 1, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 2, 0, 1, 0, 2, 0, 1, 0], [1, 1, 2, 2, 1, 1, 2, 2, 1, 1], [1, 0, 0, 2, 1, 1, 0, 0, 1, 0], [1, 1, 0, 0, 1, 1, 0, 0, 1, 1], [1, 0, 2, 0, 1, 1, 2, 0, 1, 0], [1, 1, 2, 2, 1, 1, 2, 2, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 1, 0, 2, 0, 1, 0, 2, 0], [2, 2, 1, 1, 2, 2, 1, 1, 2, 2], [2, 0, 0, 1, 2, 2, 0, 0, 2, 0], [2, 2, 0, 0, 2, 2, 0, 0, 2, 2], [2, 0, 1, 0, 2, 2, 1, 0, 2, 0], [2, 2, 1, 1, 2, 2, 1, 1, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  [[0, 0, 1, 0, 1, 0, 1, 0, 0, 0], [0, 0, 1, 1, 1, 1, 1, 1, 1, 0], [0, 0, 2, 0, 0, 0, 2, 0, 0, 0], [0, 0, 2, 2, 0, 0, 2, 2, 0, 0], [0, 0, 1, 2, 0, 0, 1, 0, 0, 0], [0, 0, 1, 1, 0, 0, 1, 1, 0, 0], [0, 0, 2, 1, 0, 0, 2, 0, 0, 0], [0, 0, 2, 2, 0, 0, 2, 2, 0, 0], [0, 0, 1, 0, 1, 0, 1, 0, 0, 0], [0, 0, 1, 1, 1, 1, 1, 1, 0, 0]],
  [[0, 0, 1, 0, 1, 0, 1, 0, 0, 0], [0, 0, 1, 1, 1, 1, 1, 1, 1, 0], [1, 0, 0, 0, 2, 0, 2, 0, 1, 0], [1, 1, 0, 0, 2, 2, 2, 2, 1, 1], [1, 0, 2, 0, 1, 2, 0, 0, 1, 0], [1, 1, 2, 2, 1, 1, 0, 0, 1, 1], [1, 0, 0, 2, 0, 1, 2, 0, 1, 0], [1, 1, 0, 0, 0, 0, 2, 2, 1, 1], [0, 0, 1, 0, 1, 0, 1, 0, 0, 0], [0, 0, 1, 1, 1, 1, 1, 1, 0, 0]],
  [[0, 0, 1, 0, 1, 0, 1, 0, 0, 0], [0, 0, 1, 1, 1, 1, 1, 1, 1, 0], [2, 0, 0, 0, 2, 0, 0, 0, 2, 0], [2, 2, 0, 0, 2, 2, 0, 0, 2, 2], [2, 0, 1, 0, 2, 2, 1, 0, 2, 0], [2, 2, 1, 1, 2, 2, 1, 1, 2, 2], [2, 0, 0, 1, 2, 2, 0, 0, 2, 0], [2, 2, 0, 0, 2, 2, 0, 0, 2, 2], [0, 0, 1, 0, 1, 0, 1, 0, 0, 0], [0, 0, 1, 1, 1, 1, 1, 1, 0, 0]],
  [[0, 0, 2, 0, 2, 0, 2, 0, 0, 0], [0, 0, 2, 2, 2, 2, 2, 2, 2, 0], [0, 0, 1, 0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 1, 0, 0, 1, 1, 0, 0], [0, 0, 2, 1, 0, 0, 2, 0, 0, 0], [0, 0, 2, 2, 0, 0, 2, 2, 0, 0], [0, 0, 1, 2, 0, 0, 1, 0, 0, 0], [0, 0, 1, 1, 0, 0, 1, 1, 0, 0], [0, 0, 2, 0, 2, 0, 2, 0, 0, 0], [0, 0, 2, 2, 2, 2, 2, 2, 0, 0]],
  [[0, 0, 2, 0, 2, 0, 2, 0, 0, 0], [0, 0, 2, 2, 2, 2, 2, 2, 2, 0], [1, 0, 0, 0, 1, 0, 0, 0, 1, 0], [1, 1, 0, 0, 1, 1, 0, 0, 1, 1], [1, 0, 2, 0, 1, 1, 2, 0, 1, 0], [1, 1, 2, 2, 1, 1, 2, 2, 1, 1], [1, 0, 0, 2, 1, 1, 0, 0, 1, 0], [1, 1, 0, 0, 1, 1, 0, 0, 1, 1], [0, 0, 2, 0, 2, 0, 2, 0, 0, 0], [0, 0, 2, 2, 2, 2, 2, 2, 0, 0]],
  [[0, 0, 2, 0, 2, 0, 2, 0, 0, 0], [0, 0, 2, 2, 2, 2, 2, 2, 2, 0], [2, 0, 0, 0, 1, 0, 1, 0, 2, 0], [2, 2, 0, 0, 1, 1, 1, 1, 2, 2], [2, 0, 1, 0, 2, 1, 0, 0, 2, 0], [2, 2, 1, 1, 2, 2, 0, 0, 2, 2], [2, 0, 0, 1, 0, 2, 1, 0, 2, 0], [2, 2, 0, 0, 0, 0, 1, 1, 2, 2], [0, 0, 2, 0, 2, 0, 2, 0, 0, 0], [0, 0, 2, 2, 2, 2, 2, 2, 0, 0]]]

def ext (a b : Fin 3) (x y : Nat) : Fin 3 := ((extT.getD (3*a.val+b.val) []).getD x []).getD y 0

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem absL : ∀ z12 : Fin 3,
    ∀ z9 : Fin 3,
    ∀ z0 : Fin 3,
    z9 ≠ z0 →
    z12 ≠ z0 →
    ∀ z1 : Fin 3,
    z0 ≠ z1 →
    z12 ≠ z1 →
    ∀ z3 : Fin 3,
    z0 ≠ z3 →
    z9 ≠ z3 →
    ∀ z4 : Fin 3,
    z0 ≠ z4 →
    z3 ≠ z4 →
    ∀ z2 : Fin 3,
    z12 ≠ z2 →
    ∀ z5 : Fin 3,
    z1 ≠ z5 →
    z2 ≠ z5 →
    z4 ≠ z5 →
    ∀ z6 : Fin 3,
    z3 ≠ z6 →
    z9 ≠ z6 →
    ∀ z7 : Fin 3,
    z3 ≠ z7 →
    ∀ z8 : Fin 3,
    z4 ≠ z8 →
    z5 ≠ z8 →
    z7 ≠ z8 →
    ∀ z10 : Fin 3,
    z6 ≠ z10 →
    z7 ≠ z10 →
    z8 ≠ z10 →
    ∀ z11 : Fin 3,
    z2 ≠ z11 →
    z5 ≠ z11 →
    z8 ≠ z11 →
    z11 = z9 ∧ z12 = z10 := by
  decide

theorem gad (g : Nat → Nat → Fin 3)
    (hH : ∀ x, x < 9 → ∀ y, y < 10 → rel (labH x y) (g x y) (g (x+1) y))
    (hV : ∀ x, x < 10 → ∀ y, y < 9 → rel (labV x y) (g x y) (g x (y+1))) :
    g 0 4 = g 9 4 ∧ g 5 0 = g 5 9 ∧ g 1 8 = g 0 4 ∧ g 2 8 = g 5 9 := by
  have r2_2 : g 2 2 = g 2 2 := rfl
  have r3_2 : g 3 2 = g 2 2 := ((hH 2 (by decide) 2 (by decide)).1 (by decide)).symm.trans r2_2
  have r3_3 : g 3 3 = g 2 2 := ((hV 3 (by decide) 2 (by decide)).1 (by decide)).symm.trans r3_2
  have r4_3 : g 4 3 = g 2 2 := ((hH 3 (by decide) 3 (by decide)).1 (by decide)).symm.trans r3_3
  have r2_4 : g 2 4 = g 2 4 := rfl
  have r3_4 : g 3 4 = g 2 4 := ((hH 2 (by decide) 4 (by decide)).1 (by decide)).symm.trans r2_4
  have r3_5 : g 3 5 = g 2 4 := ((hV 3 (by decide) 4 (by decide)).1 (by decide)).symm.trans r3_4
  have r4_5 : g 4 5 = g 2 4 := ((hH 3 (by decide) 5 (by decide)).1 (by decide)).symm.trans r3_5
  have r2_6 : g 2 6 = g 2 6 := rfl
  have r3_6 : g 3 6 = g 2 6 := ((hH 2 (by decide) 6 (by decide)).1 (by decide)).symm.trans r2_6
  have r3_7 : g 3 7 = g 2 6 := ((hV 3 (by decide) 6 (by decide)).1 (by decide)).symm.trans r3_6
  have r4_2 : g 4 2 = g 4 2 := rfl
  have r5_2 : g 5 2 = g 4 2 := ((hH 4 (by decide) 2 (by decide)).1 (by decide)).symm.trans r4_2
  have r5_3 : g 5 3 = g 4 2 := ((hV 5 (by decide) 2 (by decide)).1 (by decide)).symm.trans r5_2
  have r6_3 : g 6 3 = g 4 2 := ((hH 5 (by decide) 3 (by decide)).1 (by decide)).symm.trans r5_3
  have r4_4 : g 4 4 = g 4 4 := rfl
  have r5_4 : g 5 4 = g 4 4 := ((hH 4 (by decide) 4 (by decide)).1 (by decide)).symm.trans r4_4
  have r5_5 : g 5 5 = g 4 4 := ((hV 5 (by decide) 4 (by decide)).1 (by decide)).symm.trans r5_4
  have r6_5 : g 6 5 = g 4 4 := ((hH 5 (by decide) 5 (by decide)).1 (by decide)).symm.trans r5_5
  have r4_6 : g 4 6 = g 4 6 := rfl
  have r5_6 : g 5 6 = g 4 6 := ((hH 4 (by decide) 6 (by decide)).1 (by decide)).symm.trans r4_6
  have r5_7 : g 5 7 = g 4 6 := ((hV 5 (by decide) 6 (by decide)).1 (by decide)).symm.trans r5_6
  have r6_2 : g 6 2 = g 6 2 := rfl
  have r7_2 : g 7 2 = g 6 2 := ((hH 6 (by decide) 2 (by decide)).1 (by decide)).symm.trans r6_2
  have r7_3 : g 7 3 = g 6 2 := ((hV 7 (by decide) 2 (by decide)).1 (by decide)).symm.trans r7_2
  have r6_4 : g 6 4 = g 6 4 := rfl
  have r7_4 : g 7 4 = g 6 4 := ((hH 6 (by decide) 4 (by decide)).1 (by decide)).symm.trans r6_4
  have r7_5 : g 7 5 = g 6 4 := ((hV 7 (by decide) 4 (by decide)).1 (by decide)).symm.trans r7_4
  have r6_6 : g 6 6 = g 6 6 := rfl
  have r7_6 : g 7 6 = g 6 6 := ((hH 6 (by decide) 6 (by decide)).1 (by decide)).symm.trans r6_6
  have r7_7 : g 7 7 = g 6 6 := ((hV 7 (by decide) 6 (by decide)).1 (by decide)).symm.trans r7_6
  have r5_0 : g 5 0 = g 5 0 := rfl
  have r6_0 : g 6 0 = g 5 0 := ((hH 5 (by decide) 0 (by decide)).1 (by decide)).symm.trans r5_0
  have r4_0 : g 4 0 = g 5 0 := ((hH 4 (by decide) 0 (by decide)).1 (by decide)).trans r5_0
  have r5_1 : g 5 1 = g 5 0 := ((hV 5 (by decide) 0 (by decide)).1 (by decide)).symm.trans r5_0
  have r7_0 : g 7 0 = g 5 0 := ((hH 6 (by decide) 0 (by decide)).1 (by decide)).symm.trans r6_0
  have r3_0 : g 3 0 = g 5 0 := ((hH 3 (by decide) 0 (by decide)).1 (by decide)).trans r4_0
  have r7_1 : g 7 1 = g 5 0 := ((hV 7 (by decide) 0 (by decide)).1 (by decide)).symm.trans r7_0
  have r2_0 : g 2 0 = g 5 0 := ((hH 2 (by decide) 0 (by decide)).1 (by decide)).trans r3_0
  have r3_1 : g 3 1 = g 5 0 := ((hV 3 (by decide) 0 (by decide)).1 (by decide)).symm.trans r3_0
  have r9_4 : g 9 4 = g 9 4 := rfl
  have r8_4 : g 8 4 = g 9 4 := ((hH 8 (by decide) 4 (by decide)).1 (by decide)).trans r9_4
  have r9_5 : g 9 5 = g 9 4 := ((hV 9 (by decide) 4 (by decide)).1 (by decide)).symm.trans r9_4
  have r9_3 : g 9 3 = g 9 4 := ((hV 9 (by decide) 3 (by decide)).1 (by decide)).trans r9_4
  have r9_6 : g 9 6 = g 9 4 := ((hV 9 (by decide) 5 (by decide)).1 (by decide)).symm.trans r9_5
  have r9_2 : g 9 2 = g 9 4 := ((hV 9 (by decide) 2 (by decide)).1 (by decide)).trans r9_3
  have r8_6 : g 8 6 = g 9 4 := ((hH 8 (by decide) 6 (by decide)).1 (by decide)).trans r9_6
  have r9_7 : g 9 7 = g 9 4 := ((hV 9 (by decide) 6 (by decide)).1 (by decide)).symm.trans r9_6
  have r8_2 : g 8 2 = g 9 4 := ((hH 8 (by decide) 2 (by decide)).1 (by decide)).trans r9_2
  have r5_9 : g 5 9 = g 5 9 := rfl
  have r5_8 : g 5 8 = g 5 9 := ((hV 5 (by decide) 8 (by decide)).1 (by decide)).trans r5_9
  have r6_8 : g 6 8 = g 5 9 := ((hH 5 (by decide) 8 (by decide)).1 (by decide)).symm.trans r5_8
  have r4_8 : g 4 8 = g 5 9 := ((hH 4 (by decide) 8 (by decide)).1 (by decide)).trans r5_8
  have r7_8 : g 7 8 = g 5 9 := ((hH 6 (by decide) 8 (by decide)).1 (by decide)).symm.trans r6_8
  have r3_8 : g 3 8 = g 5 9 := ((hH 3 (by decide) 8 (by decide)).1 (by decide)).trans r4_8
  have r7_9 : g 7 9 = g 5 9 := ((hV 7 (by decide) 8 (by decide)).1 (by decide)).symm.trans r7_8
  have r2_8 : g 2 8 = g 5 9 := ((hH 2 (by decide) 8 (by decide)).1 (by decide)).trans r3_8
  have r3_9 : g 3 9 = g 5 9 := ((hV 3 (by decide) 8 (by decide)).1 (by decide)).symm.trans r3_8
  have r0_4 : g 0 4 = g 0 4 := rfl
  have r1_4 : g 1 4 = g 0 4 := ((hH 0 (by decide) 4 (by decide)).1 (by decide)).symm.trans r0_4
  have r1_5 : g 1 5 = g 0 4 := ((hV 1 (by decide) 4 (by decide)).1 (by decide)).symm.trans r1_4
  have r1_3 : g 1 3 = g 0 4 := ((hV 1 (by decide) 3 (by decide)).1 (by decide)).trans r1_4
  have r1_6 : g 1 6 = g 0 4 := ((hV 1 (by decide) 5 (by decide)).1 (by decide)).symm.trans r1_5
  have r1_2 : g 1 2 = g 0 4 := ((hV 1 (by decide) 2 (by decide)).1 (by decide)).trans r1_3
  have r0_6 : g 0 6 = g 0 4 := ((hH 0 (by decide) 6 (by decide)).1 (by decide)).trans r1_6
  have r1_7 : g 1 7 = g 0 4 := ((hV 1 (by decide) 6 (by decide)).1 (by decide)).symm.trans r1_6
  have r0_2 : g 0 2 = g 0 4 := ((hH 0 (by decide) 2 (by decide)).1 (by decide)).trans r1_2
  have r1_8 : g 1 8 = g 0 4 := ((hV 1 (by decide) 7 (by decide)).1 (by decide)).symm.trans r1_7
  have n0_3 : g 2 2 ≠ g 4 2 := fun h => ((hH 3 (by decide) 2 (by decide)).2 (by decide)) (r3_2.trans (h.trans r4_2.symm))
  have n0_1 : g 2 2 ≠ g 2 4 := fun h => ((hV 3 (by decide) 3 (by decide)).2 (by decide)) (r3_3.trans (h.trans r3_4.symm))
  have n0_4 : g 2 2 ≠ g 4 4 := fun h => ((hV 4 (by decide) 3 (by decide)).2 (by decide)) (r4_3.trans (h.trans r4_4.symm))
  have n1_5 : g 2 4 ≠ g 4 6 := fun h => ((hV 4 (by decide) 5 (by decide)).2 (by decide)) (r4_5.trans (h.trans r4_6.symm))
  have n2_5 : g 2 6 ≠ g 4 6 := fun h => ((hH 3 (by decide) 6 (by decide)).2 (by decide)) (r3_6.trans (h.trans r4_6.symm))
  have n3_6 : g 4 2 ≠ g 6 2 := fun h => ((hH 5 (by decide) 2 (by decide)).2 (by decide)) (r5_2.trans (h.trans r6_2.symm))
  have n3_4 : g 4 2 ≠ g 4 4 := fun h => ((hV 5 (by decide) 3 (by decide)).2 (by decide)) (r5_3.trans (h.trans r5_4.symm))
  have n3_7 : g 4 2 ≠ g 6 4 := fun h => ((hV 6 (by decide) 3 (by decide)).2 (by decide)) (r6_3.trans (h.trans r6_4.symm))
  have n4_5 : g 4 4 ≠ g 4 6 := fun h => ((hV 5 (by decide) 5 (by decide)).2 (by decide)) (r5_5.trans (h.trans r5_6.symm))
  have n4_8 : g 4 4 ≠ g 6 6 := fun h => ((hV 6 (by decide) 5 (by decide)).2 (by decide)) (r6_5.trans (h.trans r6_6.symm))
  have n5_8 : g 4 6 ≠ g 6 6 := fun h => ((hH 5 (by decide) 6 (by decide)).2 (by decide)) (r5_6.trans (h.trans r6_6.symm))
  have n7_8 : g 6 4 ≠ g 6 6 := fun h => ((hV 7 (by decide) 5 (by decide)).2 (by decide)) (r7_5.trans (h.trans r7_6.symm))
  have n9_0 : g 5 0 ≠ g 2 2 := fun h => ((hV 3 (by decide) 1 (by decide)).2 (by decide)) (r3_1.trans (h.trans r3_2.symm))
  have n9_3 : g 5 0 ≠ g 4 2 := fun h => ((hV 5 (by decide) 1 (by decide)).2 (by decide)) (r5_1.trans (h.trans r5_2.symm))
  have n9_6 : g 5 0 ≠ g 6 2 := fun h => ((hV 7 (by decide) 1 (by decide)).2 (by decide)) (r7_1.trans (h.trans r7_2.symm))
  have n6_10 : g 6 2 ≠ g 9 4 := fun h => ((hH 7 (by decide) 2 (by decide)).2 (by decide)) (r7_2.trans (h.trans r8_2.symm))
  have n7_10 : g 6 4 ≠ g 9 4 := fun h => ((hH 7 (by decide) 4 (by decide)).2 (by decide)) (r7_4.trans (h.trans r8_4.symm))
  have n8_10 : g 6 6 ≠ g 9 4 := fun h => ((hH 7 (by decide) 6 (by decide)).2 (by decide)) (r7_6.trans (h.trans r8_6.symm))
  have n2_11 : g 2 6 ≠ g 5 9 := fun h => ((hV 3 (by decide) 7 (by decide)).2 (by decide)) (r3_7.trans (h.trans r3_8.symm))
  have n5_11 : g 4 6 ≠ g 5 9 := fun h => ((hV 5 (by decide) 7 (by decide)).2 (by decide)) (r5_7.trans (h.trans r5_8.symm))
  have n8_11 : g 6 6 ≠ g 5 9 := fun h => ((hV 7 (by decide) 7 (by decide)).2 (by decide)) (r7_7.trans (h.trans r7_8.symm))
  have n12_0 : g 0 4 ≠ g 2 2 := fun h => ((hH 1 (by decide) 2 (by decide)).2 (by decide)) (r1_2.trans (h.trans r2_2.symm))
  have n12_1 : g 0 4 ≠ g 2 4 := fun h => ((hH 1 (by decide) 4 (by decide)).2 (by decide)) (r1_4.trans (h.trans r2_4.symm))
  have n12_2 : g 0 4 ≠ g 2 6 := fun h => ((hH 1 (by decide) 6 (by decide)).2 (by decide)) (r1_6.trans (h.trans r2_6.symm))
  have key := absL (g 0 4) (g 5 0) (g 2 2) n9_0 n12_0 (g 2 4) n0_1 n12_1 (g 4 2) n0_3 n9_3 (g 4 4) n0_4 n3_4 (g 2 6) n12_2 (g 4 6) n1_5 n2_5 n4_5 (g 6 2) n3_6 n9_6 (g 6 4) n3_7 (g 6 6) n4_8 n5_8 n7_8 (g 9 4) n6_10 n7_10 n8_10 (g 5 9) n2_11 n5_11 n8_11
  exact ⟨key.2, key.1.symm, r1_8, r2_8⟩

set_option maxRecDepth 100000 in
theorem extH : ∀ a b : Fin 3, ∀ x, x < 9 → ∀ y, y < 10 →
    rel (labH x y) (ext a b x y) (ext a b (x+1) y) := by decide

set_option maxRecDepth 100000 in
theorem extV : ∀ a b : Fin 3, ∀ x, x < 10 → ∀ y, y < 9 →
    rel (labV x y) (ext a b x y) (ext a b x (y+1)) := by decide

set_option maxRecDepth 100000 in
theorem extP : ∀ a b : Fin 3, ext a b 0 4 = a ∧ ext a b 9 4 = a ∧ ext a b 5 0 = b ∧
    ext a b 5 9 = b ∧ ext a b 1 8 = a ∧ ext a b 2 8 = b := by decide

set_option maxRecDepth 100000 in
theorem labH3 : ∀ x, x < 10 → ∀ y, y < 10 → labH x y = 3 → x = 1 ∧ y = 8 := by decide

set_option maxRecDepth 100000 in
theorem labHle : ∀ x, x < 10 → ∀ y, y < 10 → labH x y ≤ 3 := by decide

set_option maxRecDepth 100000 in
theorem labVle : ∀ x, x < 10 → ∀ y, y < 10 → labV x y ≤ 2 := by decide

theorem labH18 : labH 1 8 = 3 := by decide

def cH (x y : Nat) : Nat := if x % 10 = 9 then (if y % 10 = 4 then 1 else 0) else labH (x % 10) (y % 10)

def cV (x y : Nat) : Nat := if y % 10 = 9 then (if x % 10 = 5 then 1 else 0) else labV (x % 10) (y % 10)

def code (x y : Nat) : Bool → Nat
  | true => cV x y
  | false => cH x y

def Bf (x y : Nat) (d : Bool) : Bool := decide (code x y d ≠ 2)

def Df (x y : Nat) (d : Bool) : Bool :=
  decide (code x y d = 0 ∨ code x y d = 2 ∨ (code x y d = 3 ∧ y / 10 ≠ x / 10))

theorem cV_le (x y : Nat) : cV x y ≤ 2 := by
  unfold cV
  by_cases h9 : y % 10 = 9
  · rw [if_pos h9]
    by_cases h5 : x % 10 = 5
    · rw [if_pos h5]
      omega
    · rw [if_neg h5]
      omega
  · rw [if_neg h9]
    exact labVle _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num))

theorem cH3 (x y : Nat) (h : cH x y = 3) : x % 10 = 1 ∧ y % 10 = 8 := by
  unfold cH at h
  by_cases h9 : x % 10 = 9
  · rw [if_pos h9] at h
    by_cases h4 : y % 10 = 4
    · rw [if_pos h4] at h
      omega
    · rw [if_neg h4] at h
      omega
  · rw [if_neg h9] at h
    exact labH3 _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num)) h

theorem codeStar (a b : Nat) : code (10*a+1) (10*b+8) false = 3 := by
  show cH _ _ = 3
  unfold cH
  rw [if_neg (show ¬ ((10*a+1) % 10 = 9) by omega), show (10*a+1) % 10 = 1 by omega,
    show (10*b+8) % 10 = 8 by omega, labH18]

theorem cHinter (a b : Nat) : cH (10*a+9) (10*b+4) = 1 := by
  unfold cH
  rw [if_pos (show (10*a+9) % 10 = 9 by omega), if_pos (show (10*b+4) % 10 = 4 by omega)]

theorem cVinter (a b : Nat) : cV (10*a+5) (10*b+9) = 1 := by
  unfold cV
  rw [if_pos (show (10*b+9) % 10 = 9 by omega), if_pos (show (10*a+5) % 10 = 5 by omega)]

def tag (n : Nat) (e : (Fin (32*n+1) × Fin (32*n+1)) × Bool) : Option (Fin n × Fin n) :=
  if h : code e.1.1.val e.1.2.val e.2 = 3 ∧ e.1.2.val / 10 < e.1.1.val / 10 ∧ e.1.1.val / 10 < n then
    some (⟨e.1.2.val / 10, by have h1 := e.1.1.isLt; have h2 := h.2.1; have h3 := h.2.2; omega⟩,
      ⟨e.1.1.val / 10, by have h1 := e.1.1.isLt; have h2 := h.2.1; have h3 := h.2.2; omega⟩)
  else none

theorem tag_none (n : Nat) (e : (Fin (32*n+1) × Fin (32*n+1)) × Bool)
    (hne : code e.1.1.val e.1.2.val e.2 ≠ 3) : tag n e = none := by
  have hn : ¬ (code e.1.1.val e.1.2.val e.2 = 3 ∧ e.1.2.val / 10 < e.1.1.val / 10 ∧ e.1.1.val / 10 < n) := fun hh => hne hh.1
  unfold tag
  rw [dif_neg hn]

theorem tag_none' (n : Nat) (e : (Fin (32*n+1) × Fin (32*n+1)) × Bool)
    (hne : ¬ (e.1.2.val / 10 < e.1.1.val / 10)) : tag n e = none := by
  have hn : ¬ (code e.1.1.val e.1.2.val e.2 = 3 ∧ e.1.2.val / 10 < e.1.1.val / 10 ∧ e.1.1.val / 10 < n) := fun hh => hne hh.2.1
  unfold tag
  rw [dif_neg hn]

theorem tag_pos (n : Nat) (e : (Fin (32*n+1) × Fin (32*n+1)) × Bool) (u v : Fin n)
    (hc : code e.1.1.val e.1.2.val e.2 = 3 ∧ e.1.2.val / 10 < e.1.1.val / 10)
    (hu : e.1.2.val / 10 = u.val) (hv : e.1.1.val / 10 = v.val) : tag n e = some (u,v) := by
  unfold tag
  rw [dif_pos ⟨hc.1, hc.2, by rw [hv]; exact v.isLt⟩]
  congr 1
  exact Prod.ext (Fin.ext hu) (Fin.ext hv)

theorem tag_some {n : Nat} {e : (Fin (32*n+1) × Fin (32*n+1)) × Bool} {u v : Fin n}
    (h : tag n e = some (u,v)) : e.2 = false ∧ e.1.1.val % 10 = 1 ∧ e.1.2.val % 10 = 8 ∧
      e.1.2.val / 10 = u.val ∧ e.1.1.val / 10 = v.val ∧ e.1.2.val / 10 < e.1.1.val / 10 := by
  by_cases hc : code e.1.1.val e.1.2.val e.2 = 3 ∧ e.1.2.val / 10 < e.1.1.val / 10 ∧ e.1.1.val / 10 < n
  · have hd : e.2 = false := by
      cases hb : e.2
      · rfl
      · exfalso
        have h3 := hc.1
        rw [hb] at h3
        have h4 : cV e.1.1.val e.1.2.val = 3 := h3
        have := cV_le e.1.1.val e.1.2.val
        omega
    have hc1 := hc.1
    rw [hd] at hc1
    have hc2 : cH e.1.1.val e.1.2.val = 3 := hc1
    obtain ⟨hx, hy⟩ := cH3 _ _ hc2
    unfold tag at h
    rw [dif_pos hc] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    refine ⟨hd, hx, hy, ?_, ?_, hc.2.1⟩
    · rw [← h1]
    · rw [← h2]
  · unfold tag at h
    rw [dif_neg hc] at h
    cases h

theorem tag_at (n : Nat) (u v : Fin n) (huv : u < v) (h1 : 10*v.val+1 < 32*n+1)
    (h2 : 10*u.val+8 < 32*n+1) :
    tag n ((⟨10*v.val+1, h1⟩, ⟨10*u.val+8, h2⟩), false) = some (u,v) := by
  have huv' : u.val < v.val := huv
  have hc : code (10*v.val+1) (10*u.val+8) false = 3 := codeStar _ _
  exact tag_pos n ((⟨10*v.val+1, h1⟩, ⟨10*u.val+8, h2⟩), false) u v
    ⟨hc, show (10*u.val+8)/10 < (10*v.val+1)/10 by omega⟩
    (show (10*u.val+8)/10 = u.val by omega) (show (10*v.val+1)/10 = v.val by omega)

theorem tag_spec (n : Nat) : ∀ e : (Fin (32*n+1) × Fin (32*n+1)) × Bool, ∀ u v : Fin n,
    tag n e = some (u,v) → (if e.2 then e.1.2.val < 32*n else e.1.1.val < 32*n) ∧ u < v ∧
      Df e.1.1.val e.1.2.val e.2 = true := by
  intro e u v h
  obtain ⟨hd, hx, hy, hu, hv, hlt⟩ := tag_some h
  have hb := e.1.1.isLt
  have hc : code e.1.1.val e.1.2.val e.2 = 3 := by
    rw [hd]
    show cH _ _ = 3
    unfold cH
    rw [if_neg (show ¬ (e.1.1.val % 10 = 9) by omega), hx, hy, labH18]
  refine ⟨?_, ?_, ?_⟩
  · rw [hd, if_neg (show ¬ (false = true) by decide)]
    omega
  · rw [Fin.lt_iff_val_lt_val]
    omega
  · unfold Df
    rw [hc, decide_eq_true_eq]
    omega

theorem tag_unique (n : Nat) : ∀ u v : Fin n, u < v →
    ∃! e : (Fin (32*n+1) × Fin (32*n+1)) × Bool, tag n e = some (u,v) := by
  intro u v huv
  have hu := u.isLt
  have hv := v.isLt
  have huv' : u.val < v.val := huv
  refine ⟨((⟨10*v.val+1, by omega⟩, ⟨10*u.val+8, by omega⟩), false), tag_at n u v huv _ _, ?_⟩
  intro e he
  obtain ⟨hd, hx, hy, hu', hv', _⟩ := tag_some he
  exact Prod.ext (Prod.ext (Fin.ext (show e.1.1.val = 10*v.val+1 by omega))
    (Fin.ext (show e.1.2.val = 10*u.val+8 by omega))) hd

theorem relOf (k x y : Nat) (p q : Fin 3) (hk : k ≠ 3)
    (h : (decide (k ≠ 2) = true ∧ p = q) ∨
      (decide (k = 0 ∨ k = 2 ∨ (k = 3 ∧ y / 10 ≠ x / 10)) = true ∧ p ≠ q)) : rel k p q := by
  refine ⟨fun h1 => ?_, fun h2 => ?_⟩
  · subst h1
    rcases h with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · simp at h
  · subst h2
    rcases h with ⟨h, _⟩ | ⟨_, h⟩
    · simp at h
    · exact h

theorem fin2 (k x y : Nat) (p q : Fin 3) (hk : k ≤ 2) (hr : rel k p q) :
    (decide (k ≠ 2) = true ∧ p = q) ∨
      (decide (k = 0 ∨ k = 2 ∨ (k = 3 ∧ y / 10 ≠ x / 10)) = true ∧ p ≠ q) := by
  by_cases hpq : p = q
  · by_cases h2 : k = 2
    · exact absurd hpq (hr.2 h2)
    · left
      exact ⟨by simp [h2], hpq⟩
  · by_cases h1 : k = 1
    · exact absurd (hr.1 h1) hpq
    · right
      refine ⟨?_, hpq⟩
      rw [decide_eq_true_eq]
      omega

def cN {n : Nat} (c : Fin (32*n+1) × Fin (32*n+1) → Fin 3) (x y : Nat) : Fin 3 :=
  if h : x < 32*n+1 ∧ y < 32*n+1 then c (⟨x, h.1⟩, ⟨y, h.2⟩) else 0

theorem cN_eq {n : Nat} (c : Fin (32*n+1) × Fin (32*n+1) → Fin 3)
    (p : Fin (32*n+1) × Fin (32*n+1)) : cN c p.1.val p.2.val = c p := by
  unfold cN
  exact dif_pos ⟨p.1.isLt, p.2.isLt⟩

def Good (n : Nat) (release : Fin n → Fin n → Bool) (c : Fin (32*n+1) × Fin (32*n+1) → Fin 3) : Prop :=
  ∀ e : (Fin (32*n+1) × Fin (32*n+1)) × Bool,
    (if e.2 then e.1.2.val < 32*n else e.1.1.val < 32*n) → ∀ v : Fin (32*n+1) × Fin (32*n+1),
    (if e.2 then v.1 = e.1.1 ∧ v.2.val = e.1.2.val+1 else v.1.val = e.1.1.val+1 ∧ v.2 = e.1.2) →
    ((tag n e).elim (Bf e.1.1.val e.1.2.val e.2) (fun p => release p.1 p.2) = true ∧ c e.1 = c v) ∨
    (Df e.1.1.val e.1.2.val e.2 = true ∧ c e.1 ≠ c v)

theorem horRel {n : Nat} {release : Fin n → Fin n → Bool} {c : Fin (32*n+1) × Fin (32*n+1) → Fin 3}
    (hc : Good n release c) (x y : Nat) (hx : x < 32*n) (hy : y < 32*n+1) (h3 : cH x y ≠ 3) :
    rel (cH x y) (cN c x y) (cN c (x+1) y) := by
  have h := hc ((⟨x, by omega⟩, ⟨y, hy⟩), false) hx (⟨x+1, by omega⟩, ⟨y, hy⟩) ⟨rfl, rfl⟩
  rw [tag_none n ((⟨x, by omega⟩, ⟨y, hy⟩), false) h3] at h
  have e1 : cN c x y = c (⟨x, by omega⟩, ⟨y, hy⟩) := cN_eq c (⟨x, by omega⟩, ⟨y, hy⟩)
  have e2 : cN c (x+1) y = c (⟨x+1, by omega⟩, ⟨y, hy⟩) := cN_eq c (⟨x+1, by omega⟩, ⟨y, hy⟩)
  rw [e1, e2]
  exact relOf (cH x y) x y _ _ h3 h

theorem verRel {n : Nat} {release : Fin n → Fin n → Bool} {c : Fin (32*n+1) × Fin (32*n+1) → Fin 3}
    (hc : Good n release c) (x y : Nat) (hx : x < 32*n+1) (hy : y < 32*n) :
    rel (cV x y) (cN c x y) (cN c x (y+1)) := by
  have h3 : cV x y ≠ 3 := by have := cV_le x y; omega
  have h := hc ((⟨x, hx⟩, ⟨y, by omega⟩), true) hy (⟨x, hx⟩, ⟨y+1, by omega⟩) ⟨rfl, rfl⟩
  rw [tag_none n ((⟨x, hx⟩, ⟨y, by omega⟩), true) h3] at h
  have e1 : cN c x y = c (⟨x, hx⟩, ⟨y, by omega⟩) := cN_eq c (⟨x, hx⟩, ⟨y, by omega⟩)
  have e2 : cN c x (y+1) = c (⟨x, hx⟩, ⟨y+1, by omega⟩) := cN_eq c (⟨x, hx⟩, ⟨y+1, by omega⟩)
  rw [e1, e2]
  exact relOf (cV x y) x y _ _ h3 h

theorem starDiag {n : Nat} {release : Fin n → Fin n → Bool} {c : Fin (32*n+1) × Fin (32*n+1) → Fin 3}
    (hc : Good n release c) (t : Nat) (ht : t < n) :
    cN c (10*t+1) (10*t+8) = cN c (10*t+2) (10*t+8) := by
  have hx : 10*t+1 < 32*n := by omega
  have hy : 10*t+8 < 32*n+1 := by omega
  have h := hc ((⟨10*t+1, by omega⟩, ⟨10*t+8, hy⟩), false) hx (⟨10*t+1+1, by omega⟩, ⟨10*t+8, hy⟩) ⟨rfl, rfl⟩
  rw [tag_none' n ((⟨10*t+1, by omega⟩, ⟨10*t+8, hy⟩), false)
    (show ¬ ((10*t+8) / 10 < (10*t+1) / 10) by omega)] at h
  have e1 : cN c (10*t+1) (10*t+8) = c (⟨10*t+1, by omega⟩, ⟨10*t+8, hy⟩) := cN_eq c (⟨10*t+1, by omega⟩, ⟨10*t+8, hy⟩)
  have e2 : cN c (10*t+1+1) (10*t+8) = c (⟨10*t+1+1, by omega⟩, ⟨10*t+8, hy⟩) := cN_eq c (⟨10*t+1+1, by omega⟩, ⟨10*t+8, hy⟩)
  rw [show 10*t+2 = 10*t+1+1 by omega, e1, e2]
  rcases h with ⟨_, h⟩ | ⟨h, _⟩
  · exact h
  · exfalso
    have h' : Df (10*t+1) (10*t+8) false = true := h
    unfold Df at h'
    rw [codeStar, decide_eq_true_eq] at h'
    omega

theorem starUp {n : Nat} {release : Fin n → Fin n → Bool} {c : Fin (32*n+1) × Fin (32*n+1) → Fin 3}
    (hc : Good n release c) (u v : Fin n) (huv : u < v) :
    release u v = true ∨ cN c (10*v.val+1) (10*u.val+8) ≠ cN c (10*v.val+2) (10*u.val+8) := by
  have hu := u.isLt
  have hv := v.isLt
  have huv' : u.val < v.val := huv
  have hx : 10*v.val+1 < 32*n := by omega
  have hy : 10*u.val+8 < 32*n+1 := by omega
  have h := hc ((⟨10*v.val+1, by omega⟩, ⟨10*u.val+8, hy⟩), false) hx
    (⟨10*v.val+1+1, by omega⟩, ⟨10*u.val+8, hy⟩) ⟨rfl, rfl⟩
  rw [tag_at n u v huv (by omega) hy] at h
  have e1 : cN c (10*v.val+1) (10*u.val+8) = c (⟨10*v.val+1, by omega⟩, ⟨10*u.val+8, hy⟩) := cN_eq c (⟨10*v.val+1, by omega⟩, ⟨10*u.val+8, hy⟩)
  have e2 : cN c (10*v.val+1+1) (10*u.val+8) = c (⟨10*v.val+1+1, by omega⟩, ⟨10*u.val+8, hy⟩) := cN_eq c (⟨10*v.val+1+1, by omega⟩, ⟨10*u.val+8, hy⟩)
  rw [show 10*v.val+2 = 10*v.val+1+1 by omega, e1, e2]
  rcases h with ⟨h, _⟩ | ⟨_, h⟩
  · left
    exact h
  · right
    exact h

theorem tileF {n : Nat} {release : Fin n → Fin n → Bool} {c : Fin (32*n+1) × Fin (32*n+1) → Fin 3}
    (hc : Good n release c) (tx ty : Nat) (htx : tx < n) (hty : ty < n) :
    cN c (10*tx+0) (10*ty+4) = cN c (10*tx+9) (10*ty+4) ∧
    cN c (10*tx+5) (10*ty+0) = cN c (10*tx+5) (10*ty+9) ∧
    cN c (10*tx+1) (10*ty+8) = cN c (10*tx+0) (10*ty+4) ∧
    cN c (10*tx+2) (10*ty+8) = cN c (10*tx+5) (10*ty+9) := by
  apply gad (fun lx ly => cN c (10*tx+lx) (10*ty+ly))
  · intro lx hlx ly hly
    show rel (labH lx ly) (cN c (10*tx+lx) (10*ty+ly)) (cN c (10*tx+lx+1) (10*ty+ly))
    by_cases h3 : labH lx ly = 3
    · rw [h3]
      exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · have hcH : cH (10*tx+lx) (10*ty+ly) = labH lx ly := by
        unfold cH
        rw [if_neg (show ¬ ((10*tx+lx) % 10 = 9) by omega), show (10*tx+lx) % 10 = lx by omega,
          show (10*ty+ly) % 10 = ly by omega]
      have := horRel hc (10*tx+lx) (10*ty+ly) (by omega) (by omega) (by rw [hcH]; exact h3)
      rw [hcH] at this
      exact this
  · intro lx hlx ly hly
    show rel (labV lx ly) (cN c (10*tx+lx) (10*ty+ly)) (cN c (10*tx+lx) (10*ty+ly+1))
    have hcV : cV (10*tx+lx) (10*ty+ly) = labV lx ly := by
      unfold cV
      rw [if_neg (show ¬ ((10*ty+ly) % 10 = 9) by omega), show (10*tx+lx) % 10 = lx by omega,
        show (10*ty+ly) % 10 = ly by omega]
    have := verRel hc (10*tx+lx) (10*ty+ly) (by omega) (by omega)
    rw [hcV] at this
    exact this

theorem rowW {n : Nat} {release : Fin n → Fin n → Bool} {c : Fin (32*n+1) × Fin (32*n+1) → Fin 3}
    (hc : Good n release c) (ty : Nat) (hty : ty < n) :
    ∀ tx, tx < n → cN c (10*tx+0) (10*ty+4) = cN c (10*0+0) (10*ty+4) := by
  intro tx
  induction tx with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have h1 := (tileF hc k ty (by omega) hty).1
    have h2 : cN c (10*k+9) (10*ty+4) = cN c (10*k+9+1) (10*ty+4) := by
      have := horRel hc (10*k+9) (10*ty+4) (by omega) (by omega) (by rw [cHinter]; decide)
      rw [cHinter] at this
      exact this.1 rfl
    rw [show 10*(k+1)+0 = 10*k+9+1 by omega, ← h2, ← h1]
    exact ih (by omega)

theorem colN {n : Nat} {release : Fin n → Fin n → Bool} {c : Fin (32*n+1) × Fin (32*n+1) → Fin 3}
    (hc : Good n release c) (tx : Nat) (htx : tx < n) :
    ∀ ty, ty < n → cN c (10*tx+5) (10*ty+0) = cN c (10*tx+5) (10*0+0) := by
  intro ty
  induction ty with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have h1 := (tileF hc tx k htx (by omega)).2.1
    have h2 : cN c (10*tx+5) (10*k+9) = cN c (10*tx+5) (10*k+9+1) := by
      have := verRel hc (10*tx+5) (10*k+9) (by omega) (by omega)
      rw [cVinter] at this
      exact this.1 rfl
    rw [show 10*(k+1)+0 = 10*k+9+1 by omega, ← h2, ← h1]
    exact ih (by omega)

def cl (n : Nat) (col : Fin n → Fin 3) (k : Nat) : Fin 3 := if h : k < n then col ⟨k, h⟩ else 0

def E (n : Nat) (col : Fin n → Fin 3) (x y : Nat) : Fin 3 :=
  ext (cl n col (y / 10)) (cl n col (x / 10)) (x % 10) (y % 10)

theorem freeCase (B D : Bool) (p q : Fin 3) (hB : B = true) (hD : D = true) :
    (B = true ∧ p = q) ∨ (D = true ∧ p ≠ q) := by
  by_cases h : p = q
  · exact Or.inl ⟨hB, h⟩
  · exact Or.inr ⟨hD, h⟩

theorem fwdH (n : Nat) (col : Fin n → Fin 3) (release : Fin n → Fin n → Bool)
    (hcol : ∀ u v : Fin n, u < v → release u v = true ∨ col u ≠ col v)
    (x y : Nat) (hx : x < 32*n) (hy : y < 32*n+1) :
    ((tag n ((⟨x, by omega⟩, ⟨y, hy⟩), false)).elim (Bf x y false) (fun p => release p.1 p.2) = true ∧
      E n col x y = E n col (x+1) y) ∨
    (Df x y false = true ∧ E n col x y ≠ E n col (x+1) y) := by
  by_cases h9 : x % 10 = 9
  · have hcode : cH x y = (if y % 10 = 4 then 1 else 0) := by unfold cH; rw [if_pos h9]
    have hq : (x+1)/10 = x/10 + 1 := by omega
    have hr : (x+1) % 10 = 0 := by omega
    by_cases h4 : y % 10 = 4
    · have hc1 : code x y false = 1 := by show cH x y = 1; rw [hcode, if_pos h4]
      rw [tag_none n ((⟨x, by omega⟩, ⟨y, hy⟩), false) (by show code x y false ≠ 3; rw [hc1]; decide)]
      left
      refine ⟨?_, ?_⟩
      · show decide (code x y false ≠ 2) = true
        simp [hc1]
      · unfold E
        rw [hq, hr, h9, h4, (extP _ _).2.1, (extP _ _).1]
    · have hc0 : code x y false = 0 := by show cH x y = 0; rw [hcode, if_neg h4]
      rw [tag_none n ((⟨x, by omega⟩, ⟨y, hy⟩), false) (by show code x y false ≠ 3; rw [hc0]; decide)]
      apply freeCase
      · show decide (code x y false ≠ 2) = true
        simp [hc0]
      · show decide (code x y false = 0 ∨ code x y false = 2 ∨ (code x y false = 3 ∧ y / 10 ≠ x / 10)) = true
        simp [hc0]
  · have hq : (x+1)/10 = x/10 := by omega
    have hr : (x+1) % 10 = x % 10 + 1 := by omega
    have hcode : code x y false = labH (x % 10) (y % 10) := by
      show cH x y = _
      unfold cH
      rw [if_neg h9]
    have hlx : x % 10 < 9 := by omega
    have hly : y % 10 < 10 := Nat.mod_lt _ (by norm_num)
    have hrel := extH (cl n col (y/10)) (cl n col (x/10)) (x % 10) hlx (y % 10) hly
    have hE2 : E n col (x+1) y = ext (cl n col (y/10)) (cl n col (x/10)) (x % 10 + 1) (y % 10) := by
      unfold E
      rw [hq, hr]
    have hE1 : E n col x y = ext (cl n col (y/10)) (cl n col (x/10)) (x % 10) (y % 10) := rfl
    by_cases h3 : labH (x % 10) (y % 10) = 3
    · obtain ⟨hx1, hy8⟩ := labH3 _ (by omega) _ hly h3
      have hc3 : code x y false = 3 := by rw [hcode]; exact h3
      have hD : Df x y false = decide (y / 10 ≠ x / 10) := by
        unfold Df
        rw [hc3]
        simp
      have hB : Bf x y false = true := by
        unfold Bf
        simp [hc3]
      rw [hE1, hE2, hx1, hy8, (extP _ _).2.2.2.2.1, (extP _ _).2.2.2.2.2]
      rcases lt_trichotomy (y/10) (x/10) with hlt | heq | hgt
      · by_cases outside : ¬ x/10 < n
        · have ht : tag n ((⟨x, by omega⟩, ⟨y, hy⟩), false) = none := by
            unfold tag
            exact dif_neg (fun h => outside h.2.2)
          rw [ht]
          apply freeCase _ _ _ _ hB
          rw [hD, decide_eq_true_eq]
          omega
        have hxn : x/10 < n := by omega
        have hyn : y/10 < n := by omega
        have ht : tag n ((⟨x, by omega⟩, ⟨y, hy⟩), false) = some (⟨y/10, hyn⟩, ⟨x/10, hxn⟩) :=
          tag_pos n ((⟨x, by omega⟩, ⟨y, hy⟩), false) ⟨y/10, hyn⟩ ⟨x/10, hxn⟩ ⟨hc3, hlt⟩ rfl rfl
        rw [ht]
        have hcy : cl n col (y/10) = col ⟨y/10, hyn⟩ := by unfold cl; rw [dif_pos hyn]
        have hcx : cl n col (x/10) = col ⟨x/10, hxn⟩ := by unfold cl; rw [dif_pos hxn]
        rw [hcy, hcx, hD]
        have hDt : decide (y / 10 ≠ x / 10) = true := by rw [decide_eq_true_eq]; omega
        rcases hcol ⟨y/10, hyn⟩ ⟨x/10, hxn⟩ hlt with hrel' | hne'
        · exact freeCase _ _ _ _ hrel' hDt
        · exact Or.inr ⟨hDt, hne'⟩
      · rw [tag_none' n ((⟨x, by omega⟩, ⟨y, hy⟩), false) (show ¬ (y / 10 < x / 10) by omega)]
        left
        exact ⟨hB, by rw [heq]⟩
      · rw [tag_none' n ((⟨x, by omega⟩, ⟨y, hy⟩), false) (show ¬ (y / 10 < x / 10) by omega)]
        apply freeCase
        · exact hB
        · rw [hD, decide_eq_true_eq]
          omega
    · have hne : code x y false ≠ 3 := by rw [hcode]; exact h3
      rw [tag_none n ((⟨x, by omega⟩, ⟨y, hy⟩), false) hne, hE1, hE2]
      show (decide (code x y false ≠ 2) = true ∧ _) ∨
        (decide (code x y false = 0 ∨ code x y false = 2 ∨ (code x y false = 3 ∧ y / 10 ≠ x / 10)) = true ∧ _)
      rw [hcode]
      have hl2 : labH (x % 10) (y % 10) ≤ 2 := by
        have := labHle (x % 10) (by omega) (y % 10) hly
        omega
      exact fin2 _ x y _ _ hl2 hrel

theorem fwdV (n : Nat) (col : Fin n → Fin 3) (release : Fin n → Fin n → Bool)
    (x y : Nat) (hx : x < 32*n+1) (hy : y < 32*n) :
    ((tag n ((⟨x, hx⟩, ⟨y, by omega⟩), true)).elim (Bf x y true) (fun p => release p.1 p.2) = true ∧
      E n col x y = E n col x (y+1)) ∨
    (Df x y true = true ∧ E n col x y ≠ E n col x (y+1)) := by
  have h3 : code x y true ≠ 3 := by
    show cV x y ≠ 3
    have := cV_le x y
    omega
  rw [tag_none n ((⟨x, hx⟩, ⟨y, by omega⟩), true) h3]
  show (decide (code x y true ≠ 2) = true ∧ _) ∨
    (decide (code x y true = 0 ∨ code x y true = 2 ∨ (code x y true = 3 ∧ y / 10 ≠ x / 10)) = true ∧ _)
  by_cases h9 : y % 10 = 9
  · have hcode : cV x y = (if x % 10 = 5 then 1 else 0) := by unfold cV; rw [if_pos h9]
    have hq : (y+1)/10 = y/10 + 1 := by omega
    have hr : (y+1) % 10 = 0 := by omega
    by_cases h5 : x % 10 = 5
    · have hc1 : code x y true = 1 := by show cV x y = 1; rw [hcode, if_pos h5]
      rw [hc1]
      left
      refine ⟨by decide, ?_⟩
      unfold E
      rw [hq, hr, h9, h5, (extP _ _).2.2.2.1, (extP _ _).2.2.1]
    · have hc0 : code x y true = 0 := by show cV x y = 0; rw [hcode, if_neg h5]
      rw [hc0]
      exact freeCase _ _ _ _ (by simp) (by simp)
  · have hq : (y+1)/10 = y/10 := by omega
    have hr : (y+1) % 10 = y % 10 + 1 := by omega
    have hcode : code x y true = labV (x % 10) (y % 10) := by
      show cV x y = _
      unfold cV
      rw [if_neg h9]
    have hlx : x % 10 < 10 := Nat.mod_lt _ (by norm_num)
    have hly : y % 10 < 9 := by omega
    have hrel := extV (cl n col (y/10)) (cl n col (x/10)) (x % 10) hlx (y % 10) hly
    have hE2 : E n col x (y+1) = ext (cl n col (y/10)) (cl n col (x/10)) (x % 10) (y % 10 + 1) := by
      unfold E
      rw [hq, hr]
    have hE1 : E n col x y = ext (cl n col (y/10)) (cl n col (x/10)) (x % 10) (y % 10) := rfl
    rw [hE1, hE2, hcode]
    have hl3 : labV (x % 10) (y % 10) ≤ 2 := labVle _ hlx _ (by omega)
    exact fin2 _ x y _ _ hl3 hrel

theorem comb (n : Nat) (release : Fin n → Fin n → Bool) :
    (∃ c : Fin n → Fin 3, ∀ u v : Fin n, u < v → release u v = true ∨ c u ≠ c v) ↔
    ∃ c : Fin (32*n+1) × Fin (32*n+1) → Fin 3, Good n release c := by
  constructor
  · rintro ⟨col, hcol⟩
    refine ⟨fun p => E n col p.1.val p.2.val, ?_⟩
    rintro ⟨⟨px, py⟩, d⟩ he v hv
    cases d
    · have he' : px.val < 32*n := he
      have hv' : v.1.val = px.val+1 ∧ v.2 = py := hv
      obtain ⟨h1, h2⟩ := hv'
      show ((tag n ((px, py), false)).elim (Bf px.val py.val false) (fun p => release p.1 p.2) = true ∧
          E n col px.val py.val = E n col v.1.val v.2.val) ∨
        (Df px.val py.val false = true ∧ E n col px.val py.val ≠ E n col v.1.val v.2.val)
      rw [h1, h2]
      exact fwdH n col release hcol px.val py.val he' py.isLt
    · have he' : py.val < 32*n := he
      have hv' : v.1 = px ∧ v.2.val = py.val+1 := hv
      obtain ⟨h1, h2⟩ := hv'
      show ((tag n ((px, py), true)).elim (Bf px.val py.val true) (fun p => release p.1 p.2) = true ∧
          E n col px.val py.val = E n col v.1.val v.2.val) ∨
        (Df px.val py.val true = true ∧ E n col px.val py.val ≠ E n col v.1.val v.2.val)
      rw [h1, h2]
      exact fwdV n col release px.val py.val px.isLt he'
  · rintro ⟨c, hc⟩
    refine ⟨fun u => cN c (10*0+0) (10*u.val+4), fun u v huv => ?_⟩
    have hu := u.isLt
    have hv := v.isLt
    rcases starUp hc u v huv with h | h
    · exact Or.inl h
    · right
      intro heq
      apply h
      calc cN c (10*v.val+1) (10*u.val+8) = cN c (10*v.val+0) (10*u.val+4) :=
            (tileF hc v.val u.val hv hu).2.2.1
        _ = cN c (10*0+0) (10*u.val+4) := rowW hc u.val hu v.val hv
        _ = cN c (10*0+0) (10*v.val+4) := heq
        _ = cN c (10*v.val+0) (10*v.val+4) := (rowW hc v.val hv v.val hv).symm
        _ = cN c (10*v.val+1) (10*v.val+8) := (tileF hc v.val v.val hv hv).2.2.1.symm
        _ = cN c (10*v.val+2) (10*v.val+8) := starDiag hc v.val hv
        _ = cN c (10*v.val+5) (10*v.val+9) := (tileF hc v.val v.val hv hv).2.2.2
        _ = cN c (10*v.val+5) (10*v.val+0) := (tileF hc v.val v.val hv hv).2.1.symm
        _ = cN c (10*v.val+5) (10*0+0) := colN hc v.val hv v.val hv
        _ = cN c (10*v.val+5) (10*u.val+0) := (colN hc v.val hv u.val hu).symm
        _ = cN c (10*v.val+5) (10*u.val+9) := (tileF hc v.val u.val hv hu).2.1
        _ = cN c (10*v.val+2) (10*u.val+8) := (tileF hc v.val u.val hv hu).2.2.2.symm

end PEqualNP.Outside.L_lib_2679_aux.Tiles
namespace PEqualNP.Outside.L_lib_2679_aux
abbrev Col := Fin 3
def base (a b : Col) (d : Bool) (x : Nat) : Nat :=
  if !d || x ≤ 16 then a.val else
  if x ≥ 22 then b.val else
  if x ≥ 20 then b.val + (22-x) else
  if b.val > a.val then a.val + (x-16) else
  if b = a then a.val + (x-17) else a.val
def band (a b : Col) (d : Bool) (x y : Nat) : Nat :=
  let t := if d && x == 17 && y < 8 then a.val + (if a=b then 0 else 1)
    else if d && x == 18 && 8 < y then base a b d 17 + 1
    else base a b d x
  t - ((7-y)+(y-9))
def field (a b c : Col) (d t : Bool) (x y : Nat) : Int :=
  max (band a b d x y) (band a c t y x)
def rail (d : Bool) (x y : Nat) : Nat :=
  if y = 8 then
    if !d || x < 16 || x ≥ 22 then 1 else if x < 20 then 2 else 3
  else if d && y == 7 && x == 16 then 5
  else if d && ((y == 7 && x == 17) || (y == 9 && (x == 17 || x == 18))) then 4
  else 0
def ties (d : Bool) (x y : Nat) : Bool :=
  d && ((y == 7 && (x == 16 || x == 18)) || (y == 8 && (x == 17 || x == 19)))
def kind (d t : Bool) (x y : Nat) : Nat :=
  if ties t y x then 1 else rail d x y
def allow (k : Nat) (A : Bool) (z : Int) : Prop :=
  -1 ≤ z ∧ z ≤ 1 ∧ (k=1 → z=0) ∧ (k=2 → 0≤z) ∧ (k=3 → z= -1) ∧
    (k=4 → z≠0) ∧ (k=5 → A=true ∨ z≠0)
instance (k : Nat) (A : Bool) (z : Int) : Decidable (allow k A z) := by unfold allow; infer_instance
def fit (a b : Col) (A D : Bool) := (A=true ∧ a=b) ∨ (D=true ∧ a≠b)
instance (a b : Col) (A D : Bool) : Decidable (fit a b A D) := by unfold fit; infer_instance
theorem field_swap (a b c : Col) (d t : Bool) (x y : Nat) :
    field a b c d t x y = field a c b t d y x := by simp [field,max_comm]
def height (a : Col) (y : Nat) : Int := ↑(a.val - ((7-y)+(y-9)))
set_option maxRecDepth 100000 in
theorem field_boundaries : ∀ (a b c : Col) (d t : Bool), (d=false → a=b) → ∀ y, y ≤ 32 →
    field a b c d t 0 y = height a y ∧ field a b c d t 32 y = height b y := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem field_step : ∀ (a b c : Col) (d t : Bool), (d=false → a=b) → (t=false → a=c) →
    ∀ x, x<32 → ∀ y, y<32 →
    allow (kind d t x y) (a==b) (field a b c d t (x+1) y - field a b c d t x y) := by decide
end PEqualNP.Outside.L_lib_2679_aux
namespace PEqualNP.Outside.L_lib_2679_aux
theorem eqSegment (g : Nat → Int) {i j : Nat} (h : i≤j)
    (s : ∀ x, i≤x → x<j → g (x+1) = g x) : g j = g i := by
  induction j with
  | zero => have : i=0 := by omega
            simp [this]
  | succ j ih =>
    by_cases e : i=j+1
    · simp [e]
    · rw [s j (by omega) (by omega)]
      exact ih (by omega) (fun x hx hj => s x hx (by omega))
theorem spineKind : ∀ (d t : Bool), ∀ x, x < 32 →
    (x<16 ∨ 22≤x ∨ d=false) → kind d t x 8=1 := by decide
theorem flatRun (g : Nat → Nat → Int) (A d t : Bool)
    (h : ∀ x, x<32 → allow (kind d t x 8) A (g (x+1) 8 - g x 8))
    {i j : Nat} (hij : i≤j) (hj : j≤32) (zone : j ≤ 16 ∨ 22 ≤ i ∨ d = false) : g j 8 = g i 8 := by
  apply eqSegment (fun x => g x 8) hij
  intro x lo hi
  have ha := (h x (by omega)).2.2.1 (spineKind d t x (by omega) (by rcases zone with h|h|h <;> first | omega | exact Or.inr (Or.inr h)))
  omega
def tint (z : Int) : Col := ⟨(z%3).toNat,by omega⟩
theorem recover (g : Nat → Nat → Int) (A D A' D' : Bool)
    (h : ∀ x, x<32 → ∀ y, y<32 →
      allow (kind D D' x y) A (g (x+1) y-g x y))
    (v : ∀ x, x<32 → ∀ y, y<32 →
      allow (kind D' D y x) A' (g x (y+1)-g x y))
    (hd : D=false → A=true) : fit (tint (g 8 8)) (tint (g 32 8)) A D := by
  have line := fun x hx => h x hx 8 (by decide)
  cases dd : D with
  | false =>
    have hh := flatRun g A D D' line (i:=8) (j:=32) (by decide) (by decide) (Or.inr (Or.inr dd))
    exact Or.inl ⟨hd dd,congrArg tint hh.symm⟩
  | true =>
    have left := flatRun g A D D' line (i:=8) (j:=16) (by decide) (by decide) (Or.inl (by decide))
    have right := flatRun g A D D' line (i:=22) (j:=32) (by decide) (by decide) (Or.inr (Or.inl (by decide)))
    by_cases col : tint (g 8 8) = tint (g 32 8)
    · left
      refine ⟨?_,col⟩
      have eq := congrArg Fin.val col
      change ((g 8 8)%3).toNat = ((g 32 8)%3).toNat at eq
      by_contra bn
      cases dt : D' <;> simp only [dd,dt] at h v
      all_goals
        have r0 := h 16 (by decide) 8 (by decide)
        have r1 := h 17 (by decide) 8 (by decide)
        have r2 := h 18 (by decide) 8 (by decide)
        have r3 := h 19 (by decide) 8 (by decide)
        have r4 := h 20 (by decide) 8 (by decide)
        have r5 := h 21 (by decide) 8 (by decide)
        have b0 := h 16 (by decide) 7 (by decide)
        have b1 := h 17 (by decide) 7 (by decide)
        have b2 := h 17 (by decide) 9 (by decide)
        have b3 := h 18 (by decide) 9 (by decide)
        have t0 := v 16 (by decide) 7 (by decide)
        have t1 := v 18 (by decide) 7 (by decide)
        have t2 := v 17 (by decide) 8 (by decide)
        have t3 := v 19 (by decide) 8 (by decide)
        simp [kind,ties,rail,allow,bn] at r0 r1 r2 r3 r4 r5 b0 b1 b2 b3 t0 t1 t2 t3
        omega
    · exact Or.inr ⟨rfl,col⟩
end PEqualNP.Outside.L_lib_2679_aux
namespace PEqualNP.Outside.L_lib_2679_aux
structure Slot (n : Nat) where
  tag : Option (Fin n × Fin n)
  B : Bool
  D : Bool
def Slot.read {n : Nat} (s : Slot n) (r : Fin n → Fin n → Bool) :=
  s.tag.elim s.B (fun p => r p.1 p.2)
def slot (n x y : Nat) (d : Bool) : Slot n :=
  if h : x≤32*n ∧ y≤32*n ∧ (if d then y<32*n else x<32*n) then
    ⟨Tiles.tag n ((⟨x,by omega⟩,⟨y,by omega⟩),d), Tiles.Bf x y d,Tiles.Df x y d⟩
  else ⟨none,true,true⟩
def Sx (d : Bool) (x : Nat) := if d then x else x+1
def Sy (d : Bool) (y : Nat) := if d then y+1 else y
theorem slot_ok (n x y : Nat) (d : Bool) (r : Fin n → Fin n → Bool) :
    (slot n x y d).D=false → (slot n x y d).read r=true := by
  by_cases h : x≤32*n ∧ y≤32*n ∧ (if d then y<32*n else x<32*n)
  · rw [slot,dif_pos h]
    dsimp [Slot.read]
    intro hd
    have tn : Tiles.tag n ((⟨x,by omega⟩,⟨y,by omega⟩),d) = none := by
      cases hh : Tiles.tag n ((⟨x,by omega⟩,⟨y,by omega⟩),d) with
      | none => rfl
      | some p => exact False.elim (by have hh' := (Tiles.tag_spec n _ p.1 p.2 hh).2.2; simp_all)
    rw [tn]
    simp [Tiles.Df] at hd
    simp [Tiles.Bf,hd]
  · rw [slot,dif_neg h]
    simp
theorem coarse_fwd {n} (r : Fin n → Fin n → Bool) (c : Phys.V (32*n) → Col)
    (hc : Tiles.Good n r c) (x y : Nat) (d : Bool) :
    fit (Tiles.cN c x y) (Tiles.cN c (Sx d x) (Sy d y))
      ((slot n x y d).read r) (slot n x y d).D := by
  by_cases hh : x≤32*n ∧ y≤32*n ∧ (if d then y<32*n else x<32*n)
  · rw [slot,dif_pos hh]
    cases d
    · exact (by
        let p : Phys.V (32*n) := (⟨x,by omega⟩,⟨y,by omega⟩)
        let q : Phys.V (32*n) := (⟨x+1,by simp at hh <;> omega⟩,⟨y,by omega⟩)
        have eq := hc (p,false) hh.2.2 q ⟨rfl,rfl⟩
        change fit (Tiles.cN c p.1.val p.2.val) (Tiles.cN c q.1.val q.2.val) _ _
        rw [Tiles.cN_eq c p,Tiles.cN_eq c q]
        exact eq)
    · exact (by
        let p : Phys.V (32*n) := (⟨x,by omega⟩,⟨y,by omega⟩)
        let q : Phys.V (32*n) := (⟨x,by omega⟩,⟨y+1,by simp at hh <;> omega⟩)
        have eq := hc (p,true) hh.2.2 q ⟨rfl,rfl⟩
        change fit (Tiles.cN c p.1.val p.2.val) (Tiles.cN c q.1.val q.2.val) _ _
        rw [Tiles.cN_eq c p,Tiles.cN_eq c q]
        exact eq)
  · rw [slot,dif_neg hh]
    by_cases he : Tiles.cN c x y = Tiles.cN c (Sx d x) (Sy d y)
    · exact Or.inl ⟨rfl,he⟩
    · exact Or.inr ⟨rfl,he⟩
def msize (n : Nat) := 5120*n+32
def fieldAt {n : Nat} (c : Nat → Nat → Col) (x y : Nat) : Int :=
  let i := x/32
  let j := y/32
  field (c i j) (c (i+1) j) (c i (j+1)) (slot n i j false).D (slot n i j true).D (x%32) (y%32)
theorem allow_mono {k : Nat} {a b : Bool} {z : Int} (h : allow k a z) (ab : a=true → b=true) : allow k b z :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,fun e => (h.2.2.2.2.2.2 e).imp ab id⟩
def K (n x y : Nat) (d : Bool) :=
  let h := (slot n (x/32) (y/32) false).D
  let v := (slot n (x/32) (y/32) true).D
  if d then kind v h (y%32) (x%32) else kind h v (x%32) (y%32)
def inp (n x y : Nat) (d : Bool) := slot n (x/32) (y/32) d
theorem good_cell {n} (r : Fin n → Fin n → Bool) (c : Nat → Nat → Col)
    (hc : ∀ i j d, fit (c i j) (c (Sx d i) (Sy d j)) ((slot n i j d).read r) (slot n i j d).D)
    (i j : Nat) :
    let a := c i j
    let b := c (i+1) j
    let p := c i (j+1)
    let D := (slot n i j false).D
    let T := (slot n i j true).D
    let f := field a b p D T
    (∀ x, x<32 → ∀ y, y<32 → allow (kind D T x y) ((slot n i j false).read r) (f (x+1) y-f x y)) ∧
    (∀ x, x<32 → ∀ y, y<32 → allow (kind T D y x) ((slot n i j true).read r) (f x (y+1)-f x y)) ∧
    (∀ y, y≤32 → f 0 y=height a y ∧ f 32 y=height b y) ∧
    (∀ x, x≤32 → f x 0=height a x ∧ f x 32=height p x) := by
  dsimp only
  have h : fit (c i j) (c (i+1) j) _ _ := hc i j false
  have v : fit (c i j) (c i (j+1)) _ _ := hc i j true
  have hm : (slot n i j false).D=false → c i j=c (i+1) j := by rcases h with h|h <;> simp_all
  have vm : (slot n i j true).D=false → c i j=c i (j+1) := by rcases v with h|h <;> simp_all
  refine ⟨fun x hx y hy => allow_mono (field_step _ _ _ _ _ hm vm x hx y hy) ?_,?_,field_boundaries _ _ _ _ _ hm,?_⟩
  · rcases h with h|h <;> simp_all
  · intro x hx y hy
    rw [field_swap,field_swap (c i j) (c (i+1) j) (c i (j+1)) _ _ x y]
    apply allow_mono (field_step _ _ _ _ _ vm hm y hy x hx)
    rcases v with v|v <;> simp_all
  · intro x hx
    rw [field_swap,field_swap (c i j) (c (i+1) j) (c i (j+1)) _ _ x 32]
    exact field_boundaries _ _ _ _ _ vm x hx
end PEqualNP.Outside.L_lib_2679_aux
namespace PEqualNP.Outside.L_lib_2679_aux
def Grid (n : Nat) (r : Fin n → Fin n → Bool) (H : Nat → Nat → Int) :=
  ∀ (x y : Nat) (d : Bool), x ≤ msize n → y ≤ msize n → (if d then y < msize n else x < msize n) →
    allow (K n x y d) ((inp n x y d).read r) (H (Sx d x) (Sy d y)-H x y)
def cell (n : Nat) (c : Nat → Nat → Col) (i j : Nat) :=
  field (c i j) (c (i+1) j) (c i (j+1)) (slot n i j false).D (slot n i j true).D
theorem field_inside (n : Nat) (c : Nat → Nat → Col) (i j x y : Nat) (hx : x<32) (hy : y<32) :
    fieldAt (n:=n) c (32*i+x) (32*j+y) = cell n c i j x y := by
  simp only [fieldAt,cell,show (32*i+x)/32=i by omega,show (32*j+y)/32=j by omega,
    show (32*i+x)%32=x by omega,show (32*j+y)%32=y by omega]
theorem realizeGrid {n} (r : Fin n → Fin n → Bool) (c : Nat → Nat → Col)
    (hc : ∀ i j d, fit (c i j) (c (Sx d i) (Sy d j)) ((slot n i j d).read r) (slot n i j d).D) :
    Grid n r (fieldAt (n:=n) c) := by
  intro x y d _ _ _
  let i := x/32
  let j := y/32
  let u := x%32
  let v := y%32
  have hu : u<32 := Nat.mod_lt _ (by decide)
  have hv : v<32 := Nat.mod_lt _ (by decide)
  have ex : x=32*i+u := by dsimp [i,u]; omega
  have ey : y=32*j+v := by dsimp [j,v]; omega
  have at0 : fieldAt (n:=n) c x y = cell n c i j u v := by
    conv_lhs => rw [ex,ey]
    exact field_inside n c i j u v hu hv
  have loc := good_cell r c hc i j
  cases d
  · change allow (kind _ _ u v) ((slot n i j false).read r) (fieldAt (n:=n) c (x+1) y - _)
    rw [at0]
    have e : fieldAt (n:=n) c (x+1) y = cell n c i j (u+1) v := by
      by_cases h : u+1<32
      · rw [show x+1=32*i+(u+1) by omega]
        conv_lhs => rw [ey]
        exact field_inside _ _ _ _ _ _ h hv
      · rw [show x+1=32*(i+1)+0 by omega,show u+1=32 by omega]
        conv_lhs => rw [ey]
        rw [field_inside _ _ _ _ _ _ (by decide) hv]
        exact ((good_cell r c hc (i+1) j).2.2.1 v hv.le).1.trans (loc.2.2.1 v hv.le).2.symm
    rw [e]
    exact loc.1 u hu v hv
  · change allow (kind _ _ v u) ((slot n i j true).read r) (fieldAt (n:=n) c x (y+1) - _)
    rw [at0]
    have e : fieldAt (n:=n) c x (y+1) = cell n c i j u (v+1) := by
      by_cases h : v+1<32
      · rw [show y+1=32*j+(v+1) by omega]
        conv_lhs => rw [ex]
        exact field_inside _ _ _ _ _ _ hu h
      · rw [show y+1=32*(j+1)+0 by omega,show v+1=32 by omega]
        conv_lhs => rw [ex]
        rw [field_inside _ _ _ _ _ _ hu (by decide)]
        exact ((good_cell r c hc i (j+1)).2.2.2 u hu.le).1.trans (loc.2.2.2 u hu.le).2.symm
    rw [e]
    exact loc.2.1 u hu v hv
def viewCell (H : Nat → Nat → Int) (i j x y : Nat) := H (32*i+x) (32*j+y)
theorem getCell {n r H} (g : Grid n r H) {i j : Nat} (hi : 32*i+32 ≤ msize n) (hj : 32*j+32 ≤ msize n) :
    let f := viewCell H i j
    let s := slot n i j false
    let t := slot n i j true
    (∀ x, x<32 → ∀ y, y<32 → allow (kind s.D t.D x y) (s.read r) (f (x+1) y - f x y)) ∧
    (∀ x, x<32 → ∀ y, y<32 → allow (kind t.D s.D y x) (t.read r) (f x (y+1) - f x y)) := by
  dsimp only
  constructor
  all_goals
    intro x hx y hy
    have h₁ : (32*i+x)/32=i := by omega
    have h₂ : (32*j+y)/32=j := by omega
    have h₃ : (32*i+x)%32=x := by omega
    have h₄ : (32*j+y)%32=y := by omega
  · simpa only [viewCell,K,inp,Sx,Sy,Bool.false_eq_true,↓reduceIte,h₁,h₂,h₃,h₄,Nat.add_assoc] using
      (g (32*i+x) (32*j+y) false (by omega) (by omega) (by change 32*i+x < msize n; omega))
  · simpa only [viewCell,K,inp,Sx,Sy,↓reduceIte,h₁,h₂,h₃,h₄,Nat.add_assoc] using
      (g (32*i+x) (32*j+y) true (by omega) (by omega) (by change 32*j+y < msize n; omega))
def decode (H : Nat → Nat → Int) (i j : Nat) := tint (viewCell H i j 8 8)
theorem decodedEdge {n r H} (g : Grid n r H) {i j : Nat} (d : Bool)
    (hi : 32*(i+1)+32 ≤ msize n) (hj : 32*(j+1)+32 ≤ msize n) :
    fit (decode H i j) (decode H (Sx d i) (Sy d j)) ((slot n i j d).read r) (slot n i j d).D := by
  have loc := getCell g (i:=i) (j:=j) (by omega) (by omega)
  cases d
  · have recovered := recover (viewCell H i j) _ _ _ _ loc.1 loc.2 (slot_ok n i j false r)
    have nn := getCell g (i:=i+1) (j:=j) hi (by omega)
    have eq := flatRun (viewCell H (i+1) j) _ _ _ (fun x hx => nn.1 x hx 8 (by decide))
      (i:=0) (j:=8) (by decide) (by decide) (Or.inl (by decide))
    have e : viewCell H i j 32 8=viewCell H (i+1) j 0 8 := by simp [viewCell,Nat.mul_add]
    rw [e,←eq] at recovered
    exact recovered
  · have recovered := recover (fun x y => viewCell H i j y x) _ _ _ _ (fun x hx y hy => loc.2 y hy x hx)
      (fun x hx y hy => loc.1 y hy x hx) (slot_ok n i j true r)
    have nn := getCell g (i:=i) (j:=j+1) (by omega) hj
    have eq := flatRun (fun x y => viewCell H i (j+1) y x) _ _ _ (fun x hx => nn.2 8 (by decide) x hx)
      (i:=0) (j:=8) (by decide) (by decide) (Or.inl (by decide))
    have e : viewCell H i j 8 32=viewCell H i (j+1) 8 0 := by simp [viewCell,Nat.mul_add]
    change fit (tint (viewCell H i j 8 8)) (tint (viewCell H i j 8 32)) _ _ at recovered
    change viewCell H i (j+1) 8 8 = viewCell H i (j+1) 8 0 at eq
    rw [e,←eq] at recovered
    exact recovered
theorem decodeGood {n r H} (g : Grid n r H) :
    Tiles.Good n r (fun p => decode H p.1.val p.2.val) := by
  rintro ⟨⟨x,y⟩,d⟩ he ⟨px,py⟩ hn
  have xb := x.isLt
  have yb := y.isLt
  have hh : x.val≤32*n ∧ y.val≤32*n ∧ (if d then y.val<32*n else x.val<32*n) := ⟨by omega,by omega,he⟩
  have pos : 0<n := by cases d <;> simp at he <;> omega
  have h := decodedEdge g (i:=x.val) (j:=y.val) d (by unfold msize; omega) (by unfold msize; omega)
  rw [slot,dif_pos hh] at h
  cases d
  · change px.val=x.val+1 ∧ py=y at hn
    rcases hn with ⟨hx,rfl⟩
    simpa only [hx,Sx,Sy,↓reduceIte,Bool.false_eq_true,fit,Slot.read] using h
  · change px=x ∧ py.val=y.val+1 at hn
    rcases hn with ⟨rfl,hy⟩
    simpa only [hy,Sx,Sy,↓reduceIte,fit,Slot.read] using h
end PEqualNP.Outside.L_lib_2679_aux
namespace PEqualNP.Outside.L_lib_2679_aux
abbrev Edge (n : Nat) := Phys.E (msize n)
def key {n} (e : Edge n) := K n e.1.1.val e.1.2.val e.2
def src {n} (e : Edge n) := inp n e.1.1.val e.1.2.val e.2
def mark {n} (e : Edge n) := if key e=5 then (src e).tag else none
def zeroBit {n} (e : Edge n) := decide (allow (key e) (src e).B 0)
def oriented {n} (e : Edge n) (v : Int) := if e.2=false ∨ e.1.2.val % 2=0 then -v else v
def minusBit {n} (e : Edge n) := decide (allow (key e) false (oriented e (-1)))
def plusBit {n} (e : Edge n) := decide (allow (key e) false (oriented e 1))
def signed {n} (r : Fin n → Fin n → Bool) (e : Edge n) (z : Int) :=
  ((mark e).elim (zeroBit e) (fun p => r p.1 p.2)=true ∧ z=0) ∨
  (minusBit e=true ∧ z= -1) ∨ (plusBit e=true ∧ z=1)
theorem readZero {n} (r : Fin n → Fin n → Bool) (e : Edge n) :
    ((mark e).elim (zeroBit e) (fun p => r p.1 p.2)=true) ↔ allow (key e) ((src e).read r) 0 := by
  cases hh : (src e).tag with
  | none => by_cases hk : key e=5 <;> simp [mark,zeroBit,Slot.read,hh,hk]
  | some p => by_cases hk : key e=5 <;> simp [mark,zeroBit,Slot.read,hh,hk,allow]
theorem signLaw {n} (r : Fin n → Fin n → Bool) (e : Edge n) (v : Int) :
    signed r e (oriented e v) ↔ allow (key e) ((src e).read r) v := by
  unfold signed minusBit plusBit
  rw [readZero]
  unfold oriented
  split <;> simp only [decide_eq_true_eq]
  all_goals
    by_cases hz : v=0
    · simp [hz]
    · by_cases hn : v= -1
      · simp [hn,allow]
      · by_cases hp : v=1
        · simp [hp,allow]
        · have out : v < -1 ∨ 1 < v := by omega
          unfold allow
          rcases out with h|h <;> simp_all <;> omega
theorem slotSome {n x y d} {u v : Fin n} (h : (slot n x y d).tag=some (u,v)) :
    d=false ∧ x=10*v.val+1 ∧ y=10*u.val+8 ∧ u<v ∧ (slot n x y d).D=true := by
  by_cases hh : x≤32*n ∧ y≤32*n ∧ (if d then y<32*n else x<32*n)
  · rw [slot,dif_pos hh] at h ⊢
    have a := Tiles.tag_some h
    have b := Tiles.tag_spec n _ u v h
    dsimp only at a b
    exact ⟨a.1,by omega,by omega,b.2.1,b.2.2⟩
  · rw [slot,dif_neg hh] at h
    cases h
theorem slotPair {n} (u v : Fin n) (lt : u<v) :
    (slot n (10*v.val+1) (10*u.val+8) false).tag=some (u,v) := by
  have a := u.isLt
  have b := v.isLt
  have hh : 10*v.val+1≤32*n ∧ 10*u.val+8≤32*n ∧ (if false=true then 10*u.val+8<32*n else 10*v.val+1<32*n) := by simp; omega
  rw [slot,dif_pos hh]
  exact Tiles.tag_at n u v lt _ _
theorem gateCoord : ∀ (d t : Bool), ∀ x, x<32 → ∀ y, y<32 →
    kind d t x y=5 → x=16 ∧ y=7 := by decide
theorem gateHere (t : Bool) : kind true t 16 7=5 := by cases t <;> decide
theorem markInfo {n} (e : Edge n) (u v : Fin n) (h : mark e=some (u,v)) :
    e.2=false ∧ e.1.1.val=32*(10*v.val+1)+16 ∧ e.1.2.val=32*(10*u.val+8)+7 ∧ u<v ∧ key e=5 := by
  by_cases hk : key e=5
  · rw [mark,if_pos hk] at h
    have hs := slotSome h
    have he := hs.1
    have hh := hk
    simp only [key,K,he,Bool.false_eq_true,↓reduceIte] at hh
    obtain ⟨hx,hy⟩ := gateCoord _ _ _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide)) hh
    exact ⟨he,by omega,by omega,hs.2.2.2.1,hk⟩
  · simp [mark,hk] at h
theorem markSpec {n} (e : Edge n) (u v : Fin n) (h : mark e=some (u,v)) :
    Phys.ok e ∧ u<v ∧ minusBit e=true ∧ plusBit e=true := by
  obtain ⟨he,hx,hy,lt,hk⟩ := markInfo e u v h
  have hv := v.isLt
  refine ⟨?_,lt,?_,?_⟩
  · simp only [Phys.ok,he,Bool.false_eq_true,↓reduceIte,msize,hx]
    omega
  · simp [minusBit,oriented,he,hk,allow]
  · simp [plusBit,oriented,he,hk,allow]
theorem markUnique {n} (u v : Fin n) (lt : u<v) : ∃! e : Edge n, mark e=some (u,v) := by
  have hu := u.isLt
  have hv := v.isLt
  let a := 10*v.val+1
  let b := 10*u.val+8
  let p : Edge n := ((⟨32*a+16,by dsimp [a,msize]; omega⟩,⟨32*b+7,by dsimp [b,msize]; omega⟩),false)
  have st : (slot n a b false).tag=some (u,v) := slotPair u v lt
  have sd := (slotSome st).2.2.2.2
  have xa : (32*a+16)/32=a := by omega
  have yb : (32*b+7)/32=b := by omega
  have hk : key p=5 := by
    change kind (slot n ((32*a+16)/32) ((32*b+7)/32) false).D _ ((32*a+16)%32) ((32*b+7)%32)=5
    rw [xa,yb,sd,show (32*a+16)%32=16 by omega,show (32*b+7)%32=7 by omega]
    exact gateHere _
  refine ⟨p,?_,?_⟩
  · change mark p=some (u,v)
    rw [mark,if_pos hk]
    change (slot n ((32*a+16)/32) ((32*b+7)/32) false).tag=_
    simpa only [xa,yb] using st
  · intro e he
    obtain ⟨d,x,y,_,_⟩ := markInfo e u v he
    exact Prod.ext (Prod.ext (Fin.ext x) (Fin.ext y)) d
end PEqualNP.Outside.L_lib_2679_aux
namespace PEqualNP.Outside.L_lib_2679_aux
def half {n} (f : Phys.Color) (e : Edge n) := Phys.rim f (Phys.cx e-8) (Phys.cx e) (Phys.cy e-1) (Phys.cy e+1)
def Board (n : Nat) (r : Fin n → Fin n → Bool) := ∃ f : Phys.Color,
  Phys.legal (msize n) f ∧ Phys.fixedPins (m:=msize n) f ∧ ∀ e : Edge n, Phys.ok e →
    Phys.rim f (Phys.cx e-8) (Phys.cx e+8) (Phys.cy e-1) (Phys.cy e+1)=0 ∧
    (((mark e).elim (zeroBit e) (fun p => r p.1 p.2)=true ∧ half f e=0) ∨
    (minusBit e=true ∧ half f e= -6) ∨ (plusBit e=true ∧ half f e=6))
theorem coords {n} (e : Edge n) (p : Phys.V (msize n)) (h : Phys.next e p) :
    Sx e.2 e.1.1.val=p.1.val ∧ Sy e.2 e.1.2.val=p.2.val := by
  rcases e with ⟨⟨x,y⟩,d⟩
  cases d <;> simp [Phys.next,Sx,Sy] at h ⊢ <;> aesop
theorem gridWalls {n} (r : Fin n → Fin n → Bool) : (∃ H, Grid n r H) ↔ Board n r := by
  constructor
  · rintro ⟨H,hH⟩
    let z (e : Edge n) := oriented e (H (Sx e.2 e.1.1.val) (Sy e.2 e.1.2.val) - H e.1.1.val e.1.2.val)
    have hs (e : Edge n) (he : Phys.ok e) : signed r e (z e) :=
      (signLaw r e _).mpr (hH _ _ _ (by have := e.1.1.isLt; omega) (by have := e.1.2.isLt; omega) he)
    have hz (e : Edge n) (he : Phys.ok e) : |z e|≤1 := by
      rcases hs e he with ⟨_,h⟩|⟨_,h⟩|⟨_,h⟩ <;> rw [h] <;> decide
    have lab : Phys.labels z := by
      refine ⟨fun p => H p.1.val p.2.val,?_⟩
      intro e he p hn
      obtain ⟨a,b⟩ := coords e p hn
      simp only [z,oriented,a,b]
      split <;> omega
    obtain ⟨f,law,pins,rims⟩ := Phys.sufficient hz lab
    refine ⟨f,law,pins,fun e he => ⟨(rims e he).1,?_⟩⟩
    have hr : half f e=6*z e := (rims e he).2
    rcases hs e he with ⟨t,h⟩|⟨t,h⟩|⟨t,h⟩
    · exact Or.inl ⟨t,by omega⟩
    · exact Or.inr (Or.inl ⟨t,by omega⟩)
    · exact Or.inr (Or.inr ⟨t,by omega⟩)
  · rintro ⟨f,law,pins,rims⟩
    let z (e : Edge n) := half f e / 6
    have fromRim (e : Edge n) (he : Phys.ok e) : signed r e (z e) ∧ half f e=6*z e := by
      dsimp only [z]
      rcases (rims e he).2 with ⟨t,h⟩|⟨t,h⟩|⟨t,h⟩
      · exact ⟨Or.inl ⟨t,by omega⟩,by omega⟩
      · exact ⟨Or.inr (Or.inl ⟨t,by omega⟩),by omega⟩
      · exact ⟨Or.inr (Or.inr ⟨t,by omega⟩),by omega⟩
    have walls : Phys.walls z := ⟨f,law,pins,fun e he => ⟨(rims e he).1,(fromRim e he).2⟩⟩
    obtain ⟨k,hk⟩ := Phys.necessary walls
    let H (x y : Nat) : Int := if h : x ≤ msize n ∧ y ≤ msize n then k (⟨x,by omega⟩,⟨y,by omega⟩) else 0
    have atH (p : Phys.V (msize n)) : H p.1.val p.2.val=k p := by
      have a := p.1.isLt
      have b := p.2.isLt
      simp [H,show p.1.val ≤ msize n ∧ p.2.val ≤ msize n by omega]
    refine ⟨H,?_⟩
    intro x y d hx hy hd
    let e : Edge n := ((⟨x,by omega⟩,⟨y,by omega⟩),d)
    have he : Phys.ok e := hd
    let p := Phys.successor e he
    have hn : Phys.next e p := Phys.successorNext e he
    obtain ⟨a,b⟩ := coords e p hn
    have sl := hk e he p hn
    apply (signLaw r e _).mp
    change signed r e (oriented e (H (Sx e.2 e.1.1.val) (Sy e.2 e.1.2.val) - H e.1.1.val e.1.2.val))
    rw [a,b,atH,atH]
    have eq : oriented e (k p-k e.1)=z e := by
      unfold oriented
      split at sl <;> rename_i cond <;> simp [cond] <;> omega
    rw [eq]
    exact (fromRim e he).1
theorem whole {n} (r : Fin n → Fin n → Bool) :
    (∃ c : Fin n → Fin 3, ∀ u v : Fin n, u<v → r u v=true ∨ c u≠c v) ↔ Board n r := by
  rw [←gridWalls,Tiles.comb n r]
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨_,realizeGrid r (Tiles.cN c) (coarse_fwd r c hc)⟩
  · rintro ⟨H,h⟩
    exact ⟨_,decodeGood h⟩
end PEqualNP.Outside.L_lib_2679_aux
open PEqualNP.Outside.L_lib_2679_aux in
theorem PEqualNP.Outside.L_lib_2679 : (∀ n : Nat,
  let m := 5120*n+32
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
  ∃ (tag : I → Option (Fin n × Fin n)) (B N P : I → Bool),
    (∀ e u v, tag e = some (u,v) → valid e ∧ u < v ∧ N e = true ∧ P e = true) ∧
    (∀ u v : Fin n, u < v → ∃! e : I, tag e = some (u,v)) ∧
    ∀ release : Fin n → Fin n → Bool,
      let A := fun e : I => (tag e).elim (B e) (fun p => release p.1 p.2)
      (∃ c : Fin n → Fin 3, ∀ u v : Fin n, u < v → release u v = true ∨ c u ≠ c v) ↔
    ∃ f : Nat → Nat → Fin 3,
      (∀ x ≤ W, ∀ y ≤ W, live x y →
        (x < W → live (x+1) y → f x y ≠ f (x+1) y) ∧ (y < W → live x (y+1) → f x y ≠ f x (y+1))) ∧
      (∀ x ≤ W, ∀ y ≤ W, pin x y → f x y = 0) ∧
      ∀ e : I, valid e →
        rim f (cx e-8) (cx e+8) (cy e-1) (cy e+1) = 0 ∧
        let s := rim f (cx e-8) (cx e) (cy e-1) (cy e+1)
        (A e = true ∧ s = 0) ∨ (N e = true ∧ s = -6) ∨ (P e = true ∧ s = 6)) := by
  intro n m V I valid X Y other W cx cy core live track pin step rim
  exact ⟨mark,zeroBit,minusBit,plusBit,markSpec,markUnique,fun r => whole r⟩
