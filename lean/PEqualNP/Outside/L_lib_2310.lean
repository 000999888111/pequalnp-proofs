import PEqualNP.Defs
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Logic.Equiv.Fintype

namespace PEqualNP.Outside.L_lib_2310
open Finset

abbrev Coloring := ℕ → ℕ → Fin 3
def step (a c : Fin 3) : ℤ := if (a.val+1)%3=c.val then 1 else -1
def path (v : ℕ → Fin 3) (x n : ℕ) : ℤ :=
  ∑ i ∈ range n, step (v (x+i)) (v (x+i+1))
def east (f : Coloring) (x y w : ℕ) := path (fun i => f i y) x w
def north (f : Coloring) (x y h : ℕ) := path (f x) y h
def circ (f : Coloring) (x y w h : ℕ) :=
  east f x y w + north f (x+w) y h - east f x (y+h) w - north f x y h

theorem path_add (v : ℕ → Fin 3) (x a b : ℕ) :
    path v x (a+b)=path v x a+path v (x+a) b := by
  simp only [path,sum_range_add,Nat.add_assoc]

theorem splitX (f : Coloring) (x y a b h : ℕ) :
    circ f x y (a+b) h = circ f x y a h + circ f (x+a) y b h := by
  simp only [circ,east,path_add,Nat.add_assoc]
  ring

theorem splitY (f : Coloring) (x y w a b : ℕ) :
    circ f x y w (a+b) = circ f x y w a + circ f x (y+a) w b := by
  simp only [circ,north,path_add,Nat.add_assoc]
  ring

theorem tiledX (f : Coloring) (x y w h n : ℕ) :
    circ f x y (n*w) h=∑ i ∈ range n, circ f (x+i*w) y w h := by
  induction n with
  | zero => simp [circ,east,path]
  | succ n ih => rw [Nat.succ_mul,splitX,ih,sum_range_succ]

theorem tiledY (f : Coloring) (x y w h n : ℕ) :
    circ f x y w (n*h)=∑ i ∈ range n, circ f x (y+i*h) w h := by
  induction n with
  | zero => simp [circ,north,path]
  | succ n ih => rw [Nat.succ_mul,splitY,ih,sum_range_succ]

def mesh (p b x y : ℕ) := x%p≤b ∨ y%p≤b
def legal (D p b : ℕ) (f : Coloring) := ∀ x≤D, ∀ y≤D, mesh p b x y →
    (x<D → mesh p b (x+1) y → f x y≠f (x+1) y) ∧
    (y<D → mesh p b x (y+1) → f x y≠f x (y+1))
def rim (D : ℕ) (f : Coloring) := ∀ x≤D, ∀ y≤D, x=0 ∨ x=D ∨ y=0 ∨ y=D →
    (f x y).val=(x+y)%3

theorem square : ∀ a b c d : Fin 3, a≠b → b≠c → d≠c → a≠d →
    step a b + step b c - step d c - step a d=0 := by decide

theorem solid {D p b} {f : Coloring} (law : legal D p b f) {x y w h : ℕ}
    (bx : x+w≤D) (by' : y+h≤D)
    (cells : ∀ i≤w, ∀ j≤h, mesh p b (x+i) (y+j)) : circ f x y w h=0 := by
  have unit (i j : ℕ) (hi : i<w) (hj : j<h) : circ f (x+i) (y+j) 1 1=0 := by
    have c00:=cells i (by omega) j (by omega)
    have c10:=cells (i+1) (by omega) j (by omega)
    have c01:=cells i (by omega) (j+1) (by omega)
    have c11:=cells (i+1) (by omega) (j+1) (by omega)
    simp only [← Nat.add_assoc] at c10 c01 c11
    have a:=law (x+i) (by omega) (y+j) (by omega) c00
    have d:=law (x+i) (by omega) (y+j+1) (by omega) c01
    have b':=law (x+i+1) (by omega) (y+j) (by omega) c10
    simpa [circ,east,north,path] using square _ _ _ _ (a.1 (by omega) c10)
      (b'.2 (by omega) c11) (d.1 (by omega) c11) (a.2 (by omega) c01)
  calc
    circ f x y w h = ∑ i ∈ range w, circ f (x+i) y 1 h := by simpa using tiledX f x y 1 h w
    _ = 0 := by
      apply sum_eq_zero
      intro i hi
      calc
        circ f (x+i) y 1 h = ∑ j ∈ range h, circ f (x+i) (y+j) 1 1 := by
          simpa using tiledY f (x+i) y 1 1 h
        _ = 0 := sum_eq_zero (fun j hj => unit i j (mem_range.mp hi) (mem_range.mp hj))

theorem xstrip {D p b} {f : Coloring} (law : legal D p b f) (bp : b<p)
    {i y h : ℕ} (bx : i*p+b≤D) (by' : y+h≤D) : circ f (i*p) y b h=0 := by
  apply solid law bx by'
  intro u hu v hv
  exact Or.inl (by simpa [Nat.add_mod,Nat.mod_eq_of_lt (lt_of_le_of_lt hu bp)] using hu)

theorem ystrip {D p b} {f : Coloring} (law : legal D p b f) (bp : b<p)
    {x j w : ℕ} (bx : x+w≤D) (by' : j*p+b≤D) : circ f x (j*p) w b=0 := by
  apply solid law bx by'
  intro u hu v hv
  exact Or.inr (by simpa [Nat.add_mod,Nat.mod_eq_of_lt (lt_of_le_of_lt hv bp)] using hv)

theorem coarse {D p b l} {f : Coloring} (law : legal D p b f) (bp : b<p)
    (hp : p=b+l) {i j : ℕ} (bx : i*p+p≤D) (by' : j*p+p≤D) :
    circ f (i*p) (j*p) p p=circ f (i*p+b) (j*p+b) l l := by
  rw [show circ f (i*p) (j*p) p p=circ f (i*p) (j*p) b p+circ f (i*p+b) (j*p) l p
    from hp ▸ splitX f (i*p) (j*p) b l p]
  rw [xstrip law bp (by omega) by',zero_add]
  calc
    circ f (i*p+b) (j*p) l p = circ f (i*p+b) (j*p) l b + circ f (i*p+b) (j*p+b) l l := by
      conv_lhs => arg 5; rw [hp]
      exact splitY ..
    _ = _ := by rw [ystrip law bp (by omega) (by omega),zero_add]

theorem path_bounds (v : ℕ → Fin 3) (x n : ℕ) : -(n:ℤ)≤path v x n ∧ path v x n≤n := by
  induction n with
  | zero => simp [path]
  | succ n ih =>
    rw [show n+1=n+1 by rfl,path_add]
    have h : path v (x+n) 1=-1 ∨ path v (x+n) 1=1 := by
      simp only [path,sum_range_one,Nat.add_zero,step]
      split <;> simp
    push_cast
    omega

theorem affine_path (v : ℕ → Fin 3) (o x n : ℕ)
    (aff : ∀ i≤n, (v (x+i)).val=(x+i+o)%3) : path v x n=n := by
  have unit (i : ℕ) (hi : i<n) : step (v (x+i)) (v (x+i+1))=1 := by
    have a:=aff i (by omega)
    have c:=aff (i+1) (by omega)
    simp only [← Nat.add_assoc] at c
    unfold step
    rw [a,c]
    split <;> omega
  simp [path,sum_congr rfl (fun i hi => unit i (mem_range.mp hi))]

end PEqualNP.Outside.L_lib_2310

namespace PEqualNP.Outside.L_lib_2310.BoxBounds
open Finset
open scoped Classical

theorem rectangle_perimeter (f : Coloring) (x y w h : ℕ) :
    circ f x y w h ≤ 2*((w:ℤ)+h) := by
  have a:=(path_bounds (fun i => f i y) x w).2
  have b:=(path_bounds (f (x+w)) y h).2
  have c:=(path_bounds (fun i => f i (y+h)) x w).1
  have d:=(path_bounds (f x) y h).1
  unfold circ east north
  omega

theorem rectangle_circulation {D p b l : ℕ} {f : Coloring} (law : legal D p b f)
    (bp : b<p) (hp : p=b+l) (i j n m : ℕ)
    (bx : (i+(n+1))*p ≤ D) (by' : (j+(m+1))*p ≤ D) :
    circ f (i*p+b) (j*p+b) (n*p+l) (m*p+l) =
      ∑ u ∈ range (n+1), ∑ v ∈ range (m+1), circ f ((i+u)*p+b) ((j+v)*p+b) l l := by
  have bx' : i*p+(n+1)*p ≤ D := by simpa only [Nat.add_mul] using bx
  have by'' : j*p+(m+1)*p ≤ D := by simpa only [Nat.add_mul] using by'
  have nx : (n+1)*p=b+(n*p+l) := by rw [Nat.succ_mul]; omega
  have my : (m+1)*p=b+(m*p+l) := by rw [Nat.succ_mul]; omega
  have trim : circ f (i*p) (j*p) ((n+1)*p) ((m+1)*p) =
      circ f (i*p+b) (j*p+b) (n*p+l) (m*p+l) := by
    rw [nx,splitX,xstrip law bp (by omega) by'',zero_add,my,splitY,
      ystrip law bp (by omega) (by omega),zero_add]
  rw [←trim,tiledX]
  apply sum_congr rfl
  intro u hu
  rw [tiledY]
  apply sum_congr rfl
  intro v hv
  simp only [← Nat.add_mul]
  apply coarse law bp hp
  · rw [←Nat.succ_mul]
    apply le_trans _ bx
    exact Nat.mul_le_mul_right _ (by have := mem_range.mp hu; omega)
  · rw [←Nat.succ_mul]
    apply le_trans _ by'
    exact Nat.mul_le_mul_right _ (by have := mem_range.mp hv; omega)

abbrev Hole (s : ℕ) := Fin s × Fin s
abbrev Box (s : ℕ) := Hole s × Hole s
def inside {s} (q : Hole s) (R : Box s) :=
  (R.1.1.val ≤ q.1.val ∧ q.1.val ≤ R.2.1.val) ∧ (R.1.2.val ≤ q.2.val ∧ q.2.val ≤ R.2.2.val)
def valid {s} (R : Box s) := R.1.1.val ≤ R.2.1.val ∧ R.1.2.val ≤ R.2.2.val
def price {s} (p l : ℕ) (R : Box s) :=
  (R.2.1.val-R.1.1.val + (R.2.2.val-R.1.2.val))*p+2*l

theorem interval_sum {s lo hi : ℕ} (ok : lo ≤ hi) (bound : hi<s) (g : ℕ→ℤ) :
    (∑ i : Fin s, if lo ≤ i.val ∧ i.val ≤ hi then g i.val else 0) =
      ∑ k ∈ range (hi-lo+1), g (lo+k) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if lo ≤ i ∧ i ≤ hi then g i else 0),
    ←sum_filter]
  have filt : (range s).filter (fun i => lo ≤ i ∧ i ≤ hi) = Ico lo (hi+1) := by
    ext i
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  rw [filt,sum_Ico_eq_sum_range,show hi+1-lo=hi-lo+1 by omega]

theorem sum_rectangle {s} (R : Box s) (ok : valid R) (g : ℕ→ℕ→ℤ) :
    (∑ q ∈ univ.filter (fun q => inside q R), g q.1.val q.2.val) =
      ∑ u ∈ range (R.2.1.val-R.1.1.val+1), ∑ v ∈ range (R.2.2.val-R.1.2.val+1),
        g (R.1.1.val+u) (R.1.2.val+v) := by
  classical
  rw [sum_filter,Fintype.sum_prod_type]
  calc
    _ = ∑ i : Fin s, if R.1.1.val ≤ i.val ∧ i.val ≤ R.2.1.val then
        ∑ v ∈ range (R.2.2.val-R.1.2.val+1), g i.val (R.1.2.val+v) else 0 := by
      apply sum_congr rfl
      intro i _
      by_cases hx : R.1.1.val ≤ i.val ∧ i.val ≤ R.2.1.val
      · simpa only [inside,hx,true_and,ite_true] using interval_sum ok.2 R.2.2.isLt (g i.val)
      · simp only [inside,hx,false_and,ite_false,sum_const_zero]
    _ = _ := interval_sum ok.1 R.2.1.isLt (fun x =>
      ∑ v ∈ range (R.2.2.val-R.1.2.val+1), g x (R.1.2.val+v))

theorem box_budget {s b l p : ℕ} (hp : p=b+l) (hl : 0<l)
    {f : Coloring} (law : legal (3*(s*p+b)) (3*p) (3*b) f) (w : Hole s→ℕ)
    (winds : ∀ q : Hole s, circ f (3*(q.1.val*p+b)) (3*(q.2.val*p+b)) (3*l) (3*l)=6*(w q:ℤ))
    (R : Box s) (ok : valid R) :
    (∑ q ∈ univ.filter (fun q => inside q R), w q) ≤ price p l R := by
  classical
  let n:=R.2.1.val-R.1.1.val
  let m:=R.2.2.val-R.1.2.val
  have bx : (R.1.1.val+(n+1))*(3*p) ≤ 3*(s*p+b) := by
    have e : R.1.1.val+(n+1)=R.2.1.val+1 := by dsimp [n]; have:=ok.1; omega
    rw [e]
    have h:=Nat.mul_le_mul_right p R.2.1.isLt
    nlinarith
  have by' : (R.1.2.val+(m+1))*(3*p) ≤ 3*(s*p+b) := by
    have e : R.1.2.val+(m+1)=R.2.2.val+1 := by dsimp [m]; have:=ok.2; omega
    rw [e]
    have h:=Nat.mul_le_mul_right p R.2.2.isLt
    nlinarith
  let charge := fun i j : ℕ => circ f (i*(3*p)+3*b) (j*(3*p)+3*b) (3*l) (3*l)
  have scaled (i : ℕ) : i*(3*p)+3*b=3*(i*p+b) := by ring
  have mass : 6*((∑ q ∈ univ.filter (fun q => inside q R), w q : ℕ):ℤ) =
      ∑ q ∈ univ.filter (fun q => inside q R), charge q.1.val q.2.val := by
    push_cast
    rw [mul_sum]
    exact sum_congr rfl (fun q _ => by simpa only [charge,scaled] using (winds q).symm)
  rw [sum_rectangle R ok] at mass
  have cell:=rectangle_circulation law (show 3*b<3*p by omega) (show 3*p=3*b+3*l by omega)
    R.1.1.val R.1.2.val n m bx by'
  change _ = ∑ u ∈ range (n+1), ∑ v ∈ range (m+1), charge (R.1.1.val+u) (R.1.2.val+v) at cell
  rw [←cell] at mass
  have bound:=rectangle_perimeter f (R.1.1.val*(3*p)+3*b) (R.1.2.val*(3*p)+3*b)
    (n*(3*p)+3*l) (m*(3*p)+3*l)
  rw [←mass] at bound
  change _ ≤ (n+m)*p+2*l
  zify
  push_cast at bound ⊢
  linarith

theorem cover_budget {s} (B : Finset (Box s)) (w cap : Hole s→ℕ) (cost : Box s→ℕ)
    (budget : ∀ q, w q ≤ cap q)
    (one : ∀ R ∈ B, (∑ q ∈ univ.filter (fun q => inside q R), w q) ≤ cost R) :
    (∑ q, w q) ≤ (∑ R ∈ B, cost R) +
      ∑ q ∈ univ.filter (fun q => ∀ R ∈ B, ¬inside q R), cap q := by
  classical
  let outside := fun q => ∀ R ∈ B, ¬inside q R
  have point (q : Hole s) : w q ≤ (∑ R ∈ B, if inside q R then w q else 0) +
      (if outside q then cap q else 0) := by
    by_cases h : outside q
    · rw [ite_eq_left h]
      exact le_trans (budget q) (Nat.le_add_left _ _)
    · rw [ite_eq_right h,add_zero]
      change ¬∀ R ∈ B, ¬inside q R at h
      push Not at h
      obtain ⟨R,hR,hin⟩:=h
      have hv:=single_le_sum (f:=fun R => if inside q R then w q else 0)
        (fun _ _ => Nat.zero_le _) hR
      simpa only [ite_eq_left hin] using hv
  calc
    (∑ q, w q) ≤ ∑ q, ((∑ R ∈ B, if inside q R then w q else 0) +
        (if outside q then cap q else 0)) := sum_le_sum (fun q _ => point q)
    _ = (∑ R ∈ B, ∑ q ∈ univ.filter (fun q => inside q R), w q) +
        ∑ q ∈ univ.filter outside, cap q := by
      rw [sum_add_distrib,sum_comm]
      simp only [sum_filter]
    _ ≤ _ := Nat.add_le_add_right (sum_le_sum one) _

theorem all_cover_bounds {s b l : ℕ} (hl : 0<l) (f : Coloring)
    (law : legal (3*(s*(b+l)+b)) (3*(b+l)) (3*b) f) (w cap : Hole s→ℕ)
    (budget : ∀ q, w q ≤ cap q)
    (winds : ∀ q : Hole s, circ f (3*(q.1.val*(b+l)+b)) (3*(q.2.val*(b+l)+b))
      (3*l) (3*l)=6*(w q:ℤ)) (B : Finset (Box s)) (ok : ∀ R ∈ B, valid R) :
    (∑ q, w q) ≤ (∑ R ∈ B, price (b+l) l R) +
      ∑ q ∈ univ.filter (fun q => ∀ R ∈ B, ¬inside q R), cap q :=
  cover_budget B w cap _ budget (fun R h => box_budget rfl hl law w winds R (ok R h))

end PEqualNP.Outside.L_lib_2310.BoxBounds

namespace PEqualNP.Outside.L_lib_2310.Triple
open PEqualNP.Outside.L_lib_2310 Finset

abbrev Edges := ℕ → ℕ → Bool
def bit (v : Bool) : ℤ := if v then 1 else 0
def tone (a : Fin 3) (rev : Bool) (k : ℕ) : Fin 3 :=
  Fin.ofNat 3 (a.val+k*(if rev then 2 else 1))
def balanced (bottom right top left : Bool) := bit top+bit left=bit bottom+bit right
instance (b r t l : Bool) : Decidable (balanced b r t l) :=
  inferInstanceAs (Decidable (bit t+bit l=bit b+bit r))
def tile (a : Fin 3) (bottom top left : Bool) (x y : ℕ) : Fin 3 :=
  if bottom=top then Fin.ofNat 3 (a.val+x*(if bottom then 2 else 1)+y*(if left then 2 else 1))
  else tone a bottom (min (x+y) (6-(x+y)))

theorem tone_end : ∀ (a : Fin 3) (r : Bool), tone a r 0=a ∧ tone a r 3=a := by decide
theorem tone_step : ∀ (a : Fin 3) (r : Bool) (i : Fin 3),
    tone a r i.val ≠ tone a r (i.val+1) ∧
    step (tone a r i.val) (tone a r (i.val+1))=1-2*bit r := by decide

theorem tile_rim : ∀ (a : Fin 3) (b r t l : Bool), balanced b r t l → ∀ i : Fin 4,
    tile a b t l i.val 0=tone a b i.val ∧ tile a b t l 3 i.val=tone a r i.val ∧
    tile a b t l i.val 3=tone a t i.val ∧ tile a b t l 0 i.val=tone a l i.val := by decide
theorem tile_legal : ∀ (a : Fin 3) (b r t l : Bool), balanced b r t l →
    ∀ (i : Fin 3) (j : Fin 4),
    tile a b t l i.val j.val ≠ tile a b t l (i.val+1) j.val ∧
    tile a b t l j.val i.val ≠ tile a b t l j.val (i.val+1) := by decide

def fine (a : Fin 3) (h v : Edges) (x y : ℕ) : Fin 3 :=
  if x%3=0 then tone a (v (x/3) (y/3)) (y%3)
  else if y%3=0 then tone a (h (x/3) (y/3)) (x%3)
  else tile a (h (x/3) (y/3)) (h (x/3) (y/3+1)) (v (x/3) (y/3)) (x%3) (y%3)

theorem horizontal (a : Fin 3) (h v : Edges) (x y k : ℕ) (hk : k ≤ 3) :
    fine a h v (3*x+k) (3*y)=tone a (h x y) k := by
  have yrem : (3*y)%3=0 := by omega
  have ydiv : (3*y)/3=y := by omega
  by_cases e : k=3
  · subst k
    rw [fine,ite_eq_left (by omega),yrem,(tone_end ..).1,(tone_end ..).2]
  have rem : (3*x+k)%3=k := by omega
  have div : (3*x+k)/3=x := by omega
  by_cases z : k=0
  · subst k
    rw [fine,ite_eq_left rem,yrem,(tone_end ..).1,(tone_end ..).1]
  · rw [fine,rem,ite_eq_right z,ite_eq_left yrem,div,ydiv]

theorem vertical (a : Fin 3) (h v : Edges) (x y k : ℕ) (hk : k ≤ 3) :
    fine a h v (3*x) (3*y+k)=tone a (v x y) k := by
  rw [fine,ite_eq_left (by omega),show (3*x)/3=x by omega]
  by_cases e : k=3
  · subst k
    rw [show (3*y+3)%3=0 by omega,(tone_end ..).1,(tone_end ..).2]
  · rw [show (3*y+k)/3=y by omega,show (3*y+k)%3=k by omega]

def permitted (h v : Edges) (x y : ℕ) :=
  balanced (h x y) (v (x+1) y) (h x (y+1)) (v x y)

theorem tile_glue (a : Fin 3) (h v : Edges) (x y i j : ℕ)
    (hi : i ≤ 3) (hj : j ≤ 3) (ok : permitted h v x y) :
    fine a h v (3*x+i) (3*y+j)=tile a (h x y) (h x (y+1)) (v x y) i j := by
  have ix:=tile_rim a _ _ _ _ ok (⟨i,by omega⟩ : Fin 4)
  have jy:=tile_rim a _ _ _ _ ok (⟨j,by omega⟩ : Fin 4)
  by_cases i0 : i=0
  · subst i
    simpa only [Nat.add_zero] using (vertical a h v x y j hj).trans jy.2.2.2.symm
  by_cases i3 : i=3
  · subst i
    rw [show 3*x+3=3*(x+1) by omega,vertical a h v (x+1) y j hj]
    exact jy.2.1.symm
  by_cases j0 : j=0
  · subst j
    simpa only [Nat.add_zero] using (horizontal a h v x y i hi).trans ix.1.symm
  by_cases j3 : j=3
  · subst j
    rw [show 3*y+3=3*(y+1) by omega,horizontal a h v x (y+1) i hi]
    exact ix.2.2.1.symm
  rw [fine,show (3*x+i)%3=i by omega,ite_eq_right i0,
    show (3*y+j)%3=j by omega,ite_eq_right j0,
    show (3*x+i)/3=x by omega,show (3*y+j)/3=y by omega]

end PEqualNP.Outside.L_lib_2310.Triple

namespace PEqualNP.Outside.L_lib_2310.Triple
open PEqualNP.Outside.L_lib_2310 Finset

theorem ordinary_if_interior {x y p b : ℕ} (hx : x%3≠0) (hy : y%3≠0)
    (keep : mesh (3*p) (3*b) x y) : (x/3)%p<b ∨ (y/3)%p<b := by
  rcases keep with a|a
  · left
    rw [Nat.mod_mul] at a
    omega
  · right
    rw [Nat.mod_mul] at a
    omega

theorem fine_proper {D p b} (a : Fin 3) (h v : Edges)
    (faces : ∀ x<D, ∀ y<D, x%p<b ∨ y%p<b → permitted h v x y) :
    legal (3*D) (3*p) (3*b) (fine a h v) := by
  intro x hx y hy keep
  have ex : 3*(x/3)+x%3=x := by omega
  have ey : 3*(y/3)+y%3=y := by omega
  have ex1 : 3*(x/3)+(x%3+1)=x+1 := by omega
  have ey1 : 3*(y/3)+(y%3+1)=y+1 := by omega
  constructor
  · intro hxb next
    by_cases axis : y%3=0
    · have ypos : 3*(y/3)=y := by omega
      have a0:=horizontal a h v (x/3) (y/3) (x%3) (by omega)
      have a1:=horizontal a h v (x/3) (y/3) (x%3+1) (by omega)
      rw [ex,ypos] at a0
      rw [ex1,ypos] at a1
      rw [a0,a1]
      exact (tone_step a _ (⟨x%3,by omega⟩ : Fin 3)).1
    have ordinary : (x/3)%p<b ∨ (y/3)%p<b := by
      by_cases ox : x%3=0
      · have q:=ordinary_if_interior (x:=x+1) (by omega) axis next
        rwa [show (x+1)/3=x/3 by omega] at q
      · exact ordinary_if_interior ox axis keep
    have ok:=faces (x/3) (by omega) (y/3) (by omega) ordinary
    have a0:=tile_glue a h v (x/3) (y/3) (x%3) (y%3) (by omega) (by omega) ok
    have a1:=tile_glue a h v (x/3) (y/3) (x%3+1) (y%3) (by omega) (by omega) ok
    rw [ex,ey] at a0
    rw [ex1,ey] at a1
    rw [a0,a1]
    exact (tile_legal a _ _ _ _ ok (⟨x%3,by omega⟩ : Fin 3) (⟨y%3,by omega⟩ : Fin 4)).1
  · intro hyb next
    by_cases axis : x%3=0
    · have xpos : 3*(x/3)=x := by omega
      have a0:=vertical a h v (x/3) (y/3) (y%3) (by omega)
      have a1:=vertical a h v (x/3) (y/3) (y%3+1) (by omega)
      rw [xpos,ey] at a0
      rw [xpos,ey1] at a1
      rw [a0,a1]
      exact (tone_step a _ (⟨y%3,by omega⟩ : Fin 3)).1
    have ordinary : (x/3)%p<b ∨ (y/3)%p<b := by
      by_cases oy : y%3=0
      · have q:=ordinary_if_interior (y:=y+1) axis (by omega) next
        rwa [show (y+1)/3=y/3 by omega] at q
      · exact ordinary_if_interior axis oy keep
    have ok:=faces (x/3) (by omega) (y/3) (by omega) ordinary
    have a0:=tile_glue a h v (x/3) (y/3) (x%3) (y%3) (by omega) (by omega) ok
    have a1:=tile_glue a h v (x/3) (y/3) (x%3) (y%3+1) (by omega) (by omega) ok
    rw [ex,ey] at a0
    rw [ex,ey1] at a1
    rw [a0,a1]
    exact (tile_legal a _ _ _ _ ok (⟨y%3,by omega⟩ : Fin 3) (⟨x%3,by omega⟩ : Fin 4)).2

theorem block_x (a : Fin 3) (h v : Edges) (x y : ℕ) :
    east (fine a h v) (3*x) (3*y) 3=3*(1-2*bit (h x y)) := by
  calc
    _ = ∑ _i ∈ range 3, (1-2*bit (h x y)) := by
      unfold east path
      apply sum_congr rfl
      intro i hi
      have lim:=mem_range.mp hi
      change step (fine a h v (3*x+i) (3*y)) (fine a h v (3*x+i+1) (3*y))=_
      rw [show 3*x+i+1=3*x+(i+1) by omega,horizontal a h v x y i (by omega),
        horizontal a h v x y (i+1) (by omega)]
      exact (tone_step a (h x y) (⟨i,lim⟩ : Fin 3)).2
    _ = _ := by simp; ring

theorem block_y (a : Fin 3) (h v : Edges) (x y : ℕ) :
    north (fine a h v) (3*x) (3*y) 3=3*(1-2*bit (v x y)) := by
  calc
    _ = ∑ _i ∈ range 3, (1-2*bit (v x y)) := by
      unfold north path
      apply sum_congr rfl
      intro i hi
      have lim:=mem_range.mp hi
      rw [show 3*y+i+1=3*y+(i+1) by omega,vertical a h v x y i (by omega),
        vertical a h v x y (i+1) (by omega)]
      exact (tone_step a (v x y) (⟨i,lim⟩ : Fin 3)).2
    _ = _ := by simp; ring

theorem side_x (a : Fin 3) (h v : Edges) (x y n : ℕ) :
    east (fine a h v) (3*x) (3*y) (3*n)=∑ i ∈ range n, 3*(1-2*bit (h (x+i) y)) := by
  induction n with
  | zero => simp [east,path]
  | succ n ih =>
    rw [show 3*(n+1)=3*n+3 by omega]
    unfold east
    rw [path_add]
    change east (fine a h v) (3*x) (3*y) (3*n)+east (fine a h v) (3*x+3*n) (3*y) 3=_
    rw [ih,show 3*x+3*n=3*(x+n) by omega,block_x,sum_range_succ]

theorem side_y (a : Fin 3) (h v : Edges) (x y n : ℕ) :
    north (fine a h v) (3*x) (3*y) (3*n)=∑ i ∈ range n, 3*(1-2*bit (v x (y+i))) := by
  induction n with
  | zero => simp [north,path]
  | succ n ih =>
    rw [show 3*(n+1)=3*n+3 by omega]
    unfold north
    rw [path_add]
    change north (fine a h v) (3*x) (3*y) (3*n)+north (fine a h v) (3*x) (3*y+3*n) 3=_
    rw [ih,show 3*y+3*n=3*(y+n) by omega,block_y,sum_range_succ]

def net (h v : Edges) (x y n : ℕ) : ℤ :=
  ∑ i ∈ range n, (bit (h (x+i) (y+n))+bit (v x (y+i))-
    bit (h (x+i) y)-bit (v (x+n) (y+i)))

theorem winding (a : Fin 3) (h v : Edges) (x y n : ℕ) :
    circ (fine a h v) (3*x) (3*y) (3*n) (3*n)=6*net h v x y n := by
  rw [circ,show 3*x+3*n=3*(x+n) by omega,show 3*y+3*n=3*(y+n) by omega,
    side_x,side_y,side_x,side_y]
  simp only [net,mul_sum,←sum_add_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

end PEqualNP.Outside.L_lib_2310.Triple

namespace PEqualNP.Outside.L_lib_2310.Flow
open Finset
open scoped Classical

abbrev Copies {V : Type*} (k : V→ℕ) := (v : V) × Fin (k v)

theorem copies_in {V : Type*} [Fintype V] (k : V→ℕ) (I : Finset V) :
    (univ.filter (fun c : Copies k => c.1∈I)).card=∑ v ∈ I, k v := by
  classical
  rw [card_filter,Fintype.sum_sigma]
  change (∑ v : V, ∑ _ : Fin (k v), if v∈I then 1 else 0)=_
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  have each (v : V) : k v*(if v∈I then 1 else 0)=if v∈I then k v else 0 := by
    by_cases h : v∈I <;> simp [h]
  simp_rw [each]
  rw [←sum_filter]
  congr 1
  ext
  simp

theorem quota_orientation {V E : Type*} [Fintype V] [Fintype E]
    (src dst : E→V) (k : V→ℕ) (total : ∑ v, k v=Fintype.card E)
    (cuts : ∀ I : Finset V, (∑ v ∈ I, k v) ≤
      (univ.filter (fun e => src e∈I ∨ dst e∈I)).card) :
    ∃ flag : E→Bool, ∀ v, (univ.filter (fun e => (if flag e then dst e else src e)=v)).card=k v := by
  classical
  let choices := fun c : Copies k => univ.filter (fun e : E => src e=c.1 ∨ dst e=c.1)
  have hall (S : Finset (Copies k)) : S.card ≤ (S.biUnion choices).card := by
    let I:=S.image Sigma.fst
    have sub : S ⊆ univ.filter (fun c : Copies k => c.1∈I) :=
      fun c hc => mem_filter.mpr ⟨mem_univ _,mem_image_of_mem _ hc⟩
    have adj : univ.filter (fun e => src e∈I ∨ dst e∈I) ⊆ S.biUnion choices := by
      intro e he
      rcases (mem_filter.mp he).2 with h|h
      · obtain ⟨c,hc,ce⟩:=mem_image.mp h
        exact mem_biUnion.mpr ⟨c,hc,mem_filter.mpr ⟨mem_univ _,Or.inl ce.symm⟩⟩
      · obtain ⟨c,hc,ce⟩:=mem_image.mp h
        exact mem_biUnion.mpr ⟨c,hc,mem_filter.mpr ⟨mem_univ _,Or.inr ce.symm⟩⟩
    have count:=card_le_card sub
    rw [copies_in] at count
    exact count.trans ((cuts I).trans (card_le_card adj))
  obtain ⟨f,inj,allowed⟩:=(all_card_le_biUnion_card_iff_existsInjective' choices).mp hall
  have count : Fintype.card (Copies k)=Fintype.card E := by
    simpa only [Copies,Fintype.card_sigma,Fintype.card_fin] using total
  let e : Copies k ≃ E := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,count⟩)
  let flag := fun z => decide (dst z=(e.symm z).1)
  have owner (z : E) : (if flag z then dst z else src z)=(e.symm z).1 := by
    change (if decide (dst z=(e.symm z).1) then dst z else src z)=_
    have adj : src z=(e.symm z).1 ∨ dst z=(e.symm z).1 := by
      have hv:=(mem_filter.mp (allowed (e.symm z))).2
      change src (e (e.symm z))=(e.symm z).1 ∨ dst (e (e.symm z))=(e.symm z).1 at hv
      simpa only [Equiv.apply_symm_apply] using hv
    by_cases h : dst z=(e.symm z).1
    · simp [h]
    · simpa only [decide_eq_false h,Bool.false_eq_true,ite_false] using adj.resolve_right h
  refine ⟨flag,fun vertex => ?_⟩
  simp_rw [owner]
  have seteq : univ.filter (fun z : E => (e.symm z).1=vertex) =
      (univ.filter (fun c : Copies k => c.1∈({vertex}:Finset V))).image e := by
    ext z
    constructor
    · intro hz
      exact mem_image.mpr ⟨e.symm z,mem_filter.mpr ⟨mem_univ _,mem_singleton.mpr (mem_filter.mp hz).2⟩,
        e.apply_symm_apply z⟩
    · intro hz
      obtain ⟨c,hc,rfl⟩:=mem_image.mp hz
      have v : c.1=vertex := mem_singleton.mp (mem_filter.mp hc).2
      exact mem_filter.mpr ⟨mem_univ _,by simpa only [Equiv.symm_apply_apply] using v⟩
  rw [seteq,card_image_of_injective _ e.injective,copies_in,sum_singleton]

end PEqualNP.Outside.L_lib_2310.Flow

namespace PEqualNP.Outside.L_lib_2310.Flow
open Finset
open scoped Classical

noncomputable def countAt {V E : Type*} [Fintype E] (owner : E→V) (v : V) :=
  (univ.filter (fun e => owner e=v)).card
noncomputable def entering {V E : Type*} [Fintype E] (src dst : E→V) (I : Finset V) :=
  (univ.filter (fun e => src e∉I ∧ dst e∈I)).card

theorem count_in {V E : Type*} [Fintype V] [Fintype E] (owner : E→V) (I : Finset V) :
    (∑ v ∈ I, countAt owner v)=(univ.filter (fun e => owner e∈I)).card := by
  classical
  simp only [countAt,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  simp

theorem neighboring {V E : Type*} [Fintype E] (src dst : E→V) (I : Finset V) :
    (univ.filter (fun e => src e∈I ∨ dst e∈I)).card =
      (univ.filter (fun e => src e∈I)).card+entering src dst I := by
  classical
  simp only [entering,card_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases hs : src e∈I <;> by_cases hd : dst e∈I <;> simp [hs,hd]

theorem integer_flow {V E : Type*} [Fintype V] [Fintype E] (src dst : E→V)
    (d : V→ℤ) (zero : ∑ v, d v=0)
    (cuts : ∀ I : Finset V, (∑ v ∈ I, d v) ≤ (entering src dst I:ℤ)) :
    ∃ flag : E→Bool, ∀ v, (countAt (fun e => if flag e then dst e else src e) v:ℤ) -
      (countAt src v:ℤ)=d v := by
  classical
  have nonneg (v : V) : 0 ≤ (countAt src v:ℤ)+d v := by
    let I:Finset V:=univ.erase v
    have sum:=sum_erase_add univ d (mem_univ v)
    change (∑ a ∈ I, d a)+d v=∑ a, d a at sum
    rw [zero] at sum
    have incl : univ.filter (fun e => src e∉I ∧ dst e∈I) ⊆
        univ.filter (fun e => src e=v) := by
      intro e he
      have hs:=(mem_filter.mp he).2.1
      have eq : src e=v := by simpa [I] using hs
      exact mem_filter.mpr ⟨mem_univ _,eq⟩
    have le : entering src dst I ≤ countAt src v := card_le_card incl
    have c:=cuts I
    omega
  let k:=fun v => ((countAt src v:ℤ)+d v).toNat
  have cast (v : V) : (k v:ℤ)=(countAt src v:ℤ)+d v := Int.toNat_of_nonneg (nonneg v)
  have total : ∑ v, k v=Fintype.card E := by
    have ct:=count_in src univ
    simp at ct
    zify
    simp only [cast,sum_add_distrib,zero,add_zero,←Nat.cast_sum,ct]
  have hall (I : Finset V) : (∑ v ∈ I, k v) ≤ (univ.filter (fun e => src e∈I ∨ dst e∈I)).card := by
    rw [neighboring]
    zify
    simp only [cast,sum_add_distrib,←Nat.cast_sum,count_in]
    have cut:=cuts I
    omega
  obtain ⟨flag,counts⟩:=quota_orientation src dst k total hall
  refine ⟨flag,fun v => ?_⟩
  rw [show countAt (fun e => if flag e then dst e else src e) v=k v from counts v,cast]
  omega

end PEqualNP.Outside.L_lib_2310.Flow

namespace PEqualNP.Outside.L_lib_2310.Plane
open Finset
open scoped Classical

abbrev Point := ℤ × ℤ
def west (p : Point) : Point := (p.1-1,p.2)
def above (p : Point) : Point := (p.1,p.2+1)
noncomputable def border (S : Finset Point) (neighbor : Point→Point) :=
  S.filter (fun q => neighbor q∉S)
noncomputable def perimeter (S : Finset Point) :=
  (border S west).card+(border S above).card

theorem projection_cost (S : Finset Point) :
    (S.image Prod.fst).card+(S.image Prod.snd).card ≤ perimeter S := by
  classical
  have cols : S.image Prod.fst ⊆ (border S above).image Prod.fst := by
    intro x hx
    obtain ⟨q,hq,eq⟩:=mem_image.mp hx
    let line:=S.filter (fun p => p.1=x)
    have nonempty : line.Nonempty := ⟨q,mem_filter.mpr ⟨hq,eq⟩⟩
    obtain ⟨a,ha,maximal⟩:=exists_max_image line Prod.snd nonempty
    obtain ⟨inS,atX⟩:=mem_filter.mp ha
    refine mem_image.mpr ⟨a,mem_filter.mpr ⟨inS,?_⟩,atX⟩
    intro hn
    have next : above a∈line := mem_filter.mpr ⟨hn,atX⟩
    have le:=maximal _ next
    change a.2+1 ≤ a.2 at le
    omega
  have rows : S.image Prod.snd ⊆ (border S west).image Prod.snd := by
    intro y hy
    obtain ⟨q,hq,eq⟩:=mem_image.mp hy
    let line:=S.filter (fun p => p.2=y)
    have nonempty : line.Nonempty := ⟨q,mem_filter.mpr ⟨hq,eq⟩⟩
    obtain ⟨a,ha,minimal⟩:=exists_min_image line Prod.fst nonempty
    obtain ⟨inS,atY⟩:=mem_filter.mp ha
    refine mem_image.mpr ⟨a,mem_filter.mpr ⟨inS,?_⟩,atY⟩
    intro hn
    have next : west a∈line := mem_filter.mpr ⟨hn,atY⟩
    have le:=minimal _ next
    change a.1 ≤ a.1-1 at le
    omega
  have c:=(card_le_card cols).trans card_image_le
  have r:=(card_le_card rows).trans card_image_le
  unfold perimeter
  omega

theorem split_border (A B : Finset Point) (shift : Point→Point)
    (dis : Disjoint A B) (ab : ∀ q∈A, shift q∉B) (ba : ∀ q∈B, shift q∉A) :
    (border (A∪B) shift).card = (border A shift).card+(border B shift).card := by
  classical
  have eq : border (A∪B) shift=border A shift ∪border B shift := by
    ext q
    simp only [border,mem_filter,mem_union,not_or]
    constructor
    · rintro ⟨(a|b),na,nb⟩
      · exact Or.inl ⟨a,na⟩
      · exact Or.inr ⟨b,nb⟩
    · rintro (⟨a,na⟩|⟨b,nb⟩)
      · exact ⟨Or.inl a,na,ab q a⟩
      · exact ⟨Or.inr b,ba q b,nb⟩
  have dj : Disjoint (border A shift) (border B shift) :=
    dis.mono (filter_subset ..) (filter_subset ..)
  rw [eq,card_union_of_disjoint dj]

theorem gap_split (S : Finset Point) (axis : Point→ℤ) (k : ℤ)
    (west_step : ∀ q, axis q-1 ≤ axis (west q) ∧ axis (west q) ≤ axis q+1)
    (north_step : ∀ q, axis q-1 ≤ axis (above q) ∧ axis (above q) ≤ axis q+1)
    (gap : ∀ q∈S, axis q≠k) :
    perimeter S = perimeter (S.filter (fun q => axis q<k))+
      perimeter (S.filter (fun q => k<axis q)) := by
  classical
  let A:=S.filter (fun q => axis q<k)
  let B:=S.filter (fun q => k<axis q)
  have partition : A∪B=S := by
    ext q
    simp only [A,B,mem_union,mem_filter]
    constructor
    · rintro (⟨h,_⟩|⟨h,_⟩) <;> exact h
    · intro h
      rcases lt_or_gt_of_ne (gap q h) with hq|hq
      · exact Or.inl ⟨h,hq⟩
      · exact Or.inr ⟨h,hq⟩
  have dis : Disjoint A B := by
    apply disjoint_left.mpr
    intro q hA hB
    exact (not_lt_of_gt (mem_filter.mp hA).2) (mem_filter.mp hB).2
  have split (shift : Point→Point) (step : ∀ q, axis q-1 ≤ axis (shift q) ∧ axis (shift q) ≤ axis q+1) :
      (border S shift).card=(border A shift).card+(border B shift).card := by
    rw [←partition]
    apply split_border _ _ _ dis
    · intro q hA hn
      have qa:=(mem_filter.mp hA).2
      have qb:=(mem_filter.mp hn).2
      have h:=step q
      omega
    · intro q hB hn
      have qa:=(mem_filter.mp hB).2
      have qb:=(mem_filter.mp hn).2
      have h:=step q
      omega
  change perimeter S=perimeter A+perimeter B
  unfold perimeter
  rw [split west west_step,split above north_step]
  omega

end PEqualNP.Outside.L_lib_2310.Plane

namespace PEqualNP.Outside.L_lib_2310.Plane
open PEqualNP.Outside.L_lib_2310.BoxBounds Finset
open scoped Classical

def coord {α : Type*} (axis : Bool) (q : α × α) := if axis then q.2 else q.1
def start {s} (p b : ℕ) (i : Fin s) : ℤ := (i.val:ℤ)*p+b
def span {s} (p b l : ℕ) (i : Fin s) := Ico (start p b i) (start p b i+l)
def patch {s} (p b l : ℕ) (q : Hole s) : Finset Point := span p b l q.1 ×ˢ span p b l q.2

theorem patch_axis {s p b l} (q : Hole s) (axis : Bool) {x : Point} (hx : x∈patch p b l q) :
    coord axis x∈span p b l (coord axis q) := by
  cases axis
  · exact (mem_product.mp hx).1
  · exact (mem_product.mp hx).2

theorem axis_witness {s p b l} (hl : 0<l) (q : Hole s) (axis : Bool) {k : ℤ}
    (hk : k∈span p b l (coord axis q)) : ∃ x∈patch p b l q, coord axis x=k := by
  have lo (a : Fin s) : start p b a∈span p b l a := mem_Ico.mpr ⟨le_refl _,by omega⟩
  cases axis
  · exact ⟨(k,start p b q.2),mem_product.mpr ⟨hk,lo _⟩,rfl⟩
  · exact ⟨(start p b q.1,k),mem_product.mpr ⟨lo _,hk⟩,rfl⟩

def Filled (S : Finset Point) := ∀ axis : Bool, ∀ k : ℤ, ∀ a∈S, ∀ c∈S,
  coord axis a ≤ k → k ≤ coord axis c → k∈S.image (coord axis)

def Covers {s} (H : Finset (Hole s)) (B : Finset (Box s)) :=
  (∀ R∈B, valid R) ∧ ∀ q∈H, ∃ R∈B, inside q R

theorem full_box {s p b l} (hl : 0<l) (H : Finset (Hole s)) (hH : H.Nonempty)
    (S : Finset Point) (contained : ∀ q∈H, patch p b l q ⊆ S) (filled : Filled S) :
    ∃ R : Box s, Covers H {R} ∧ price p l R ≤ perimeter S := by
  classical
  let values:=fun axis : Bool => H.image (coord axis)
  have ne (ax : Bool) : (values ax).Nonempty := hH.image _
  let lo:=fun ax => (values ax).min' (ne ax)
  let hi:=fun ax => (values ax).max' (ne ax)
  have ordered (ax) : lo ax ≤ hi ax := min'_le _ _ (max'_mem _ _)
  have low (ax q) (hq:q∈H) : lo ax ≤ coord ax q := min'_le _ _ (mem_image_of_mem _ hq)
  have high (ax q) (hq:q∈H) : coord ax q ≤ hi ax := le_max' _ _ (mem_image_of_mem _ hq)
  let R : Box s:=((lo false,lo true),(hi false,hi true))
  have validR : valid R := ⟨ordered false,ordered true⟩
  have insideR (q) (hq : q∈H) : inside q R :=
    ⟨⟨low false q hq,high false q hq⟩,⟨low true q hq,high true q hq⟩⟩
  refine ⟨R,⟨fun r hr => (mem_singleton.mp hr) ▸ validR,fun q hq => ⟨R,mem_singleton_self _,insideR q hq⟩⟩,?_⟩
  have axis_size (ax : Bool) : ((hi ax).val-(lo ax).val)*p+l ≤ (S.image (coord ax)).card := by
    have get (k : ℤ) (a : Fin s) (ha : a∈values ax) (hk : k∈span p b l a) :
        ∃ x∈S, coord ax x=k := by
      obtain ⟨q,hq,eq⟩:=mem_image.mp ha
      rw [←eq] at hk
      obtain ⟨x,hx,atK⟩:=axis_witness hl q ax hk
      exact ⟨x,contained q hq hx,atK⟩
    have a:=get (start p b (lo ax)) (lo ax) (min'_mem _ _) (mem_Ico.mpr ⟨le_refl _,by omega⟩)
    have c:=get (start p b (hi ax)+l-1) (hi ax) (max'_mem _ _) (mem_Ico.mpr ⟨by omega,by omega⟩)
    obtain ⟨a,ha,ea⟩:=a
    obtain ⟨c,hc,ec⟩:=c
    have interval : Ico (start p b (lo ax)) (start p b (hi ax)+l) ⊆ S.image (coord ax) := by
      intro k hk
      obtain ⟨lk,kh⟩:=mem_Ico.mp hk
      exact filled ax k a ha c hc (by omega) (by omega)
    have order : (lo ax).val ≤ (hi ax).val := ordered ax
    have hstart : start p b (lo ax) ≤ start p b (hi ax)+l := by
      have mul : ((lo ax).val:ℤ)*p ≤ ((hi ax).val:ℤ)*p := by
        exact_mod_cast Nat.mul_le_mul_right p order
      unfold start
      omega
    have count:=card_le_card interval
    zify at count ⊢
    rw [Int.card_Ico_of_le _ _ hstart] at count
    rw [Nat.cast_sub order]
    unfold start at count
    linarith
  have x:=axis_size false
  have y:=axis_size true
  change _ ≤ (S.image Prod.fst).card at x
  change _ ≤ (S.image Prod.snd).card at y
  have budget:=projection_cost S
  change ((hi false).val-(lo false).val + ((hi true).val-(lo true).val))*p+2*l ≤ _
  rw [Nat.add_mul]
  omega

theorem cover_region {s p b l} (hl : 0<l) (S : Finset Point) (H : Finset (Hole s))
    (contained : ∀ q∈H, patch p b l q ⊆ S) :
    ∃ B : Finset (Box s), Covers H B ∧ (∑ R ∈ B, price p l R) ≤ perimeter S := by
  classical
  induction S using Finset.strongInductionOn generalizing H with
  | _ S ih =>
    by_cases empty : H.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp empty]
      exact ⟨∅,by simp [Covers],by simp⟩
    by_cases filled : Filled S
    · obtain ⟨R,cov,cost⟩:=full_box hl H empty S contained filled
      exact ⟨{R},cov,by simpa only [sum_singleton] using cost⟩
    change ¬∀ ax : Bool, ∀ k : ℤ, ∀ a∈S, ∀ c∈S,
      coord ax a ≤ k → k ≤ coord ax c → k∈S.image (coord ax) at filled
    push Not at filled
    obtain ⟨ax,k,a,ha,c,hc,lk,kh,miss⟩:=filled
    have gap (q : Point) (hq : q∈S) : coord ax q≠k := by
      intro eq
      exact miss (mem_image.mpr ⟨q,hq,eq⟩)
    let A:=S.filter (fun q => coord ax q<k)
    let C:=S.filter (fun q => k<coord ax q)
    have smallA : A ⊂ S := (ssubset_iff_of_subset (filter_subset ..)).mpr
      ⟨c,hc,fun h => (not_lt_of_ge kh) (mem_filter.mp h).2⟩
    have smallC : C ⊂ S := (ssubset_iff_of_subset (filter_subset ..)).mpr
      ⟨a,ha,fun h => (not_lt_of_ge lk) (mem_filter.mp h).2⟩
    let leftH := fun q : Hole s => start p b (coord ax q)+l ≤ k
    have right_start (q : Hole s) (hq : q∈H) (side : ¬leftH q) : k<start p b (coord ax q) := by
      by_contra! le
      have hk : k∈span p b l (coord ax q) := mem_Ico.mpr ⟨le,lt_of_not_ge side⟩
      obtain ⟨u,hu,eq⟩:=axis_witness hl q ax hk
      exact gap u (contained q hq hu) eq
    have inA (q) (hq : q∈H.filter leftH) : patch p b l q ⊆ A := by
      obtain ⟨qH,left⟩:=mem_filter.mp hq
      intro u hu
      exact mem_filter.mpr ⟨contained q qH hu,lt_of_lt_of_le (mem_Ico.mp (patch_axis q ax hu)).2 left⟩
    have inC (q) (hq : q∈H.filter (fun q => ¬leftH q)) : patch p b l q ⊆ C := by
      obtain ⟨qH,right⟩:=mem_filter.mp hq
      intro u hu
      exact mem_filter.mpr ⟨contained q qH hu,lt_of_lt_of_le (right_start q qH right)
        (mem_Ico.mp (patch_axis q ax hu)).1⟩
    obtain ⟨B,uB,cB⟩:=ih A smallA _ inA
    obtain ⟨T,uT,cT⟩:=ih C smallC _ inC
    refine ⟨B∪T,⟨?_,?_⟩,?_⟩
    · intro R hR
      rcases mem_union.mp hR with h|h
      · exact uB.1 R h
      · exact uT.1 R h
    · intro q hq
      by_cases side : leftH q
      · obtain ⟨R,hR,inR⟩:=uB.2 q (mem_filter.mpr ⟨hq,side⟩)
        exact ⟨R,mem_union_left _ hR,inR⟩
      · obtain ⟨R,hR,inR⟩:=uT.2 q (mem_filter.mpr ⟨hq,side⟩)
        exact ⟨R,mem_union_right _ hR,inR⟩
    · have parts:=gap_split S (coord ax) k
        (by intro q; cases ax <;> simp [coord,west]; omega)
        (by intro q; cases ax <;> simp [coord,above]; omega) gap
      change perimeter S=perimeter A+perimeter C at parts
      have union:=sum_union_inter (s₁:=B) (s₂:=T) (f:=price p l)
      omega

end PEqualNP.Outside.L_lib_2310.Plane

namespace PEqualNP.Outside.L_lib_2310.Dual
open PEqualNP.Outside.L_lib_2310.BoxBounds Plane Finset
open scoped Classical

def cells (D : ℕ) : Finset Point := Ico (0:ℤ) D ×ˢ Ico (0:ℤ) D
abbrev Vertex (D s : ℕ) := (cells D) ⊕ ((Hole s) ⊕ Bool)
def outer {D s} : Vertex D s := Sum.inr (Sum.inr false)
def drain {D s} : Vertex D s := Sum.inr (Sum.inr true)
def hole {D s} (q : Hole s) : Vertex D s := Sum.inr (Sum.inl q)
def ordinary {D s} (z : cells D) : Vertex D s := Sum.inl z

theorem span_index {s p b l : ℕ} (hp : p=b+l) {i : Fin s} {k : ℤ} (hk : k∈span p b l i) :
    i.val*p+b ≤ k.toNat ∧ k.toNat < (i.val+1)*p := by
  obtain ⟨lo,hi⟩:=mem_Ico.mp hk
  unfold start at lo hi
  have nn : 0 ≤ k := le_trans (by positivity) lo
  rw [Nat.add_mul,one_mul]
  zify
  rw [Int.toNat_of_nonneg nn]
  have eq : (p:ℤ)=(b:ℤ)+l := by exact_mod_cast hp
  omega

theorem span_unique {s p b l : ℕ} (hp : p=b+l) {i j : Fin s} {k : ℤ}
    (hi : k∈span p b l i) (hj : k∈span p b l j) : i=j := by
  have a:=span_index hp hi
  have c:=span_index hp hj
  apply Fin.ext
  by_contra! ne
  rcases lt_or_gt_of_ne ne with h|h
  · have le : (i.val+1)*p ≤ j.val*p := Nat.mul_le_mul_right p h
    omega
  · have le : (j.val+1)*p ≤ i.val*p := Nat.mul_le_mul_right p h
    omega

theorem patch_unique {s p b l} (hp : p=b+l) {z : Point} {q r : Hole s}
    (hq : z∈patch p b l q) (hr : z∈patch p b l r) : q=r := by
  exact Prod.ext (span_unique hp (mem_product.mp hq).1 (mem_product.mp hr).1)
    (span_unique hp (mem_product.mp hq).2 (mem_product.mp hr).2)

theorem patch_subset {s p b l} (hp : p=b+l) (q : Hole s) : patch p b l q ⊆ cells (s*p+b) := by
  intro z hz
  have lim {i : Fin s} {k : ℤ} (hk : k∈span p b l i) : k∈Ico (0:ℤ) (s*p+b:ℕ) := by
    have a:=span_index hp hk
    have m : (i.val+1)*p ≤ s*p := Nat.mul_le_mul_right p i.isLt
    have pos:=(mem_Ico.mp hk).1
    unfold start at pos
    exact mem_Ico.mpr ⟨le_trans (by positivity) pos,by omega⟩
  exact mem_product.mpr ⟨lim (mem_product.mp hz).1,lim (mem_product.mp hz).2⟩

noncomputable def face (s p b l D : ℕ) (z : Point) : Vertex D s :=
  if hz : z∈cells D then
    if h : ∃ q : Hole s, z∈patch p b l q then hole h.choose else ordinary ⟨z,hz⟩
  else outer

theorem face_of_mem {s p b l} (hp : p=b+l) {q : Hole s} {z : Point}
    (hz : z∈patch p b l q) : face s p b l (s*p+b) z=hole q := by
  have he : ∃ r : Hole s, z∈patch p b l r := ⟨q,hz⟩
  rw [face,dite_eq_left (patch_subset hp q hz),dite_eq_left he,patch_unique hp he.choose_spec hz]

theorem hole_iff {s p b l} (hp : p=b+l) (q : Hole s) (z : Point) :
    face s p b l (s*p+b) z=hole q ↔ z∈patch p b l q := by
  refine ⟨?_,face_of_mem hp⟩
  intro e
  unfold face at e
  split at e
  · split at e
    · rename_i ex
      have eq : ex.choose=q := by simpa only [hole,Sum.inr.injEq,Sum.inl.injEq] using e
      exact eq ▸ ex.choose_spec
    · contradiction
  · simp [outer,hole] at e

theorem residue {s p b l x : ℕ} (hp : p=b+l) {i : Fin s} (h : (x:ℤ)∈span p b l i) :
    b ≤ x%p := by
  have a:=span_index hp h
  simp only [Int.toNat_natCast] at a
  have low : i.val*p ≤ x := by omega
  let k:=x-i.val*p
  have val : x=i.val*p+k := by dsimp [k]; omega
  have bound : k<p := by rw [Nat.add_mul,one_mul] at a; dsimp [k]; omega
  rw [val,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt bound]
  dsimp [k]
  omega

theorem ordinary_iff {s p b l D x y : ℕ} (hp : p=b+l) (hx : x<D) (hy : y<D)
    (openCell : x%p<b ∨ y%p<b) :
    ∃ u : cells D, ∀ z : Point, face s p b l D z=ordinary u ↔ z=((x:ℤ),(y:ℤ)) := by
  let t : Point:=((x:ℤ),(y:ℤ))
  have inside : t∈cells D := mem_product.mpr
    ⟨mem_Ico.mpr ⟨by dsimp [t]; omega,by dsimp [t]; omega⟩,
     mem_Ico.mpr ⟨by dsimp [t]; omega,by dsimp [t]; omega⟩⟩
  have missing : ¬∃ q : Hole s, t∈patch p b l q := by
    rintro ⟨q,hq⟩
    have xm:=residue hp (x:=x) (mem_product.mp hq).1
    have ym:=residue hp (x:=y) (mem_product.mp hq).2
    omega
  refine ⟨⟨t,inside⟩,fun z => ⟨?_,?_⟩⟩
  · intro e
    unfold face at e
    split at e
    · split at e
      · contradiction
      · have eq := Sum.inl.inj e
        exact congrArg Subtype.val eq
    · contradiction
  · rintro rfl
    change face s p b l D t=_
    rw [face,dite_eq_left inside,dite_eq_right missing]

def prev (ax : Bool) (z : Point) := if ax then above z else west z
def nextCell (ax : Bool) (z : Point) : Point := if ax then (z.1,z.2-1) else (z.1+1,z.2)
theorem prev_next (ax : Bool) (z : Point) : prev ax (nextCell ax z)=z := by
  cases ax <;> simp [prev,nextCell,west,above]
theorem next_prev (ax : Bool) (z : Point) : nextCell ax (prev ax z)=z := by
  cases ax <;> simp [prev,nextCell,west,above]
def positions (D : ℕ) (ax : Bool) := cells D ∪ (cells D).image (nextCell ax)
abbrev Physical (D : ℕ) := (ax : Bool) × (positions D ax)
abbrev Arc {s : ℕ} (D : ℕ) (cap : Hole s→ℕ) := Physical D ⊕ Flow.Copies cap

noncomputable def source {s} (p b l D : ℕ) (cap : Hole s→ℕ) : Arc D cap → Vertex D s
  | Sum.inl ⟨ax,u⟩ => face s p b l D (prev ax u.1)
  | Sum.inr c => hole c.1
noncomputable def target {s} (p b l D : ℕ) (cap : Hole s→ℕ) : Arc D cap → Vertex D s
  | Sum.inl ⟨_,u⟩ => face s p b l D u.1
  | Sum.inr _ => drain

end PEqualNP.Outside.L_lib_2310.Dual

namespace PEqualNP.Outside.L_lib_2310.Dual
open PEqualNP.Outside.L_lib_2310.BoxBounds Plane Flow Finset
open scoped Classical

theorem canonical_if {α : Sort u} {P : Prop} [d : Decidable P] (a b : α) :
    @ite α P d a b = @ite α P (Classical.propDecidable P) a b := by
  rw [Subsingleton.elim d (Classical.propDecidable P)]

noncomputable def crossing {s D} (p b l : ℕ) (I : Finset (Vertex D s)) (ax : Bool) :=
  univ.filter (fun u : positions D ax => face s p b l D (prev ax u.1)∉I ∧ face s p b l D u.1∈I)

theorem count_entering {s D} (p b l : ℕ) (cap : Hole s→ℕ) (I : Finset (Vertex D s))
    (hd : drain∈I) : entering (source p b l D cap) (target p b l D cap) I =
      ((crossing p b l I false).card+(crossing p b l I true).card) +
      ∑ q ∈ univ.filter (fun q => hole q∉I), cap q := by
  classical
  unfold entering
  rw [card_filter,Fintype.sum_sum_type]
  apply congrArg₂ (·+·)
  · rw [Fintype.sum_sigma,Fintype.sum_bool]
    simp only [crossing,card_filter,source,target,canonical_if]
    rw [add_comm]
    apply congrArg₂ (·+·) <;> apply sum_congr (by ext; simp) <;> intro z _ <;> congr 1
  · rw [Fintype.sum_sigma,sum_filter]
    simp only [source,target,hd,and_true,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    apply sum_congr rfl
    intro q _
    by_cases h : hole q∈I <;> simp [h]

def Bounds {s} (p l : ℕ) (cap : Hole s→ℕ) (t : ℕ) :=
  ∀ B : Finset (Box s), (∀ R∈B, valid R) → t ≤ (∑ R ∈ B, price p l R) +
      ∑ q ∈ univ.filter (fun q => ∀ R∈B, ¬inside q R), cap q

theorem grid_cut {s p b l t} (hp : p=b+l) (hl : 0<l) (cap : Hole s→ℕ)
    (bounds : Bounds p l cap t) (I : Finset (Vertex (s*p+b) s)) (hd : drain∈I) (ho : outer∉I) :
    t ≤ entering (source p b l (s*p+b) cap) (target p b l (s*p+b) cap) I := by
  classical
  let D:=s*p+b
  let S:=(cells D).filter (fun z => face s p b l D z∈I)
  let H:=univ.filter (fun q : Hole s => hole q∈I)
  have region (z : Point) : z∈S ↔ face s p b l D z∈I := by
    constructor
    · exact fun h => (mem_filter.mp h).2
    · intro h
      by_cases k : z∈cells D
      · exact mem_filter.mpr ⟨k,h⟩
      · exact (ho (by simpa only [face,dite_eq_right k] using h)).elim
  have contains (q) (hq : q∈H) : patch p b l q ⊆ S := by
    intro z hz
    exact (region z).mpr (by rw [face_of_mem hp hz]; exact (mem_filter.mp hq).2)
  obtain ⟨B,covers,priceBound⟩:=cover_region hl S H contains
  have upper:=bounds B covers.1
  have capBound : (∑ q ∈ univ.filter (fun q => ∀ R∈B, ¬inside q R), cap q) ≤
      ∑ q ∈ univ.filter (fun q => hole q∉I), cap q := by
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
    intro q hq
    refine mem_filter.mpr ⟨mem_univ _,fun h => ?_⟩
    obtain ⟨R,hR,insideR⟩:=covers.2 q (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact (mem_filter.mp hq).2 R hR insideR
  have per (ax : Bool) : (border S (prev ax)).card ≤ (crossing p b l I ax).card := by
    have incl : border S (prev ax) ⊆ (crossing p b l I ax).image Subtype.val := by
      intro z hz
      obtain ⟨zS,miss⟩:=mem_filter.mp hz
      have pos : z∈positions D ax := mem_union_left _ (mem_filter.mp zS).1
      refine mem_image.mpr ⟨⟨z,pos⟩,mem_filter.mpr ⟨mem_univ _,?_,(region z).mp zS⟩,rfl⟩
      exact fun h => miss ((region _).mpr h)
    exact (card_le_card incl).trans card_image_le
  have a:=per false
  have c:=per true
  change (border S west).card ≤ _ at a
  change (border S above).card ≤ _ at c
  unfold perimeter at priceBound
  rw [count_entering _ _ _ _ _ hd]
  omega

def imbalance {D s} (t : ℕ) (v : Vertex D s) : ℤ :=
  (if v=drain then (t:ℤ) else 0)-(if v=outer then (t:ℤ) else 0)

theorem grid_flow {s p b l t} (hp : p=b+l) (hl : 0<l) (cap : Hole s→ℕ) (bounds : Bounds p l cap t) :
    ∃ f : Arc (s*p+b) cap → Bool, ∀ v, (countAt (fun e => if f e then target p b l (s*p+b) cap e
        else source p b l (s*p+b) cap e) v:ℤ) - (countAt (source p b l (s*p+b) cap) v:ℤ)=imbalance t v := by
  classical
  apply integer_flow
  · simp [imbalance,sum_sub_distrib]
  · intro I
    simp only [imbalance,sum_sub_distrib,sum_ite_eq']
    by_cases d : drain∈I <;> by_cases o : outer∈I <;> simp [d,o]
    exact_mod_cast grid_cut hp hl cap bounds I d o

end PEqualNP.Outside.L_lib_2310.Dual

namespace PEqualNP.Outside.L_lib_2310.Dual
open PEqualNP.Outside.L_lib_2310.BoxBounds Plane Triple Finset
open scoped Classical

theorem region_sum {D} (T : Finset Point) (within : T ⊆ cells D) (ax : Bool) (A : Point→ℤ) :
    (∑ u : positions D ax, ((if u.1∈T then A u.1 else 0)-
      (if prev ax u.1∈T then A u.1 else 0))) =
      ∑ z ∈ T, (A z-A (nextCell ax z)) := by
  classical
  let P:=positions D ax
  have first : P.filter (fun z => z∈T)=T := by
    ext z
    exact ⟨fun hz => (mem_filter.mp hz).2,fun hz => mem_filter.mpr ⟨mem_union_left _ (within hz),hz⟩⟩
  have last : P.filter (fun z => prev ax z∈T)=T.image (nextCell ax) := by
    ext z
    constructor
    · intro hz
      exact mem_image.mpr ⟨prev ax z,(mem_filter.mp hz).2,next_prev ax z⟩
    · intro hz
      obtain ⟨u,hu,rfl⟩:=mem_image.mp hz
      exact mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem _ (within hu)),by rwa [prev_next]⟩
  have inj : Function.Injective (nextCell ax) := fun a b he => by
    simpa only [prev_next] using congrArg (prev ax) he
  rw [sum_coe_sort P (fun z => (if z∈T then A z else 0)-(if prev ax z∈T then A z else 0))]
  rw [sum_sub_distrib,←sum_filter,←sum_filter,first,last,
    sum_image (fun _ _ _ _ eq => inj eq),sum_sub_distrib]

def rise (A : Bool→Point→ℤ) (z : Point) :=
  (A true z-A true (nextCell true z))+(A false z-A false (nextCell false z))

theorem boundary_sum {D} (T : Finset Point) (within : T ⊆ cells D) (A : Bool→Point→ℤ) :
    (∑ ax : Bool, ∑ u : positions D ax, ((if u.1∈T then A ax u.1 else 0)-
      (if prev ax u.1∈T then A ax u.1 else 0))) = ∑ z ∈ T, rise A z := by
  simp only [region_sum T within,Fintype.sum_bool,rise,sum_add_distrib]

theorem shifted_span {s} (p b l : ℕ) (i : Fin s) (g : ℤ→ℤ) :
    (∑ a ∈ span p b l i, g a) = ∑ k ∈ range l, g (start p b i+k) := by
  classical
  have eq : span p b l i=(range l).image (fun k : ℕ => start p b i+(k:ℤ)) := by
    ext z
    constructor
    · intro hz
      obtain ⟨lo,hi⟩:=mem_Ico.mp hz
      refine mem_image.mpr ⟨(z-start p b i).toNat,mem_range.mpr (by omega),by omega⟩
    · intro hz
      obtain ⟨k,hk,rfl⟩:=mem_image.mp hz
      have hk':=mem_range.mp hk
      exact mem_Ico.mpr ⟨by omega,by omega⟩
  rw [eq,sum_image]
  intro a _ c _ eq
  change start p b i+(a:ℤ)=start p b i+(c:ℤ) at eq
  omega

theorem telescope (F : ℤ→ℤ) (a : ℤ) (n : ℕ) :
    ∑ k ∈ range n, (F (a+k)-F (a+k-1))=F (a+n-1)-F (a-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.cast_succ]
    rw [show a+((n:ℤ)+1)-1=a+n by ring]
    ring

theorem telescope_right (F : ℤ→ℤ) (a : ℤ) (n : ℕ) :
    ∑ k ∈ range n, (F (a+k)-F (a+k+1))=F a-F (a+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.cast_succ,←add_assoc]
    ring

theorem patch_flux {s} (p b l : ℕ) (q : Hole s) (A : Bool→Point→ℤ) :
    (∑ z ∈ patch p b l q, rise A z) =
      ∑ i ∈ range l, (A true (start p b q.1+i,start p b q.2+l-1)+A false (start p b q.1,start p b q.2+i)-
        A true (start p b q.1+i,start p b q.2-1)-A false (start p b q.1+l,start p b q.2+i)) := by
  classical
  rw [patch,sum_product]
  simp only [rise,nextCell,Bool.false_eq_true,ite_false,ite_true,sum_add_distrib]
  simp_rw [shifted_span]
  rw [sum_comm (s:=range l) (t:=range l) (f:=fun (i j : ℕ) =>
    A false (start p b q.1+i,start p b q.2+j)-A false (start p b q.1+i+1,start p b q.2+j))]
  have top (i : ℕ) := telescope (fun y => A true (start p b q.1+i,y)) (start p b q.2) l
  have right (i : ℕ) := telescope_right (fun x => A false (x,start p b q.2+i)) (start p b q.1) l
  simp_rw [top,right]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

end PEqualNP.Outside.L_lib_2310.Dual

namespace PEqualNP.Outside.L_lib_2310.Dual
open PEqualNP.Outside.L_lib_2310.BoxBounds Plane Triple Flow Finset
open scoped Classical

noncomputable def edgeFlag {s D} {cap : Hole s→ℕ} (f : Arc D cap→Bool) (ax : Bool) (z : Point) :=
  if hz : z∈positions D ax then f (.inl ⟨ax,⟨z,hz⟩⟩) else false
noncomputable def loadAt {s D} {cap : Hole s→ℕ} (f : Arc D cap→Bool) (q : Hole s) :=
  (univ.filter (fun i : Fin (cap q) => f (.inr ⟨q,i⟩)=true)).card
noncomputable def contribution {V E : Type*} [Fintype E] (src dst : E→V) (f : E→Bool) (v : V) : ℤ :=
  (countAt (fun e => if f e then dst e else src e) v:ℤ)-(countAt src v:ℤ)
noncomputable def physical {s D} {cap : Hole s→ℕ} (p b l : ℕ) (f : Arc D cap→Bool) (v : Vertex D s) :=
  ∑ ax : Bool, ∑ u : positions D ax,
    ((if face s p b l D u.1=v then bit (edgeFlag f ax u.1) else 0)-
     (if face s p b l D (prev ax u.1)=v then bit (edgeFlag f ax u.1) else 0))

theorem contribution_sum {V E : Type*} [Fintype E] (src dst : E→V) (f : E→Bool) (v : V) :
    contribution src dst f v=∑ e:E,
    ((if dst e=v then bit (f e) else 0)-(if src e=v then bit (f e) else 0)) := by
  classical
  simp only [contribution,countAt,card_filter,Nat.cast_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  cases f e <;> by_cases a : src e=v <;> by_cases c : dst e=v <;> simp [a,c,bit]

theorem load_sum {s D} {cap : Hole s→ℕ} (f : Arc D cap→Bool) (q : Hole s) :
    (∑ i : Fin (cap q), bit (f (.inr ⟨q,i⟩)))=(loadAt f q:ℤ) := by
  classical
  rw [loadAt,card_filter,Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  cases f (.inr ⟨q,i⟩) <;> simp [bit]

theorem converted {s D} (p b l : ℕ) (cap : Hole s→ℕ) (f : Arc D cap→Bool) (v : Vertex D s) :
    contribution (source p b l D cap) (target p b l D cap) f v =
      physical p b l f v+ (if drain=v then ∑ q, (loadAt f q:ℤ) else 0)-
        ∑ q, (if hole q=v then (loadAt f q:ℤ) else 0) := by
  classical
  rw [contribution_sum,Fintype.sum_sum_type]
  have phys : (∑ a₁ : Physical D,
      ((if target p b l D cap (.inl a₁)=v then bit (f (.inl a₁)) else 0)-
      (if source p b l D cap (.inl a₁)=v then bit (f (.inl a₁)) else 0)))=physical p b l f v := by
    rw [Fintype.sum_sigma,physical]
    apply sum_congr (by ext; simp)
    intro ax _
    apply sum_congr (by ext; simp)
    intro u _
    rcases u with ⟨z,hz⟩
    simp only [target,source,edgeFlag,dite_eq_left hz,canonical_if]
    by_cases he : face s p b l D z=v <;> by_cases hs : face s p b l D (prev ax z)=v <;> simp [he,hs]
  have drains : (∑ c : Copies cap,
      ((if target p b l D cap (.inr c)=v then bit (f (.inr c)) else 0)-
       (if source p b l D cap (.inr c)=v then bit (f (.inr c)) else 0))) =
      (if drain=v then ∑ q, (loadAt f q:ℤ) else 0)-
        ∑ q, (if hole q=v then (loadAt f q:ℤ) else 0) := by
    rw [Fintype.sum_sigma]
    simp only [target,source,sum_sub_distrib]
    apply congrArg₂ (·-·)
    · by_cases he : drain=v
      · simp only [he,ite_true,load_sum]
      · simp only [he,ite_false,sum_const_zero]
    · apply sum_congr (by ext; simp)
      intro q _
      by_cases he : hole q=v
      · simp only [he,ite_true,load_sum]
      · simp only [he,ite_false,sum_const_zero]
  calc
    _ = physical p b l f v+((if drain=v then ∑ q, (loadAt f q:ℤ) else 0)-
        ∑ q, (if hole q=v then (loadAt f q:ℤ) else 0)) := by
      apply congrArg₂ (·+·)
      · simpa only [canonical_if] using phys
      · simpa only [canonical_if] using drains
    _ = _ := by ring

theorem region_physical {s D} {cap : Hole s→ℕ} (p b l : ℕ) (f : Arc D cap→Bool)
    (v : Vertex D s) (T : Finset Point) (within : T ⊆ cells D)
    (fiber : ∀ z, face s p b l D z=v ↔ z∈T) :
    physical p b l f v = ∑ z∈T, rise (fun ax u => bit (edgeFlag f ax u)) z := by
  classical
  calc
    _ = ∑ ax : Bool, ∑ u : positions D ax,
      ((if u.1∈T then bit (edgeFlag f ax u.1) else 0)-
       (if prev ax u.1∈T then bit (edgeFlag f ax u.1) else 0)) := by
      unfold physical
      apply sum_congr (by ext; simp)
      intro ax _
      apply sum_congr (by ext; simp)
      intro u _
      by_cases a : u.1∈T <;> by_cases b' : prev ax u.1∈T <;> simp [fiber,a,b']
    _ = _ := boundary_sum T within (fun ax u => bit (edgeFlag f ax u))

end PEqualNP.Outside.L_lib_2310.Dual

namespace PEqualNP.Outside.L_lib_2310.Dual
open PEqualNP.Outside.L_lib_2310 PEqualNP.Outside.L_lib_2310.BoxBounds Plane Triple Flow Finset
open scoped Classical

noncomputable def horizontalSign {s D} {cap : Hole s→ℕ} (f : Arc D cap→Bool) (x y : ℕ) :=
  edgeFlag f true ((x:ℤ),(y:ℤ)-1)
noncomputable def verticalSign {s D} {cap : Hole s→ℕ} (f : Arc D cap→Bool) (x y : ℕ) :=
  edgeFlag f false ((x:ℤ),(y:ℤ))

theorem face_ne_drain (s p b l D : ℕ) (z : Point) : face s p b l D z≠drain := by
  unfold face
  split
  · split <;> simp [hole,ordinary,drain]
  · simp [outer,drain]

theorem source_net {s D} {cap : Hole s→ℕ} (p b l : ℕ) (f : Arc D cap→Bool) (q : Hole s) :
    (∑ z ∈ patch p b l q, rise (fun ax u => bit (edgeFlag f ax u)) z)=
      net (horizontalSign f) (verticalSign f) (q.1.val*p+b) (q.2.val*p+b) l := by
  rw [patch_flux]
  unfold net
  apply sum_congr rfl
  intro i _
  simp only [start,horizontalSign,verticalSign,Nat.cast_add,Nat.cast_mul]

theorem ordinary_from_balance {s p b l D t} (hp : p=b+l) (cap : Hole s→ℕ) (f : Arc D cap→Bool)
    (balance : ∀ v, contribution (source p b l D cap) (target p b l D cap) f v=imbalance t v) :
    ∀ x<D, ∀ y<D, x%p<b ∨ y%p<b → permitted (horizontalSign f) (verticalSign f) x y := by
  classical
  intro x hx y hy good
  obtain ⟨u,fiber⟩:=ordinary_iff (s:=s) hp hx hy good
  let z : Point:=((x:ℤ),(y:ℤ))
  have within : {z} ⊆ cells D := singleton_subset_iff.mpr (mem_product.mpr
    ⟨mem_Ico.mpr ⟨by dsimp [z]; omega,by dsimp [z]; omega⟩,
     mem_Ico.mpr ⟨by dsimp [z]; omega,by dsimp [z]; omega⟩⟩)
  have region:=region_physical p b l f (ordinary u) {z} within (fun c => by simpa [z] using fiber c)
  rw [sum_singleton] at region
  have hz:=balance (ordinary u)
  rw [converted] at hz
  have zero : physical p b l f (ordinary u)=0 := by
    simpa [imbalance,hole,drain,outer,ordinary] using hz
  rw [region] at zero
  change bit (horizontalSign f x (y+1))+bit (verticalSign f x y)=
    bit (horizontalSign f x y)+bit (verticalSign f (x+1) y)
  simp only [rise,nextCell,z,Bool.false_eq_true,ite_true,ite_false] at zero
  simp only [horizontalSign,verticalSign,Nat.cast_succ,add_sub_cancel_right]
  linarith

theorem values_from_balance {s p b l t} (hp : p=b+l) (cap : Hole s→ℕ)
    (f : Arc (s*p+b) cap→Bool)
    (balance : ∀ v, contribution (source p b l (s*p+b) cap) (target p b l (s*p+b) cap) f v=imbalance t v) :
    (∀ q, loadAt f q ≤ cap q ∧ net (horizontalSign f) (verticalSign f)
      (q.1.val*p+b) (q.2.val*p+b) l=(loadAt f q:ℤ)) ∧ ∑ q, loadAt f q=t := by
  classical
  let D:=s*p+b
  constructor
  · intro q
    have bound : loadAt f q ≤ Fintype.card (Fin (cap q)) := card_le_univ _
    refine ⟨by simpa using bound,?_⟩
    have region:=region_physical p b l f (hole q) (patch p b l q) (patch_subset hp q) (hole_iff hp q)
    rw [source_net] at region
    have c:=balance (hole q)
    rw [converted] at c
    have balanceHole : physical p b l f (hole q)-(loadAt f q:ℤ)=0 := by
      simpa [imbalance,hole,outer,drain] using c
    rw [region] at balanceHole
    omega
  · have empty : physical p b l f drain=0 := by
      simp [physical,face_ne_drain]
    have c:=balance drain
    rw [converted,empty] at c
    have sum : (∑ q, (loadAt f q:ℤ))=t := by simpa [imbalance,hole,drain,outer] using c
    exact_mod_cast sum

theorem realize {s b l t} (hl : 0<l) (cap : Hole s→ℕ) (bounds : Bounds (b+l) l cap t) :
    ∃ (f : Coloring) (w : Hole s→ℕ), legal (3*(s*(b+l)+b)) (3*(b+l)) (3*b) f ∧
      (∀ q, w q ≤ cap q ∧ circ f (3*(q.1.val*(b+l)+b)) (3*(q.2.val*(b+l)+b)) (3*l) (3*l)=6*(w q:ℤ)) ∧
      ∑ q, w q=t := by
  obtain ⟨f,balance⟩:=grid_flow rfl hl cap bounds
  have faces:=ordinary_from_balance rfl cap f balance
  obtain ⟨loads,total⟩:=values_from_balance rfl cap f balance
  refine ⟨fine 0 (horizontalSign f) (verticalSign f),loadAt f,fine_proper 0 _ _ faces,?_,total⟩
  intro q
  exact ⟨(loads q).1,(winding ..).trans (congrArg (6*·) (loads q).2)⟩

end PEqualNP.Outside.L_lib_2310.Dual

namespace PEqualNP.Outside.L_lib_2310
open Finset PEqualNP.Outside.L_lib_2310 PEqualNP.Outside.L_lib_2310.BoxBounds
open scoped Classical

theorem normalize_ite {α : Sort u} {q : Prop} [d : Decidable q] (a b : α) :
    @ite α q d a b = @ite α q (Classical.propDecidable q) a b := by
  rw [Subsingleton.elim d (Classical.propDecidable q)]

theorem normalize_filter {α : Type u} (q : α→Prop) [d : DecidablePred q] (s : Finset α) :
    @Finset.filter α q d s = @Finset.filter α q (fun x => Classical.propDecidable (q x)) s := by
  rw [Subsingleton.elim d (fun x => Classical.propDecidable (q x))]

theorem rectangle_capacity_upper : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ s b l : Nat, 0 < s → 0 < b → 2 ≤ l →
  let p := b+l
  let D := s*p+b
  let F := Fin s × Fin s
  let C := Nat → Nat → Fin 3
  let keep := fun (x y : Nat) => x % (3*p) ≤ 3*b ∨ y % (3*p) ≤ 3*b
  let proper := fun (f : C) => ∀ x ≤ 3*D, ∀ y ≤ 3*D, keep x y →
    (x < 3*D → keep (x+1) y → f x y ≠ f (x+1) y) ∧
    (y < 3*D → keep x (y+1) → f x y ≠ f x (y+1))
  let step := fun (a c : Fin 3) => if (a.val+1)%3 = c.val then (1 : Int) else -1
  let wound := fun (f : C) (q : F) =>
    let x := 3*(q.1.val*p+b)
    let y := 3*(q.2.val*p+b)
    ∑ i ∈ Finset.range (3*l),
      (step (f (x+i) y) (f (x+i+1) y) + step (f (x+3*l) (y+i)) (f (x+3*l) (y+i+1)) -
       step (f (x+i) (y+3*l)) (f (x+i+1) (y+3*l)) - step (f x (y+i)) (f x (y+i+1)))
  let Box := F × F
  let valid := fun (R : Box) => R.1.1.val ≤ R.2.1.val ∧ R.1.2.val ≤ R.2.2.val
  let inside := fun (q : F) (R : Box) =>
    R.1.1.val ≤ q.1.val ∧ q.1.val ≤ R.2.1.val ∧ R.1.2.val ≤ q.2.val ∧ q.2.val ≤ R.2.2.val
  let price := fun (R : Box) =>
    (R.2.1.val-R.1.1.val + R.2.2.val-R.1.2.val)*p + 2*l
  ∀ (cap : F → Nat) (t : Nat),
    ((∃ (f : C) (w : F → Nat), proper f ∧ (∀ q, w q ≤ cap q ∧ wound f q = 6*(w q : Int)) ∧
      (∑ q, w q) = t) →
     ∀ B : Finset Box, (∀ R ∈ B, valid R) →
       t ≤ (∑ R ∈ B, price R) + ∑ q ∈ Finset.univ.filter (fun q : F => ∀ R ∈ B, ¬inside q R), cap q)) := by
  intro s b l hs hb hl
  dsimp only
  intro cap t feasible B ok
  obtain ⟨f,w,law,charges,ht⟩:=feasible
  have winds (q : Hole s) : circ f (3*(q.1.val*(b+l)+b)) (3*(q.2.val*(b+l)+b))
      (3*l) (3*l)=6*(w q:ℤ) := by
    have e:=(charges q).2
    simpa only [circ,east,north,path,step,sum_add_distrib,sum_sub_distrib,normalize_ite] using e
  have ub:=all_cover_bounds (s:=s) (b:=b) (l:=l) (by omega) f law w cap
    (fun q => (charges q).1) winds B ok
  rw [ht] at ub
  have sum_cost : (∑ R ∈ B, price (b+l) l R) =
      ∑ R ∈ B, ((R.2.1.val-R.1.1.val + R.2.2.val-R.1.2.val)*(b+l)+2*l) := by
    apply sum_congr rfl
    intro R hR
    unfold price
    have y:=(ok R hR).2
    congr 2
    omega
  rw [sum_cost] at ub
  simpa only [inside,and_assoc,normalize_filter] using ub


end PEqualNP.Outside.L_lib_2310

open Finset PEqualNP.Outside.L_lib_2310 PEqualNP.Outside.L_lib_2310.BoxBounds PEqualNP.Outside.L_lib_2310.Dual
open scoped Classical

theorem PEqualNP.Outside.L_lib_2310 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ s b l : Nat, 0 < s → 0 < b → 2 ≤ l →
  let p := b+l
  let D := s*p+b
  let F := Fin s × Fin s
  let C := Nat → Nat → Fin 3
  let keep := fun (x y : Nat) => x % (3*p) ≤ 3*b ∨ y % (3*p) ≤ 3*b
  let proper := fun (f : C) => ∀ x ≤ 3*D, ∀ y ≤ 3*D, keep x y →
    (x < 3*D → keep (x+1) y → f x y ≠ f (x+1) y) ∧
    (y < 3*D → keep x (y+1) → f x y ≠ f x (y+1))
  let step := fun (a c : Fin 3) => if (a.val+1)%3 = c.val then (1 : Int) else -1
  let wound := fun (f : C) (q : F) =>
    let x := 3*(q.1.val*p+b)
    let y := 3*(q.2.val*p+b)
    ∑ i ∈ Finset.range (3*l),
      (step (f (x+i) y) (f (x+i+1) y) + step (f (x+3*l) (y+i)) (f (x+3*l) (y+i+1)) -
       step (f (x+i) (y+3*l)) (f (x+i+1) (y+3*l)) - step (f x (y+i)) (f x (y+i+1)))
  let Box := F × F
  let valid := fun (R : Box) => R.1.1.val ≤ R.2.1.val ∧ R.1.2.val ≤ R.2.2.val
  let inside := fun (q : F) (R : Box) =>
    R.1.1.val ≤ q.1.val ∧ q.1.val ≤ R.2.1.val ∧ R.1.2.val ≤ q.2.val ∧ q.2.val ≤ R.2.2.val
  let price := fun (R : Box) =>
    (R.2.1.val-R.1.1.val + R.2.2.val-R.1.2.val)*p + 2*l
  ∀ (cap : F → Nat) (t : Nat),
    ((∃ (f : C) (w : F → Nat), proper f ∧ (∀ q, w q ≤ cap q ∧ wound f q = 6*(w q : Int)) ∧
      (∑ q, w q) = t) ↔
     ∀ B : Finset Box, (∀ R ∈ B, valid R) →
       t ≤ (∑ R ∈ B, price R) + ∑ q ∈ Finset.univ.filter (fun q : F => ∀ R ∈ B, ¬inside q R), cap q)) := by
  intro s b l hs hb hl
  dsimp only
  intro cap t
  constructor
  · exact PEqualNP.Outside.L_lib_2310.rectangle_capacity_upper s b l hs hb hl cap t
  · intro raw
    have bounds : Bounds (b+l) l cap t := by
      intro B ok
      have h:=raw B ok
      have sum_cost : (∑ R ∈ B, price (b+l) l R) =
          ∑ R ∈ B, ((R.2.1.val-R.1.1.val + R.2.2.val-R.1.2.val)*(b+l)+2*l) := by
        apply sum_congr rfl
        intro R hR
        unfold price
        have y:=(ok R hR).2
        congr 2
        omega
      rw [sum_cost]
      simpa only [inside,and_assoc,normalize_filter] using h
    obtain ⟨f,w,law,one,total⟩:=realize (s:=s) (b:=b) (l:=l) (by omega) cap bounds
    refine ⟨f,w,law,fun q => ⟨(one q).1,?_⟩,total⟩
    simpa only [circ,east,north,path,step,sum_add_distrib,sum_sub_distrib,canonical_if] using (one q).2
