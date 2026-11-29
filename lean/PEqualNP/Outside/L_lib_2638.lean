import PEqualNP.Defs
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Logic.Equiv.Fintype

namespace PEqualNP.Outside.L_lib_2638_aux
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

theorem dim_bound {s i : ℕ} (p b : ℕ) (hi : i<s) : i*p+p≤s*p+b := by
  have h:=Nat.mul_le_mul_right p (show i+1≤s by omega)
  rw [Nat.succ_mul] at h
  omega

theorem row_sum {s p b l : ℕ} {f : Coloring} (law : legal (s*p+b) p b f)
    (bp : b<p) (hp : p=b+l) {j : ℕ} (hj : j<s) :
    circ f 0 (j*p) (s*p+b) p =
      ∑ i : Fin s, circ f (i.val*p+b) (j*p+b) l l := by
  rw [splitX,tiledX]
  simp only [Nat.zero_add]
  rw [xstrip law bp (by omega) (dim_bound p b hj),add_zero,
    Fin.sum_univ_eq_sum_range (fun i => circ f (i*p+b) (j*p+b) l l) s]
  apply sum_congr rfl
  intro i hi
  exact coarse law bp hp (dim_bound p b (mem_range.mp hi)) (dim_bound p b hj)

theorem east_rim {D : ℕ} {f : Coloring} (pin : rim D f) {x y n : ℕ}
    (bx : x+n≤D) (by' : y≤D) (edge : y=0 ∨ y=D) : east f x y n=n := by
  apply affine_path _ y
  intro i hi
  exact pin (x+i) (by omega) y by' (Or.inr (Or.inr edge))

theorem north_rim {D : ℕ} {f : Coloring} (pin : rim D f) {x y n : ℕ}
    (bx : x≤D) (by' : y+n≤D) (edge : x=0 ∨ x=D) : north f x y n=n := by
  apply affine_path _ x
  intro i hi
  have v:=pin x bx (y+i) (by omega) (by tauto)
  simpa [Nat.add_comm] using v

theorem row_transport {D : ℕ} {f : Coloring} (pin : rim D f) {y h : ℕ}
    (by' : y+h≤D) (zero : circ f 0 y D h=0) : east f 0 y D=east f 0 (y+h) D := by
  simp only [circ,Nat.zero_add] at zero
  rw [north_rim pin (le_refl D) by' (Or.inr rfl),
      north_rim pin (Nat.zero_le D) by' (Or.inl rfl)] at zero
  omega

abbrev Cell (s : ℕ) := Fin s × Fin s

theorem full_run {f : Coloring} {y h D : ℕ} (pin : rim D f) (bound : y+h≤D) :
    circ f 0 y D h=east f 0 y D-east f 0 (y+h) D := by
  simp only [circ,Nat.zero_add]
  rw [north_rim pin (le_refl _) bound (Or.inr rfl),north_rim pin (Nat.zero_le _) bound (Or.inl rfl)]
  ring

theorem suffix_max (v : ℕ→Fin 3) (n w : ℕ) (full : path v 0 (n+w)=((n+w : ℕ):ℤ)) :
    path v n w=w := by
  rw [path_add,Nat.zero_add,Nat.cast_add] at full
  have upper:=path_bounds v 0 n
  have rest:=path_bounds v n w
  omega

theorem prefix_max (v : ℕ→Fin 3) {n D : ℕ} (hn : n≤D) (full : path v 0 D=D) : path v 0 n=n := by
  have eq : D=n+(D-n) := by omega
  rw [eq,path_add,Nat.zero_add,Nat.cast_add] at full
  have upper:=path_bounds v 0 n
  have rest:=path_bounds v n (D-n)
  omega

noncomputable def mark (q : Prop) : ℤ := @ite ℤ q (Classical.propDecidable q) 1 0
@[simp] theorem mark_true (q : Prop) (h : q) : mark q=1 := ite_eq_left h
@[simp] theorem mark_false (q : Prop) (h : ¬q) : mark q=0 := ite_eq_right h
theorem mark_le (q : Prop) : 0≤mark q ∧ mark q≤1 := by by_cases h : q <;> simp [h]
theorem mark_succ (a x : ℕ) : mark (a<x+1)-mark (a<x)=mark (x=a) := by
  rcases lt_trichotomy a x with h|h|h
  · simp [h,show a<x+1 by omega,show x≠a by omega]
  · subst x; simp
  · simp [show ¬a<x+1 by omega,show ¬a<x by omega,show x≠a by omega]

theorem interval_diff {a b y : ℕ} (h : a≤b) :
    mark (a<y)-mark (b<y)=mark (a<y ∧ y≤b) := by
  by_cases ha : a<y <;> by_cases hb : b<y <;> by_cases hc : y≤b <;> simp_all <;> omega

theorem mark_mul (P Q : Prop) : mark P*mark Q=mark (P∧Q) := by
  by_cases h : P <;> by_cases h' : Q <;> simp [h,h']

structure Route where
  start : ℕ
  bend : ℕ
  stop : ℕ
  lo : ℕ
  hi : ℕ

noncomputable def Route.potential (r : Route) (x y : ℕ) : ℤ :=
  mark (r.start<x)*mark (r.hi<y) + mark (r.bend<x)*(mark (r.lo<y)-mark (r.hi<y)) -
    mark (r.stop<x)*mark (r.lo<y)
def Route.crossX (r : Route) (x y : ℕ) := x=r.bend ∧ r.lo<y ∧ y≤r.hi
def Route.crossY (r : Route) (x y : ℕ) :=
  (y=r.hi ∧ r.start<x ∧ x≤r.bend) ∨ (y=r.lo ∧ r.bend<x ∧ x≤r.stop)

theorem Route.dx (r : Route) (x y : ℕ) (h : r.lo≤r.hi) :
    r.potential (x+1) y-r.potential x y =
      mark (r.crossX x y)+mark (x=r.start)*mark (r.hi<y) -mark (x=r.stop)*mark (r.lo<y) := by
  simp only [Route.potential,Route.crossX,←mark_mul,←interval_diff h,←mark_succ]
  ring

theorem Route.dy (r : Route) (x y : ℕ) (a : r.start≤r.bend) (b : r.bend≤r.stop) :
    r.potential x (y+1)-r.potential x y=mark (r.crossY x y) := by
  have add (P Q : Prop) (ex : ¬(P∧Q)) : mark (P∨Q)=mark P+mark Q := by
    by_cases h : P <;> by_cases h' : Q <;> simp_all
  rw [Route.crossY,add _ _ (by rintro ⟨⟨_,_,l⟩,⟨_,u,_⟩⟩; omega)]
  simp only [Route.potential,←mark_mul,←interval_diff a,←interval_diff b,←mark_succ]
  ring

noncomputable def cutValue (start stop sy ey x y : ℕ) : ℤ :=
  mark (start<x)*mark (sy≤y)-mark (stop<x)*mark (ey≤y)
theorem cut_dx (start stop sy ey x y : ℕ) :
    cutValue start stop sy ey (x+1) y - cutValue start stop sy ey x y =
        mark (x=start)*mark (sy≤y)-mark (x=stop)*mark (ey≤y) := by
  simp only [cutValue,←mark_succ]
  ring

theorem cut_mixed (start stop sy ey x y w h : ℕ) :
    cutValue start stop sy ey (x+w) y - cutValue start stop sy ey x y -
    cutValue start stop sy ey (x+w) (y+h) + cutValue start stop sy ey x (y+h) =
    mark (x≤stop ∧ stop<x+w)*mark (y<ey ∧ ey≤y+h) -
    mark (x≤start ∧ start<x+w)*mark (y<sy ∧ sy≤y+h) := by
  have hor (a : ℕ) : mark (a<x+w)-mark (a<x)=mark (x≤a ∧ a<x+w) := by
    by_cases left : x≤a <;> by_cases right : a<x+w <;> by_cases lower : a<x <;> simp_all <;> omega
  have ver (a : ℕ) : mark (a≤y+h)-mark (a≤y)=mark (y<a ∧ a≤y+h) := by
    by_cases low : y<a <;> by_cases high : a≤y+h <;> by_cases lower : a≤y <;> simp_all <;> omega
  simp only [cutValue,←hor,←ver]
  ring

noncomputable def modColor (h : ℤ) : Fin 3 := ⟨(h%3).toNat,by omega⟩
theorem modColor_shift (h z : ℤ) : modColor (h+3*z)=modColor h := by
  apply Fin.ext; simp only [modColor]; omega

theorem color_step {a b : ℤ} (valid : b-a=1 ∨ b-a= -1) :
    modColor a≠modColor b ∧ step (modColor a) (modColor b)=b-a := by
  constructor
  · intro eq
    have v:=congrArg Fin.val eq
    simp only [modColor] at v
    omega
  · unfold step
    split <;> simp only [modColor] at * <;> omega

theorem integral {v : ℕ→Fin 3} {P : ℕ→ℤ} (x w : ℕ)
    (edges : ∀ i<w, step (v (x+i)) (v (x+i+1))=P (x+i+1)-P (x+i)) :
    path v x w=P (x+w)-P x := by
  calc
    _ = ∑ i ∈ range w, (P (x+i+1)-P (x+i)) := sum_congr rfl (fun i hi => edges i (mem_range.mp hi))
    _ = _ := by simpa [Nat.add_assoc] using sum_range_sub (fun i => P (x+i)) w

theorem unique_load {T : Type} [Fintype T] (occupied : T→Prop)
    (uniq : ∀ i j, occupied i → occupied j → i=j) : (∑ i, mark (occupied i))=0 ∨
      (∑ i, mark (occupied i))=1 := by
  classical
  by_cases ex : ∃ i, occupied i
  · obtain ⟨i,hi⟩:=ex
    right
    rw [sum_eq_single i,mark_true _ hi]
    · intro j hj ne
      exact mark_false _ (fun h => ne (uniq _ _ h hi))
    · simp
  · exact Or.inl (sum_eq_zero (fun i _ => mark_false _ (fun h => ex ⟨i,h⟩)))

theorem block_index {a c p x : ℕ} (ax : a*p≤x) (xa : x<a*p+p) (cx : c*p≤x) (xc : x<c*p+p) :
    a=c := by
  rcases lt_trichotomy a c with h|h|h
  · have v:=Nat.mul_le_mul_right p (show a+1≤c by omega)
    rw [Nat.succ_mul] at v; omega
  · exact h
  · have v:=Nat.mul_le_mul_right p (show c+1≤a by omega)
    rw [Nat.succ_mul] at v; omega

theorem rem_interior {a p b x : ℕ} (low : a*p+b<x) (high : x<a*p+p) : b<x%p := by
  have eq : x=a*p+(x-a*p) := by omega
  have h : x-a*p<p := by omega
  conv_rhs => rw [eq,Nat.add_mod,Nat.mul_mod_left,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt h]
  omega

theorem threshold_at_gap {a p b t y : ℕ} (lo : a*p+b≤t) (hi : t<a*p+p) (gap : y%p≤b) :
    (t<y) ↔ a*p+p≤y := by
  constructor
  · intro above
    by_contra h
    have := rem_interior (a:=a) (p:=p) (b:=b) (x:=y) (by omega) (by omega)
    omega
  · omega

theorem vertical_gap {a j p b x : ℕ} (bp : b+1<p) (low : j*p+b<x) (high : x<j*p+p)
    (legal' : mesh p b x (a*p+b+1)) : False := by
  have remx:=rem_interior low high
  have remy : (a*p+b+1)%p=b+1 := by
    rw [Nat.add_assoc,Nat.add_mod,Nat.mul_mod_left,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt bp]
  rcases legal' with h|h <;> omega

theorem normalize_ite {α : Sort u} {q : Prop} [d : Decidable q] (a b : α) :
    @ite α q d a b = @ite α q (Classical.propDecidable q) a b := by
  rw [Subsingleton.elim d (Classical.propDecidable q)]

end PEqualNP.Outside.L_lib_2638_aux

namespace PEqualNP.Outside.L_lib_2638_aux.General
open Finset

abbrev UnitAt {s : ℕ} (d : Cell s→ℕ) := (h : Cell s) × Fin (d h)
abbrev Ticket {s : ℕ} (d : Cell s→ℕ) := UnitAt d × Fin 3
abbrev dest {s : ℕ} {d : Cell s→ℕ} (u : Ticket d) : Cell s := u.1.1

theorem count_units {s : ℕ} (d : Cell s→ℕ) : Fintype.card (UnitAt d)=∑ h, d h := by
  simp [UnitAt,Fintype.card_sigma]

def xbase {s : ℕ} (p : ℕ) (a : Cell s) := a.1.val*p
def ybase {s : ℕ} (p : ℕ) (a : Cell s) := a.2.val*p
def beginX {s : ℕ} (p b : ℕ) (a : Cell s) := xbase p a+b
def finishX {s : ℕ} (p : ℕ) (a : Cell s) := xbase p a+p-1
def ceilingY {s : ℕ} (p : ℕ) (a : Cell s) := ybase p a+p

theorem three {T : Type} [Fintype T] (g : T→ℤ) : (∑ u : T × Fin 3, g u.1)=3*∑ i, g i := by
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  exact sum_congr rfl (fun i _ => by simp)

noncomputable def jump {s : ℕ} (p b : ℕ) (a t : Cell s) (x y : ℕ) :=
  cutValue (beginX p b a) (finishX p t) (ceilingY p a) (ceilingY p t) x y

def possible {s : ℕ} (b l : ℕ) (w : Cell s→ℤ) :=
  let p:=b+l
  let D:=s*p+b
  ∃ f : Coloring, legal D p b f ∧ rim D f ∧
    ∀ h : Cell s, circ f (h.1.val*p+b) (h.2.val*p+b) l l=6*w h

end PEqualNP.Outside.L_lib_2638_aux.General

namespace PEqualNP.Outside.L_lib_2638_aux.Several
open Finset General

theorem conservation {s p b l : ℕ} {f : Coloring} (law : legal (s*p+b) p b f)
    (pin : rim (s*p+b) f) (bp : b<p) (hp : p=b+l) {w : Cell s→ℤ}
    (winds : ∀ q : Cell s, circ f (q.1.val*p+b) (q.2.val*p+b) l l=6*w q) :
    ∑ q, w q=0 := by
  let D:=s*p+b
  have zero : circ f 0 0 D D=0 := by
    rw [full_run pin (by omega),Nat.zero_add,
      east_rim pin (by omega) (by omega) (Or.inl rfl),
      east_rim pin (by omega) (le_refl D) (Or.inr rfl),sub_self]
  have split : circ f 0 0 D D=circ f 0 0 D (s*p)+circ f 0 (s*p) D b := by
    simpa only [Nat.zero_add] using splitY f 0 0 D (s*p) b
  rw [split,ystrip law bp (by omega) (le_refl D),add_zero,tiledY] at zero
  simp only [Nat.zero_add] at zero
  rw [← Fin.sum_univ_eq_sum_range (fun j => circ f 0 (j*p) D p) s] at zero
  have charge (j : Fin s) : circ f 0 (j.val*p) D p = 6*∑ i : Fin s, w (i,j) := by
    rw [row_sum law bp hp j.isLt,Finset.mul_sum]
    exact sum_congr rfl (fun i _ => winds (i,j))
  simp_rw [charge] at zero
  rw [← Finset.mul_sum,Finset.sum_comm] at zero
  rw [Fintype.sum_prod_type]
  omega

theorem individual {s p b l : ℕ} {f : Coloring} {w : Cell s→ℤ}
    (winds : ∀ q : Cell s, circ f (q.1.val*p+b) (q.2.val*p+b) l l=6*w q) :
    ∀ q, 3*(w q).natAbs≤2*l := by
  intro q
  let x:=q.1.val*p+b
  let y:=q.2.val*p+b
  have e:=path_bounds (fun i => f i y) x l
  have n:=path_bounds (f (x+l)) y l
  have t:=path_bounds (fun i => f i (y+l)) x l
  have v:=path_bounds (f x) y l
  have h:=winds q
  change path (fun i => f i y) x l+path (f (x+l)) y l-path (fun i => f i (y+l)) x l-path (f x) y l=6*w q at h
  have bound : 3*|w q|≤2*(l:ℤ) := by
    rcases le_total 0 (w q) with pos|neg
    · rw [abs_of_nonneg pos]; omega
    · rw [abs_of_nonpos neg]; omega
  zify
  simpa only [Int.natCast_natAbs] using bound

theorem prefix_flux (n : ℕ) (F : ℕ→ℤ) (taking : ℕ→Prop) [DecidablePred taking]
    (left : F 0=0) (pos : ∀ i≤n, 0≤F i) (down : ∀ i<n, taking (i+1) → taking i) :
    (∑ i ∈ range n, if taking i then F i-F (i+1) else 0)≤0 := by
  let G:=fun i => if taking i then F i else 0
  have bound (i : ℕ) (hi : i<n) : (if taking i then F i-F (i+1) else 0) ≤ G i-G (i+1) := by
    have p:=pos (i+1) (by omega)
    have d:=down i hi
    by_cases a : taking i <;> by_cases b : taking (i+1) <;> simp_all [G]
  have sum:=sum_le_sum (fun i (hi : i∈range n) => bound i (mem_range.mp hi))
  rw [sum_range_sub' G] at sum
  have start : G 0=0 := by simp [G,left]
  have finish : 0≤G n := by by_cases h : taking n <;> simp [G,h,pos n (le_refl n)]
  omega

theorem suffix_flux (n : ℕ) (F : ℕ→ℤ) (taking : ℕ→Prop) [DecidablePred taking]
    (top : F n=0) (pos : ∀ i≤n, 0≤F i) (up : ∀ i<n, taking i → taking (i+1)) :
    (∑ i ∈ range n, if taking i then F (i+1)-F i else 0)≤0 := by
  let G:=fun i => if taking i then F i else 0
  have bound (i : ℕ) (hi : i<n) : (if taking i then F (i+1)-F i else 0) ≤ G (i+1)-G i := by
    have p:=pos (i+1) (by omega)
    have u:=up i hi
    by_cases a : taking i <;> by_cases b : taking (i+1) <;> simp_all [G]
  have sum:=sum_le_sum (fun i (hi : i∈range n) => bound i (mem_range.mp hi))
  rw [sum_range_sub G] at sum
  have finish : G n=0 := by simp [G,top]
  have start : 0≤G 0 := by by_cases h : taking 0 <;> simp [G,h,pos 0 (by omega)]
  omega

def Before {s : ℕ} (a h : Cell s) := a.1≤h.1 ∧ h.2≤a.2

theorem ideals {s p b l : ℕ} {f : Coloring} (law : legal (s*p+b) p b f) (pin : rim (s*p+b) f)
    (bp : b<p) (hp : p=b+l) {w : Cell s→ℤ}
    (winds : ∀ q : Cell s, circ f (q.1.val*p+b) (q.2.val*p+b) l l=6*w q)
    (I : Finset (Cell s)) (closed : ∀ h∈I, ∀ a, Before a h → a∈I) : (∑ h∈I, w h)≤0 := by
  classical
  let D:=s*p+b
  let U:=fun i j : ℕ => (p:ℤ)-east f (i*p) (j*p) p
  let R:=fun i j : ℕ => (p:ℤ)-north f (i*p) (j*p) p
  have un (i j : ℕ) : 0≤U i j := sub_nonneg.mpr (path_bounds _ _ _).2
  have rn (i j : ℕ) : 0≤R i j := sub_nonneg.mpr (path_bounds _ _ _).2
  have total : east f 0 (s*p) D=D := by
    have move:=row_transport pin (y:=s*p) (h:=b) (le_refl D) (ystrip law bp (by omega) (le_refl D))
    exact move.trans (east_rim pin (by omega) (le_refl D) (Or.inr rfl))
  have ut (i : Fin s) : U i.val s=0 := by
    have upto:=prefix_max (fun x => f x (s*p)) (n:=i.val*p+p) (dim_bound p b i.isLt) total
    have atseg:=suffix_max (fun x => f x (s*p)) (i.val*p) p upto
    exact sub_eq_zero.mpr atseg.symm
  have rt (j : Fin s) : R 0 j.val=0 := by
    have side:=north_rim pin (x:=0) (y:=j.val*p) (n:=p) (by omega) (dim_bound p b j.isLt) (Or.inl rfl)
    simpa [R] using sub_eq_zero.mpr side.symm
  have balance (i j : Fin s) : 6*w (i,j) =
      (U i.val (j.val+1)-U i.val j.val)+(R i.val j.val-R (i.val+1) j.val) := by
    rw [←winds (i,j),←coarse law bp hp (dim_bound p b i.isLt) (dim_bound p b j.isLt)]
    simp only [U,R,circ,Nat.succ_mul]
    ring
  let hd:=fun (i j : Fin s) => if (i,j)∈I then U i.val (j.val+1)-U i.val j.val else 0
  let vd:=fun (i j : Fin s) => if (i,j)∈I then R i.val j.val-R (i.val+1) j.val else 0
  have rows (j : Fin s) : (∑ i : Fin s, vd i j)≤0 := by
    let yes:=fun t : ℕ => ∃ i : Fin s, i.val=t ∧ (i,j)∈I
    have monotone (t : ℕ) (lt : t<s) : yes (t+1) → yes t := by
      rintro ⟨i,eq,inside⟩
      refine ⟨⟨t,lt⟩,rfl,closed _ inside _ ⟨?_,le_refl _⟩⟩
      change t ≤ i.val; omega
    have bound:=prefix_flux s (fun t => R t j.val) yes (rt j) (fun t _ => rn t _) monotone
    rw [←Fin.sum_univ_eq_sum_range (fun t => if yes t then R t j.val-R (t+1) j.val else 0) s] at bound
    have eq (i : Fin s) : yes i.val ↔ (i,j)∈I := by
      constructor
      · rintro ⟨h,e,inside⟩
        exact Fin.ext e ▸ inside
      · intro inside; exact ⟨i,rfl,inside⟩
    simpa only [eq,vd] using bound
  have cols (i : Fin s) : (∑ j : Fin s, hd i j)≤0 := by
    let yes:=fun t : ℕ => t=s ∨ ∃ j : Fin s, j.val=t ∧ (i,j)∈I
    have monotone (t : ℕ) (lt : t<s) : yes t → yes (t+1) := by
      rintro (eq|⟨j,eq,inside⟩)
      · omega
      · by_cases last : t+1=s
        · exact Or.inl last
        · have smaller : t+1<s := by omega
          exact Or.inr ⟨⟨t+1,smaller⟩,rfl,closed _ inside _ ⟨le_refl _,by change j.val≤t+1; omega⟩⟩
    have bound:=suffix_flux s (U i.val) yes (ut i) (fun t _ => un _ t) monotone
    rw [←Fin.sum_univ_eq_sum_range (fun t => if yes t then U i.val (t+1)-U i.val t else 0) s] at bound
    have eq (j : Fin s) : yes j.val ↔ (i,j)∈I := by
      constructor
      · rintro (eq|⟨h,e,inside⟩)
        · exact False.elim (j.isLt.ne eq)
        · exact Fin.ext e ▸ inside
      · intro inside; exact Or.inr ⟨j,rfl,inside⟩
    simpa only [eq,hd] using bound
  have each (i j : Fin s) : (if (i,j)∈I then 6*w (i,j) else 0)=hd i j+vd i j := by
    by_cases h : (i,j)∈I <;> simp [h,hd,vd,balance]
  have full : (∑ h∈I, 6*w h)≤0 := by
    have filtered : univ.filter (fun h : Cell s => h∈I)=I := by ext; simp
    calc
      _ = ∑ h : Cell s, if h∈I then 6*w h else 0 := by rw [←sum_filter,filtered]
      _ = (∑ i : Fin s, ∑ j : Fin s, hd i j)+(∑ j : Fin s, ∑ i : Fin s, vd i j) := by
        rw [Fintype.sum_prod_type]
        simp_rw [each,sum_add_distrib]
        rw [sum_comm (f:=vd)]
      _ ≤ 0 := add_nonpos (sum_nonpos (fun i _ => cols i)) (sum_nonpos (fun j _ => rows j))
  rw [←Finset.mul_sum] at full
  omega

def plus {s : ℕ} (w : Cell s→ℤ) (q : Cell s) := (w q).toNat
def minus {s : ℕ} (w : Cell s→ℤ) (q : Cell s) := (-(w q)).toNat
theorem difference {s : ℕ} (w : Cell s→ℤ) (q : Cell s) : w q=(plus w q:ℤ)-(minus w q:ℤ) := by
  unfold plus minus; omega

theorem copies_in {s : ℕ} (d : Cell s→ℕ) (I : Finset (Cell s)) :
    (univ.filter (fun v : UnitAt d => v.1∈I)).card=∑ h∈I,d h := by
  rw [Finset.card_filter,Fintype.sum_sigma]
  change (∑ h : Cell s, ∑ _ : Fin (d h), if h∈I then 1 else 0)=∑ h∈I,d h
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  have each (h : Cell s) : d h*(if h∈I then 1 else 0)=if h∈I then d h else 0 := by
    by_cases mem : h∈I <;> simp [mem]
  simp_rw [each]
  rw [←sum_filter]
  congr 1
  ext; simp

theorem matching {s : ℕ} (w : Cell s→ℤ) (total : ∑ h,w h=0)
    (cuts : ∀ I : Finset (Cell s), (∀ h∈I, ∀ a, Before a h → a∈I) → (∑ h∈I,w h)≤0) :
    ∃ e : UnitAt (plus w) ≃ UnitAt (minus w), ∀ v, Before (e v).1 v.1 := by
  classical
  let choices:=fun v : UnitAt (plus w) => univ.filter (fun u : UnitAt (minus w) => Before u.1 v.1)
  have hall (S : Finset (UnitAt (plus w))) : S.card≤(S.biUnion choices).card := by
    let I:=univ.filter (fun q : Cell s => ∃ v∈S, Before q v.1)
    have mem (h : Cell s) : h∈I ↔ ∃ v∈S, Before h v.1 := by simp [I]
    have closed : ∀ h∈I, ∀ a, Before a h → a∈I := by
      intro h hh a prior
      obtain ⟨v,hv,prev⟩:=(mem h).mp hh
      exact (mem a).mpr ⟨v,hv,prior.1.trans prev.1,prev.2.trans prior.2⟩
    have le:=cuts I closed
    have when (h : Cell s) (hh : h∈I) : w h=(plus w h:ℤ)-(minus w h:ℤ) := difference w h
    rw [sum_congr rfl when,sum_sub_distrib,←Nat.cast_sum,←Nat.cast_sum] at le
    have num : (∑ q∈I,plus w q)≤∑ q∈I,minus w q := by omega
    have left : S⊆univ.filter (fun v : UnitAt (plus w) => v.1∈I) := by
      intro v hv
      exact mem_filter.mpr ⟨mem_univ _,(mem _).mpr ⟨v,hv,le_refl _,le_refl _⟩⟩
    have right : S.biUnion choices=univ.filter (fun u : UnitAt (minus w) => u.1∈I) := by
      ext u
      simp [choices,mem]
    rw [right,copies_in]
    exact (card_le_card left).trans ((copies_in (plus w) I) ▸ num)
  obtain ⟨f,inj,valid⟩:=(all_card_le_biUnion_card_iff_existsInjective' choices).mp hall
  have equal : Fintype.card (UnitAt (plus w))=Fintype.card (UnitAt (minus w)) := by
    rw [count_units,count_units]
    have sum:=Finset.sum_congr (s₁:=univ) rfl (fun h _ => difference w h)
    rw [total,sum_sub_distrib,←Nat.cast_sum,←Nat.cast_sum] at sum
    omega
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,equal⟩
  exact ⟨Equiv.ofBijective f bij,fun v => (mem_filter.mp (valid v)).2⟩

theorem pair_split {G T : Type} [Fintype G] [Fintype T]
    (left right : T→G × Fin 2) (li : Function.Injective left) (ri : Function.Injective right) :
    ∃ useE : T→Bool,
      (∀ u v, useE u=useE v → (left u).1=(left v).1 → u=v) ∧
      (∀ u v, useE u=useE v → (right u).1=(right v).1 → u=v) := by
  classical
  obtain ⟨π,extends'⟩:=Equiv.Perm.exists_extending_pair left right li ri
  let nb:=fun g : G => univ.image (fun t : Fin 2 => (π (g,t)).1)
  have hall (A : Finset G) : A.card≤(A.biUnion nb).card := by
    have incl : (A ×ˢ (univ : Finset (Fin 2))).image π ⊆ A.biUnion nb ×ˢ univ := by
      intro x hx
      obtain ⟨⟨g,t⟩,src,rfl⟩:=mem_image.mp hx
      exact mem_product.mpr ⟨mem_biUnion.mpr ⟨g,(mem_product.mp src).1,mem_image_of_mem _ (mem_univ t)⟩,mem_univ _⟩
    have sz:=card_le_card incl
    rw [card_image_of_injective _ π.injective] at sz
    simp only [card_product,card_univ,Fintype.card_fin] at sz
    omega
  obtain ⟨f,fi,neighbor⟩:=(all_card_le_biUnion_card_iff_existsInjective' nb).mp hall
  have surj:=((Fintype.bijective_iff_injective_and_card f).mpr ⟨fi,rfl⟩).2
  have exists_slot (g : G) : ∃ t : Fin 2, (π (g,t)).1=f g := by
    obtain ⟨t,_,e⟩:=mem_image.mp (neighbor g)
    exact ⟨t,e⟩
  choose pick hp using exists_slot
  let chosen:=fun x : G × Fin 2 => x.2=pick x.1
  have assigned (x : G × Fin 2) (h : chosen x) : (π x).1=f x.1 := by
    rcases x with ⟨g,t⟩
    change t=pick g at h
    subst t; exact hp g
  have left_unique (x y : G × Fin 2) (same : chosen x ↔ chosen y) (group : x.1=y.1) : x=y := by
    apply Prod.ext group
    by_cases hx : chosen x
    · exact hx.trans ((congrArg pick group).trans (same.mp hx).symm)
    · have hy:=mt same.mpr hx
      change x.2≠pick x.1 at hx
      change y.2≠pick y.1 at hy
      rw [group] at hx
      have dis : ∀ a b c : Fin 2, a≠c → b≠c → a=b := by decide
      exact dis _ _ _ hx hy
  have right_pos (x y : G × Fin 2) (hx : chosen x) (hy : chosen y) (group : (π x).1=(π y).1) : x=y := by
    exact left_unique _ _ (iff_of_true hx hy) (fi ((assigned x hx).symm.trans (group.trans (assigned y hy))))
  have right_unique (x y : G × Fin 2) (same : chosen x ↔ chosen y) (group : (π x).1=(π y).1) : x=y := by
    by_cases hx : chosen x
    · exact right_pos _ _ hx (same.mp hx) group
    have hy:=mt same.mpr hx
    obtain ⟨g,eg⟩:=surj (π x).1
    let z: G × Fin 2 := (g,pick g)
    have hz : chosen z := rfl
    have center : (π z).1=(π x).1 := (hp g).trans eg
    have other (q : G × Fin 2) (no : ¬chosen q) (key : (π z).1=(π q).1) : (π q).2≠(π z).2 := by
      intro e
      have eq:=π.injective (Prod.ext key.symm e)
      exact no (eq ▸ hz)
    have dis : ∀ a b c : Fin 2, a≠c → b≠c → a=b := by decide
    exact π.injective (Prod.ext group (dis _ _ _ (other x hx center) (other y hy (center.trans group))))
  refine ⟨fun t => decide (chosen (left t)),?_,?_⟩
  · intro u v eq gr
    exact li (left_unique _ _ (by simpa using eq) gr)
  · intro u v eq gr
    exact li (right_unique _ _ (by simpa using eq) (by simpa only [extends'] using gr))

abbrev Jobs {s : ℕ} (w : Cell s→ℤ) := UnitAt (plus w)
abbrev Threads {s : ℕ} (w : Cell s→ℤ) := Jobs w × Fin 3
abbrev Group (s l : ℕ) := Cell s × Fin l
def Separate {s : ℕ} (w : Cell s→ℤ) :=
  ∀ a h : Cell s, w a≠0 → w h≠0 → a≠h → a.1≠h.1 ∧ a.2≠h.2

def ticket_no {s : ℕ} {d : Cell s→ℕ} (t : Ticket d) := 3*t.1.2.val+t.2.val
def port {s l : ℕ} {d : Cell s→ℕ} (cap : ∀ h,3*d h≤2*l) (t : Ticket d) : Group s l × Fin 2 :=
  ((t.1.1,⟨ticket_no t/2,by have h:=cap t.1.1; have a:=t.1.2.isLt; have b:=t.2.isLt; unfold ticket_no; omega⟩),
    ⟨ticket_no t%2,Nat.mod_lt _ (by decide)⟩)

theorem port_inj {s l : ℕ} {d : Cell s→ℕ} (cap : ∀ h,3*d h≤2*l) : Function.Injective (port cap) := by
  rintro ⟨⟨h,i⟩,t⟩ ⟨⟨j,k⟩,v⟩ eq
  have same:=congrArg (fun x : Group s l × Fin 2 => x.1.1) eq
  change h=j at same
  subst j
  have a:=congrArg (fun x : Group s l × Fin 2 => x.1.2.val) eq
  have b:=congrArg (fun x : Group s l × Fin 2 => x.2.val) eq
  simp only [port,ticket_no] at a b
  have ti:=t.isLt
  have vi:=v.isLt
  have ik : i=k := Fin.ext (by omega)
  have tv : t=v := Fin.ext (by omega)
  subst k; subst v; rfl

structure Network {s : ℕ} (w : Cell s→ℤ) (l : ℕ) where
  assign : Jobs w ≃ UnitAt (minus w)
  direction : Threads w→Bool
  laneS : Threads w→Fin l
  laneT : Threads w→Fin l
  ahead : ∀ j, Before (assign j).1 j.1
  source_unique : ∀ u v, direction u=direction v → (assign u.1).1=(assign v.1).1 → laneS u=laneS v → u=v
  sink_unique : ∀ u v, direction u=direction v → u.1.1=v.1.1 → laneT u=laneT v → u=v

theorem network_exists {s l : ℕ} (w : Cell s→ℤ) (total : ∑ h,w h=0)
    (cap : ∀ h,3*(w h).natAbs≤2*l)
    (cuts : ∀ I : Finset (Cell s), (∀ h∈I, ∀ a, Before a h → a∈I) → (∑ h∈I,w h)≤0) :
    Nonempty (Network w l) := by
  classical
  obtain ⟨e,he⟩:=matching w total cuts
  have split_cap (q : Cell s) : 3*plus w q≤2*l ∧ 3*minus w q≤2*l := by
    have h:=cap q
    unfold plus minus
    cases z : w q with
    | ofNat n => simpa [z] using h
    | negSucc n => simpa [z] using h
  let move : Threads w ≃ Ticket (minus w) := e.prodCongr (Equiv.refl _)
  let L:=fun t : Threads w => port (fun q => (split_cap q).2) (move t)
  let R:=fun t : Threads w => port (fun q => (split_cap q).1) t
  have li : Function.Injective L := (port_inj _).comp move.injective
  have ri : Function.Injective R := port_inj _
  obtain ⟨dir,u,v⟩:=pair_split L R li ri
  exact ⟨⟨e,dir,fun t => (L t).1.2,fun t => (R t).1.2,he,
    fun i j eq same lane => u i j eq (Prod.ext same lane),
    fun i j eq same lane => v i j eq (Prod.ext same lane)⟩⟩

abbrev src {s l : ℕ} {w : Cell s→ℤ} (net : Network w l) (j : Jobs w) := (net.assign j).1
abbrev dst {s : ℕ} {w : Cell s→ℤ} (j : Jobs w) := j.1

theorem signs {s l : ℕ} {w : Cell s→ℤ} (net : Network w l) (j : Jobs w) :
    w (src net j)<0 ∧ 0<w (dst j) := by
  have x:=(net.assign j).2.isLt
  have y:=j.2.isLt
  change _ < (-(w (src net j))).toNat at x
  change _ < (w (dst j)).toNat at y
  omega

theorem strict_order {s l : ℕ} {w : Cell s→ℤ} (net : Network w l) (sep : Separate w) (j : Jobs w) :
    (src net j).1.val<(dst j).1.val ∧ (dst j).2.val<(src net j).2.val := by
  obtain ⟨neg,pos⟩:=signs net j
  have diff : src net j≠dst j := by intro eq; rw [eq] at neg; omega
  obtain ⟨x,y⟩:=sep _ _ neg.ne pos.ne' diff
  obtain ⟨x',y'⟩:=net.ahead j
  exact ⟨lt_of_le_of_ne x' (fun e => x (Fin.ext e)),lt_of_le_of_ne y' (fun e => y.symm (Fin.ext e))⟩

theorem separate_x {s : ℕ} {w : Cell s→ℤ} (sep : Separate w) {a b : Cell s}
    (ha : w a≠0) (hb : w b≠0) (same : a.1.val=b.1.val) : a=b := by
  by_contra ne
  exact (sep _ _ ha hb ne).1 (Fin.ext same)

theorem separate_y {s : ℕ} {w : Cell s→ℤ} (sep : Separate w) {a b : Cell s}
    (ha : w a≠0) (hb : w b≠0) (same : a.2.val=b.2.val) : a=b := by
  by_contra ne
  exact (sep _ _ ha hb ne).2 (Fin.ext same)

def terminal {s l} {w : Cell s→ℤ} (net : Network w l) (source : Bool) (u : Threads w) :=
  if source then src net u.1 else dst u.1
def lane {s l} {w : Cell s→ℤ} (net : Network w l) (source : Bool) (u : Threads w) :=
  if source then net.laneS u else net.laneT u
theorem nonzero {s l} {w : Cell s→ℤ} (net : Network w l) (side : Bool) (u : Threads w) :
    w (terminal net side u)≠0 := by
  obtain ⟨neg,pos⟩:=signs net u.1
  cases side <;> simp [terminal,neg.ne,pos.ne']

theorem identify {s l} {w : Cell s→ℤ} (net : Network w l) (u v : Threads w) (r t : Bool)
    (same : r=t → net.direction u=net.direction v) (host : terminal net r u=terminal net t v)
    (eq : lane net r u=lane net t v) : u=v := by
  obtain ⟨un,up⟩:=signs net u.1
  obtain ⟨vn,vp⟩:=signs net v.1
  cases r <;> cases t <;> simp only [terminal,lane,Bool.false_eq_true,ite_false,ite_true] at host eq
  · exact net.sink_unique u v (same rfl) host eq
  · rw [host] at up; omega
  · rw [host] at un; omega
  · exact net.source_unique u v (same rfl) host eq

noncomputable def layout {s l} {w : Cell s→ℤ} (net : Network w l) (p b : ℕ) (u : Threads w) : Route :=
  let source:=src net u.1
  let target:=dst u.1
  let flag:=net.direction u
  {start:=beginX p b source, stop:=finishX p target,
   bend:=xbase p (terminal net (!flag) u)+b+(lane net (!flag) u).val,
   hi:=ybase p source+b+(if flag then (net.laneS u).val else 0),
   lo:=ybase p target+b+(if flag then 0 else (net.laneT u).val)}

theorem margins {s l p b} {w : Cell s→ℤ} (net : Network w l) (sep : Separate w) (hp : p=b+l)
    (u : Threads w) :
    let r:=layout net p b u
    r.start≤r.bend ∧ r.bend≤r.stop ∧ ybase p (src net u.1)+b≤r.hi ∧ r.hi<ceilingY p (src net u.1) ∧
    ybase p (dst u.1)+b≤r.lo ∧ r.lo<ceilingY p (dst u.1) ∧ r.lo≤r.hi := by
  obtain ⟨x,y⟩:=strict_order net sep u.1
  have left:=Nat.mul_le_mul_right p (show (src net u.1).1.val+1≤(dst u.1).1.val from x)
  have up:=Nat.mul_le_mul_right p (show (dst u.1).2.val+1≤(src net u.1).2.val from y)
  rw [Nat.succ_mul] at left up
  change xbase p (src net u.1)+p≤xbase p (dst u.1) at left
  change ybase p (dst u.1)+p≤ybase p (src net u.1) at up
  have a:=(net.laneS u).isLt
  have c:=(net.laneT u).isLt
  cases flag : net.direction u <;> simp [layout,flag,terminal,lane,beginX,finishX,ceilingY] <;> omega

theorem unique_h {s l p b} {w : Cell s→ℤ} (net : Network w l) (sep : Separate w) (hp : p=b+l)
    (x y : ℕ) (u v : Threads w) (hu : (layout net p b u).crossX x y)
    (hv : (layout net p b v).crossX x y) : u=v := by
  let r:= !(net.direction u)
  let t:= !(net.direction v)
  have xu:=hu.1
  have xv:=hv.1
  change x=xbase p (terminal net r u)+b+(lane net r u).val at xu
  change x=xbase p (terminal net t v)+b+(lane net t v).val at xv
  have a:=(lane net r u).isLt
  have c:=(lane net t v).isLt
  have index:=block_index (a:=(terminal net r u).1.val) (c:=(terminal net t v).1.val) (p:=p) (x:=x)
    (by change xbase p (terminal net r u)≤x; omega) (by change x<xbase p (terminal net r u)+p; omega)
    (by change xbase p (terminal net t v)≤x; omega) (by change x<xbase p (terminal net t v)+p; omega)
  have same:=separate_x sep (nonzero net r u) (nonzero net t v) index
  rw [same] at xu
  apply identify net u v r t (fun eq => by simpa [r,t] using eq) same
  exact Fin.ext (by omega)

theorem level {s l p b} {w : Cell s→ℤ} (net : Network w l) (hl : 2≤l) (hp : p=b+l)
    (x y : ℕ) (allowed : mesh p b x (y+1)) (u : Threads w) (cross : (layout net p b u).crossY x y) :
    y=ybase p (terminal net (net.direction u) u)+b+(lane net (net.direction u) u).val := by
  have bp : b+1<p := by omega
  cases flag : net.direction u
  · rcases cross with ⟨hit,lo,hi⟩|c
    · simp [layout,flag,terminal,lane,beginX] at hit lo hi
      subst y
      have n:=(net.laneS u).isLt
      exact False.elim (vertical_gap (a:=(src net u.1).2.val) (j:=(src net u.1).1.val) bp lo
        (by change x<xbase p (src net u.1)+p; omega) allowed)
    · simpa [layout,flag,terminal,lane] using c.1
  · rcases cross with c|⟨hit,lo,hi⟩
    · simpa [layout,flag,terminal,lane] using c.1
    · simp [layout,flag,terminal,lane,finishX] at hit lo hi
      subst y
      exact False.elim (vertical_gap (a:=(dst u.1).2.val) (j:=(dst u.1).1.val) bp
        (by change xbase p (dst u.1)+b<x; omega) (by change x<xbase p (dst u.1)+p; omega) allowed)

theorem unique_v {s l p b} {w : Cell s→ℤ} (net : Network w l) (sep : Separate w) (hl : 2≤l) (hp : p=b+l)
    (x y : ℕ) (allowed : mesh p b x (y+1)) (u v : Threads w) (hu : (layout net p b u).crossY x y)
    (hv : (layout net p b v).crossY x y) : u=v := by
  let r:=net.direction u
  let t:=net.direction v
  have yu:=level net hl hp x y allowed u hu
  have yv:=level net hl hp x y allowed v hv
  change y=ybase p (terminal net r u)+b+(lane net r u).val at yu
  change y=ybase p (terminal net t v)+b+(lane net t v).val at yv
  have a:=(lane net r u).isLt
  have c:=(lane net t v).isLt
  have index:=block_index (a:=(terminal net r u).2.val) (c:=(terminal net t v).2.val) (p:=p) (x:=y)
    (by change ybase p (terminal net r u)≤y; omega) (by change y<ybase p (terminal net r u)+p; omega)
    (by change ybase p (terminal net t v)≤y; omega) (by change y<ybase p (terminal net t v)+p; omega)
  have same:=separate_y sep (nonzero net r u) (nonzero net t v) index
  rw [same] at yu
  exact identify net u v r t id same (Fin.ext (by omega))

noncomputable def height {s l} {w : Cell s→ℤ} (net : Network w l) (p b x y : ℕ) : ℤ :=
  (x:ℤ)+y-2*∑ u : Threads w, (layout net p b u).potential x y
noncomputable def jumps {s l} {w : Cell s→ℤ} (net : Network w l) (p b x y : ℕ) :=
  ∑ j : Jobs w, jump p b (src net j) (dst j) x y
noncomputable def topHeight {s l} {w : Cell s→ℤ} (net : Network w l) (p b x y : ℕ) :=
  height net p b x y+6*jumps net p b x y
noncomputable def coloring {s l} {w : Cell s→ℤ} (net : Network w l) (p b x y : ℕ) :=
  modColor (height net p b x y)

theorem corrected {s l p b} {w : Cell s→ℤ} (net : Network w l) (sep : Separate w) (hl : 2≤l)
    (hp : p=b+l) {x y : ℕ} (at0 : mesh p b x y) (at1 : mesh p b (x+1) y) (u : Threads w) :
    let r:=layout net p b u
    r.potential (x+1) y-r.potential x y=mark (r.crossX x y) +
      (jump p b (src net u.1) (dst u.1) (x+1) y-jump p b (src net u.1) (dst u.1) x y) := by
  let r:=layout net p b u
  let a:=src net u.1
  let t:=dst u.1
  obtain ⟨_,_,shi,thi,slo,tlo,order⟩:=margins net sep hp u
  have hstart : mark (x=r.start)*mark (r.hi<y)=mark (x=beginX p b a)*mark (ceilingY p a≤y) := by
    change mark (x=beginX p b a)*_=_
    by_cases eq : x=beginX p b a
    · subst x
      have away:=rem_interior (a:=a.1.val) (p:=p) (b:=b) (x:=beginX p b a+1)
        (by dsimp [beginX,xbase]; omega) (by dsimp [beginX,xbase]; omega)
      have gap : y%p≤b := at1.resolve_left (by omega)
      have cut:=threshold_at_gap (a:=a.2.val) (p:=p) (b:=b) (t:=r.hi) shi thi gap
      change (r.hi<y) ↔ ceilingY p a≤y at cut
      rw [cut]
    · simp [eq]
  have hstop : mark (x=r.stop)*mark (r.lo<y)=mark (x=finishX p t)*mark (ceilingY p t≤y) := by
    change mark (x=finishX p t)*_=_
    by_cases eq : x=finishX p t
    · subst x
      have away:=rem_interior (a:=t.1.val) (p:=p) (b:=b) (x:=finishX p t)
        (by dsimp [finishX,xbase]; omega) (by dsimp [finishX,xbase]; omega)
      have gap : y%p≤b := at0.resolve_left (by omega)
      have cut:=threshold_at_gap (a:=t.2.val) (p:=p) (b:=b) (t:=r.lo) slo tlo gap
      change (r.lo<y) ↔ ceilingY p t≤y at cut
      rw [cut]
    · simp [eq]
  change r.potential (x+1) y-r.potential x y=_
  rw [Route.dx _ _ _ order,hstart,hstop,jump,jump,cut_dx]
  ring

theorem dx {s l p b} {w : Cell s→ℤ} (net : Network w l) (sep : Separate w) (hl : 2≤l) (hp : p=b+l)
    {x y : ℕ} (at0 : mesh p b x y) (at1 : mesh p b (x+1) y) :
    coloring net p b x y≠coloring net p b (x+1) y ∧
      step (coloring net p b x y) (coloring net p b (x+1) y)=topHeight net p b (x+1) y-topHeight net p b x y := by
  let used := fun u : Threads w => (layout net p b u).crossX x y
  have load:=unique_load used (unique_h net sep hp x y)
  have balance : (∑ u : Threads w, (layout net p b u).potential (x+1) y)-
      (∑ u : Threads w, (layout net p b u).potential x y)=(∑ u, mark (used u))+
      3*(jumps net p b (x+1) y-jumps net p b x y) := by
    rw [←sum_sub_distrib]
    simp_rw [corrected net sep hl hp at0 at1]
    rw [sum_add_distrib,three (fun j : Jobs w => jump p b (src net j) (dst j) (x+1) y-jump p b (src net j) (dst j) x y)]
    simp only [jumps,sum_sub_distrib,used]
  have val : topHeight net p b (x+1) y-topHeight net p b x y=1 ∨ topHeight net p b (x+1) y-topHeight net p b x y= -1 := by
    simp only [topHeight,height,Nat.cast_add,Nat.cast_one]
    rcases load with v|v
    · left; omega
    · right; omega
  have same (z t : ℕ) : modColor (topHeight net p b z t)=coloring net p b z t := by
    unfold topHeight coloring
    rw [show 6*jumps net p b z t=3*(2*jumps net p b z t) by ring,modColor_shift]
  simpa only [same] using color_step val

theorem dy {s l p b} {w : Cell s→ℤ} (net : Network w l) (sep : Separate w) (hl : 2≤l) (hp : p=b+l)
    {x y : ℕ} (at1 : mesh p b x (y+1)) : coloring net p b x y≠coloring net p b x (y+1) ∧
      step (coloring net p b x y) (coloring net p b x (y+1))=height net p b x (y+1)-height net p b x y := by
  let used := fun u : Threads w => (layout net p b u).crossY x y
  have load:=unique_load used (unique_v net sep hl hp x y at1)
  have balance : (∑ u : Threads w, (layout net p b u).potential x (y+1))-
      (∑ u : Threads w, (layout net p b u).potential x y)=∑ u, mark (used u) := by
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro u hu
    have lim:=margins net sep hp u
    exact Route.dy _ _ _ lim.1 lim.2.1
  apply color_step
  simp only [height,Nat.cast_add,Nat.cast_one]
  rcases load with z|z
  · left; omega
  · right; omega

theorem legal_net {s l p b D} {w : Cell s→ℤ} (net : Network w l) (sep : Separate w) (hl : 2≤l) (hp : p=b+l) :
    legal D p b (coloring net p b) := by
  intro x hx y hy at0
  exact ⟨fun _ at1 => (dx net sep hl hp at0 at1).1,fun _ at1 => (dy net sep hl hp at1).1⟩

theorem rim_net {s l p b} {w : Cell s→ℤ} (net : Network w l) (sep : Separate w) (hp : p=b+l) :
    rim (s*p+b) (coloring net p b) := by
  let D:=s*p+b
  intro x hx y hy boundary
  have sufficient (val : ∃ z : ℤ, height net p b x y=(x:ℤ)+y+3*z) :
      (coloring net p b x y).val=(x+y)%3 := by
    obtain ⟨z,eq⟩:=val
    simp only [coloring,eq,modColor]; omega
  apply sufficient
  rcases boundary with rfl|rfl|rfl|rfl
  · exact ⟨0,by simp [height,Route.potential]⟩
  · have vanish (u : Threads w) : (layout net p b u).potential D y=0 := by
      have end' : (layout net p b u).stop<D := by
        have v:=dim_bound p b (dst u.1).1.isLt
        change xbase p (dst u.1)+p≤D at v
        change xbase p (dst u.1)+p-1<D
        have pos:=(net.laneT u).isLt
        omega
      have lim:=margins net sep hp u
      have bend : (layout net p b u).bend<D := by omega
      have start : (layout net p b u).start<D := by omega
      simp [Route.potential,end',bend,start]
    exact ⟨0,by change height net p b D y=_; simp [height,vanish,D]⟩
  · exact ⟨0,by simp [height,Route.potential]⟩
  · have top (u : Threads w) : (layout net p b u).potential x D =
        mark (beginX p b (src net u.1)<x)-mark (finishX p (dst u.1)<x) := by
      have lim:=margins net sep hp u
      have by':=dim_bound p b (src net u.1).2.isLt
      change ceilingY p (src net u.1)≤D at by'
      have h : (layout net p b u).hi<D := by omega
      have low : (layout net p b u).lo<D := by omega
      simp only [Route.potential,mark_true _ h,mark_true _ low,mul_one,sub_self,mul_zero,add_zero]
      rfl
    refine ⟨-2*∑ j : Jobs w, (mark (beginX p b (src net j)<x)-mark (finishX p (dst j)<x)),?_⟩
    change height net p b x D=_
    simp only [height,top,three (fun j : Jobs w => mark (beginX p b (src net j)<x)-mark (finishX p (dst j)<x))]
    ring

theorem corners {s l p b : ℕ} (a t z : Cell s) (hl : 2≤l) (hp : p=b+l) :
    let x:=z.1.val*p+b
    let y:=z.2.val*p+b
    jump p b a t (x+l) y-jump p b a t x y-jump p b a t (x+l) (y+l)+jump p b a t x (y+l)=
      mark (z=t)-mark (z=a) := by
  let x:=z.1.val*p+b
  let y:=z.2.val*p+b
  have bump (r t : ℕ) : (r*p+b<t*p+p ∧ t*p+p≤r*p+b+l) ↔ r=t := by
    constructor
    · rintro ⟨lo,hi⟩
      apply block_index (p:=p) (x:=t*p+p-1) <;> omega
    · rintro rfl; omega
  have west (t : Cell s) : (x≤beginX p b t ∧ beginX p b t<x+l) ↔ z.1.val=t.1.val := by
    constructor
    · rintro ⟨lo,hi⟩
      apply block_index (p:=p) (x:=beginX p b t)
      all_goals dsimp [x,beginX,xbase] at *; omega
    · intro eq; simp only [x,beginX,xbase,eq]; omega
  have east (t : Cell s) : (x≤finishX p t ∧ finishX p t<x+l) ↔ z.1.val=t.1.val := by
    constructor
    · rintro ⟨lo,hi⟩
      apply block_index (p:=p) (x:=finishX p t)
      all_goals dsimp [x,finishX,xbase] at *; omega
    · intro eq; simp only [x,finishX,xbase,eq]; omega
  have row (t : Cell s) : (y<ceilingY p t ∧ ceilingY p t≤y+l) ↔ z.2.val=t.2.val :=
    bump z.2.val t.2.val
  have pair (t : Cell s) : (z.1.val=t.1.val ∧ z.2.val=t.2.val) ↔ z=t := by
    constructor
    · rintro ⟨i,j⟩; exact Prod.ext (Fin.ext i) (Fin.ext j)
    · rintro rfl; exact ⟨rfl,rfl⟩
  have single (t : Cell s) :
      jump p b a t (x+l) y-jump p b a t x y-jump p b a t (x+l) (y+l)+jump p b a t x (y+l)=
      mark (z=t)-mark (z=a) := by
    unfold jump
    rw [cut_mixed,west,east,row,row,mark_mul,mark_mul,pair,pair]
  exact single t

theorem mass {s : ℕ} (d : Cell s→ℕ) (z : Cell s) : (∑ q : UnitAt d, mark (z=q.1))=(d z:ℤ) := by
  rw [Fintype.sum_sigma]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [sum_eq_single z,mark_true _ rfl,mul_one]
  · intro t _ ne; simp [ne.symm]
  · simp

theorem wound {s l p b} {w : Cell s→ℤ} (net : Network w l) (sep : Separate w) (hl : 2≤l)
    (hp : p=b+l) (z : Cell s) : circ (coloring net p b) (z.1.val*p+b) (z.2.val*p+b) l l=6*w z := by
  let x:=z.1.val*p+b
  let y:=z.2.val*p+b
  have charge : jumps net p b (x+l) y-jumps net p b x y-jumps net p b (x+l) (y+l)+jumps net p b x (y+l)=w z := by
    unfold jumps
    rw [←sum_sub_distrib,←sum_sub_distrib,←sum_add_distrib]
    have each (j : Jobs w) :
        jump p b (src net j) (dst j) (x+l) y-jump p b (src net j) (dst j) x y-
        jump p b (src net j) (dst j) (x+l) (y+l)+jump p b (src net j) (dst j) x (y+l)=
        mark (z=dst j)-mark (z=src net j) := corners (src net j) (dst j) z hl hp
    rw [sum_congr rfl (fun j _ => each j),sum_sub_distrib]
    have red : (∑ j : Jobs w, mark (z=src net j))=(minus w z:ℤ) := by
      calc
        _ = ∑ q : UnitAt (minus w), mark (z=q.1) := Equiv.sum_comp net.assign (fun q => mark (z=q.1))
        _ = _ := mass (minus w) z
    rw [red,show (∑ j : Jobs w, mark (z=dst j))=(plus w z:ℤ) from mass (plus w) z]
    exact (difference w z).symm
  have low (i : ℕ) : (i*p+b)%p≤b := by simp [Nat.add_mod,Nat.mod_eq_of_lt (show b<p by omega)]
  have high (i : ℕ) : (i*p+b+l)%p≤b := by rw [Nat.add_assoc,←hp]; simp
  have horizont (x y n : ℕ) (line : y%p≤b) :
      east (coloring net p b) x y n=topHeight net p b (x+n) y-topHeight net p b x y := by
    apply integral (P:=fun i => topHeight net p b i y)
    intro i hi; exact (dx net sep hl hp (Or.inr line) (Or.inr line)).2
  have vert (x y n : ℕ) (line : x%p≤b) :
      north (coloring net p b) x y n=height net p b x (y+n)-height net p b x y := by
    apply integral (P:=fun j => height net p b x j)
    intro i hi; exact (dy net sep hl hp (Or.inl line)).2
  change circ (coloring net p b) x y l l=_
  rw [circ,horizont x y l (low _),vert (x+l) y l (high _),horizont x (y+l) l (high _),vert x y l (low _)]
  simp only [topHeight]
  linarith

theorem characterization {s l b : ℕ} (hl : 2≤l) (w : Cell s→ℤ) (sep : Separate w) :
    possible b l w ↔ (∑ h,w h)=0 ∧ (∀ h,3*(w h).natAbs≤2*l) ∧
      ∀ I : Finset (Cell s), (∀ h∈I, ∀ a, Before a h → a∈I) → (∑ h∈I,w h)≤0 := by
  let p:=b+l
  have bp : b<p := by dsimp [p]; omega
  constructor
  · rintro ⟨f,law,pin,wind⟩
    exact ⟨conservation law pin bp rfl wind,individual wind,ideals law pin bp rfl wind⟩
  · rintro ⟨total,cap,cuts⟩
    obtain ⟨net⟩:=network_exists w total cap cuts
    exact ⟨coloring net p b,legal_net net sep hl rfl,rim_net net sep rfl,wound net sep hl rfl⟩

end PEqualNP.Outside.L_lib_2638_aux.Several

namespace PEqualNP.Outside.L_lib_2638_aux

open PEqualNP.Outside.L_lib_2638_aux PEqualNP.Outside.L_lib_2638_aux.General PEqualNP.Outside.L_lib_2638_aux.Several in
theorem mainSibling : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ s b l : ℕ, 0 < s → 0 < b → 2 ≤ l →
  let p := b+l
  let D := s*p+b
  let mesh := fun (x y : ℕ) => x % p ≤ b ∨ y % p ≤ b
  let C := ℕ → ℕ → Fin 3
  let legal := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, mesh x y →
    (x < D → mesh (x+1) y → f x y ≠ f (x+1) y) ∧
    (y < D → mesh x (y+1) → f x y ≠ f x (y+1))
  let rim := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, x=0 ∨ x=D ∨ y=0 ∨ y=D →
    (f x y).val = (x+y) % 3
  let step := fun (a c : Fin 3) => if (a.val+1) % 3 = c.val then (1 : ℤ) else -1
  let hx := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f (x+i) y) (f (x+i+1) y)
  let vy := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f x (y+i)) (f x (y+i+1))
  let around := fun (f : C) (x y : ℕ) =>
    hx f x y + vy f (x+l) y - hx f x (y+l) - vy f x y
  let F := Fin s × Fin s
  let V := F → ℤ
  let fits := fun (w : V) => ∃ f : C, legal f ∧ rim f ∧
    ∀ i : F, around f (i.1.val*p+b) (i.2.val*p+b) = 6*w i
  let before := fun (a h : F) => a.1 ≤ h.1 ∧ h.2 ≤ a.2
  ∀ w : V, (∀ a h : F, w a ≠ 0 → w h ≠ 0 → a ≠ h → a.1 ≠ h.1 ∧ a.2 ≠ h.2) →
    (fits w ↔
      (∑ h : F, w h) = 0 ∧ (∀ h : F, 3*(w h).natAbs ≤ 2*l) ∧
      ∀ I : Finset F, (∀ h ∈ I, ∀ a : F, before a h → a ∈ I) → (∑ h ∈ I, w h) ≤ 0)) := by
  intro s b l hs hb hl
  dsimp only
  intro w separated
  simpa only [possible,Separate,Before,legal,mesh,rim,circ,east,north,path,step,normalize_ite] using
    characterization (b:=b) hl w separated

end PEqualNP.Outside.L_lib_2638_aux

namespace PEqualNP.Outside.L_lib_2638_aux.T2

open Finset

def nx {s : ℕ} (v : Fin s) : Fin s := ⟨(v.val + 1) % s, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) v.isLt)⟩

def arcS {s : ℕ} (w : Fin s → ℤ) (u v : Fin s) : ℤ :=
  ∑ j : Fin s, if (j.val + s - u.val) % s < (v.val + s - u.val) % s then w j else 0

def cdist {s : ℕ} (lo hi : Fin s → ℤ) (u v : Fin s) : ℤ := min (arcS hi u v) (-arcS lo v u)

def spanS {s : ℕ} (lo hi : Fin s → ℤ) : ℕ :=
  Finset.univ.sup fun u : Fin s => Finset.univ.sup fun v : Fin s => (-(cdist lo hi u v)).toNat

def swingS {s : ℕ} (w : Fin s → ℤ) : ℕ :=
  Finset.univ.sup fun u : Fin s => Finset.univ.sup fun v : Fin s => (arcS w u v).toNat

def kpos {s : ℕ} (v : Bool × Fin s) (j : Fin s) : ℕ :=
  if v.1 then s - 1 - (j.val + s - v.2.val) % s else (j.val + s - v.2.val) % s

def prof {s : ℕ} (v : Bool × Fin s) (w : Fin s → ℤ) (h : Fin s × Fin s) : ℤ :=
  ∑ j : Fin s, if h.1.val = kpos v j ∧ h.2.val = s - 1 - kpos v j then w j else 0

def closedI {s : ℕ} (I : Finset (Fin s × Fin s)) : Prop :=
  ∀ h ∈ I, ∀ a : Fin s × Fin s, (a.1 ≤ h.1 ∧ h.2 ≤ a.2) → a ∈ I

def servesS {s : ℕ} (lo hi : Fin s → ℤ) (A B : Finset (Fin s)) (w : Fin s → ℤ) : Prop :=
  (∀ j, lo j ≤ w j ∧ w j ≤ hi j) ∧ (∑ j, w j) = 0 ∧
    (∀ a ∈ A, ∀ u, arcS w a u ≤ 0) ∧ ∀ b ∈ B, ∀ u, 0 ≤ arcS w b u

def critS {s : ℕ} (lo hi : Fin s → ℤ) (A B : Finset (Fin s)) : Prop :=
  (∀ a ∈ A, ∀ u, 0 ≤ cdist lo hi u a) ∧ (∀ b ∈ B, ∀ v, 0 ≤ cdist lo hi b v) ∧
    ∀ a ∈ A, ∀ b ∈ B, (spanS lo hi : ℤ) ≤ cdist lo hi b a

end PEqualNP.Outside.L_lib_2638_aux.T2

namespace PEqualNP.Outside.L_lib_2638_aux.T2

open Finset

theorem g4_res {s : ℕ} (a b : ℕ) (ha : a < s) (hb : b < s) :
    ((a + s - b) % s = a - b ∧ b ≤ a) ∨ ((a + s - b) % s = a + s - b ∧ a < b) := by
  by_cases h : b ≤ a
  · left
    refine ⟨?_, h⟩
    have e : a + s - b = (a - b) + s := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · right
    exact ⟨Nat.mod_eq_of_lt (by omega), by omega⟩

theorem g4_nxval {s : ℕ} (v : Fin s) :
    ((nx v).val = v.val + 1 ∧ v.val + 1 < s) ∨ ((nx v).val = 0 ∧ v.val + 1 = s) := by
  have hv := v.isLt
  show ((v.val + 1) % s = v.val + 1 ∧ v.val + 1 < s) ∨ ((v.val + 1) % s = 0 ∧ v.val + 1 = s)
  by_cases h : v.val + 1 < s
  · left; exact ⟨Nat.mod_eq_of_lt h, h⟩
  · right
    have h2 : v.val + 1 = s := by omega
    refine ⟨?_, h2⟩
    rw [h2, Nat.mod_self]

theorem g4_self_res {s : ℕ} (u : Fin s) : (u.val + s - u.val) % s = 0 := by
  rw [Nat.add_sub_cancel_left, Nat.mod_self]

theorem arcS_self {s : ℕ} (w : Fin s → ℤ) (u : Fin s) : arcS w u u = 0 := by
  unfold arcS
  apply Finset.sum_eq_zero
  intro j _
  rw [g4_self_res u]
  simp

theorem arcS_mono {s : ℕ} (w w' : Fin s → ℤ) (h : ∀ j, w j ≤ w' j) (u v : Fin s) :
    arcS w u v ≤ arcS w' u v := by
  unfold arcS
  apply Finset.sum_le_sum
  intro j _
  split_ifs
  · exact h j
  · exact le_refl _

theorem arcS_nx {s : ℕ} (w : Fin s → ℤ) (u v : Fin s) :
    arcS w u (nx v) = arcS w u v + w v - (if nx v = u then ∑ j, w j else 0) := by
  have key : ∀ j : Fin s,
      (if (j.val + s - u.val) % s < ((nx v).val + s - u.val) % s then w j else 0) =
      (if (j.val + s - u.val) % s < (v.val + s - u.val) % s then w j else 0)
        + (if j = v then w j else 0) - (if nx v = u then w j else 0) := by
    intro j
    have h1 := g4_res j.val u.val j.isLt u.isLt
    have h2 := g4_res v.val u.val v.isLt u.isLt
    have h3 := g4_res (nx v).val u.val (nx v).isLt u.isLt
    have h5 := g4_nxval v
    simp only [Fin.ext_iff]
    split_ifs <;> omega
  unfold arcS
  rw [Finset.sum_congr rfl (fun j _ => key j), Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq']
  by_cases h : nx v = u <;> simp [h]

theorem arcS_compl {s : ℕ} (w : Fin s → ℤ) (u v : Fin s) :
    arcS w u v + arcS w v u = if u = v then 0 else ∑ j, w j := by
  unfold arcS
  rw [← Finset.sum_add_distrib]
  split_ifs with huv
  · subst huv
    apply Finset.sum_eq_zero
    intro j _
    rw [g4_self_res u]
    simp
  · apply Finset.sum_congr rfl
    intro j _
    have huv' : u.val ≠ v.val := fun h => huv (Fin.ext h)
    have h1 := g4_res j.val u.val j.isLt u.isLt
    have h2 := g4_res v.val u.val v.isLt u.isLt
    have h3 := g4_res j.val v.val j.isLt v.isLt
    have h4 := g4_res u.val v.val u.isLt v.isLt
    split_ifs <;> omega

theorem arcS_shift {s : ℕ} (w : Fin s → ℤ) (hw : ∑ j, w j = 0) (z u v : Fin s) :
    arcS w u v = arcS w z v - arcS w z u := by
  have key : ∀ j : Fin s,
      (if (j.val + s - u.val) % s < (v.val + s - u.val) % s then w j else 0) =
      (if (j.val + s - z.val) % s < (v.val + s - z.val) % s then w j else 0)
        - (if (j.val + s - z.val) % s < (u.val + s - z.val) % s then w j else 0)
        + (if (v.val + s - z.val) % s < (u.val + s - z.val) % s then w j else 0) := by
    intro j
    have h1 := g4_res j.val u.val j.isLt u.isLt
    have h2 := g4_res v.val u.val v.isLt u.isLt
    have h3 := g4_res j.val z.val j.isLt z.isLt
    have h4 := g4_res v.val z.val v.isLt z.isLt
    have h5 := g4_res u.val z.val u.isLt z.isLt
    split_ifs <;> omega
  unfold arcS
  rw [Finset.sum_congr rfl (fun j _ => key j), Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hc : (∑ j : Fin s,
      if (v.val + s - z.val) % s < (u.val + s - z.val) % s then w j else 0) = 0 := by
    by_cases h : (v.val + s - z.val) % s < (u.val + s - z.val) % s
    · simp only [h, ite_true]; exact hw
    · simp [h]
  rw [hc, add_zero]

theorem g4_nx_inj {s : ℕ} : Function.Injective (nx : Fin s → Fin s) := by
  intro a b h
  have ha := g4_nxval a
  have hb := g4_nxval b
  have h' := congrArg Fin.val h
  apply Fin.ext
  omega

theorem g4_sum_tele {s : ℕ} (H : Fin s → ℤ) : ∑ j : Fin s, (H (nx j) - H j) = 0 := by
  have hb : Function.Bijective (nx : Fin s → Fin s) :=
    (Finite.injective_iff_bijective).mp g4_nx_inj
  rw [Finset.sum_sub_distrib,
    Fintype.sum_bijective nx hb (fun j => H (nx j)) H (fun _ => rfl), sub_self]

theorem arcS_tele {s : ℕ} (H : Fin s → ℤ) (u v : Fin s) :
    arcS (fun j => H (nx j) - H j) u v = H v - H u := by
  have hs : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt
  have htot : ∑ j : Fin s, (H (nx j) - H j) = 0 := g4_sum_tele H
  have step : ∀ t : ℕ, arcS (fun j => H (nx j) - H j) u ⟨(u.val + t) % s, Nat.mod_lt _ hs⟩
      = H ⟨(u.val + t) % s, Nat.mod_lt _ hs⟩ - H u := by
    intro t
    induction t with
    | zero =>
      have e : (⟨(u.val + 0) % s, Nat.mod_lt _ hs⟩ : Fin s) = u :=
        Fin.ext (by simp [Nat.mod_eq_of_lt u.isLt])
      rw [e, arcS_self, sub_self]
    | succ t ih =>
      have hn : (⟨(u.val + (t + 1)) % s, Nat.mod_lt _ hs⟩ : Fin s)
          = nx ⟨(u.val + t) % s, Nat.mod_lt _ hs⟩ := by
        apply Fin.ext
        show (u.val + (t + 1)) % s = ((u.val + t) % s + 1) % s
        rw [Nat.mod_add_mod, Nat.add_assoc]
      rw [hn, arcS_nx, ih]
      split_ifs
      · linarith [htot]
      · ring
  have hv : (⟨(u.val + (v.val + s - u.val)) % s, Nat.mod_lt _ hs⟩ : Fin s) = v := by
    apply Fin.ext
    show (u.val + (v.val + s - u.val)) % s = v.val
    have e : u.val + (v.val + s - u.val) = v.val + s := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
  have := step (v.val + s - u.val)
  rwa [hv] at this

theorem sum_tele {s : ℕ} (H : Fin s → ℤ) : ∑ j : Fin s, (H (nx j) - H j) = 0 :=
  g4_sum_tele H

theorem nx_ne_self {s : ℕ} (hs : 2 ≤ s) (v : Fin s) : nx v ≠ v := by
  intro h
  have h1 := g4_nxval v
  have h2 := congrArg Fin.val h
  omega

end PEqualNP.Outside.L_lib_2638_aux.T2

namespace PEqualNP.Outside.L_lib_2638_aux.T2

open Finset

theorem g1_rcase {s : ℕ} (j b : ℕ) (hj : j < s) (hb : b < s) :
    ((j + s - b) % s = j - b ∧ b ≤ j) ∨ ((j + s - b) % s = j + s - b ∧ j < b) := by
  by_cases h : b ≤ j
  · left
    refine ⟨?_, h⟩
    have e : j + s - b = (j - b) + s := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · right
    exact ⟨Nat.mod_eq_of_lt (by omega), by omega⟩

theorem g1_addcase {s : ℕ} (r b : ℕ) (hr : r < s) (hb : b < s) :
    ((r + b) % s = r + b ∧ r + b < s) ∨ ((r + b) % s = r + b - s ∧ s ≤ r + b) := by
  by_cases h : r + b < s
  · left; exact ⟨Nat.mod_eq_of_lt h, h⟩
  · right
    refine ⟨?_, by omega⟩
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem kpos_lt {s : ℕ} (v : Bool × Fin s) (j : Fin s) : kpos v j < s := by
  have hs : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have := Nat.mod_lt (j.val + s - v.2.val) hs
  unfold kpos
  split_ifs <;> omega

theorem kpos_inj {s : ℕ} (v : Bool × Fin s) : Function.Injective (kpos v) := by
  intro j j' h
  have hs : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have h1 := Nat.mod_lt (j.val + s - v.2.val) hs
  have h2 := Nat.mod_lt (j'.val + s - v.2.val) hs
  have key : (j.val + s - v.2.val) % s = (j'.val + s - v.2.val) % s := by
    unfold kpos at h
    split_ifs at h <;> omega
  have c1 := g1_rcase j.val v.2.val j.isLt v.2.isLt
  have c2 := g1_rcase j'.val v.2.val j'.isLt v.2.isLt
  apply Fin.ext
  omega

theorem kpos_surj {s : ℕ} (v : Bool × Fin s) (k : ℕ) (hk : k < s) : ∃ j, kpos v j = k := by
  have hs : 0 < s := by omega
  obtain ⟨r, hr, hrk⟩ : ∃ r, r < s ∧ (if v.1 then s - 1 - r else r) = k := by
    by_cases hv : v.1 = true
    · exact ⟨s - 1 - k, by omega, by simp [hv]; omega⟩
    · exact ⟨k, hk, by simp [hv]⟩
  refine ⟨⟨(r + v.2.val) % s, Nat.mod_lt _ hs⟩, ?_⟩
  have ca := g1_addcase r v.2.val hr v.2.isLt
  have cr := g1_rcase ((r + v.2.val) % s) v.2.val (Nat.mod_lt _ hs) v.2.isLt
  have e : ((r + v.2.val) % s + s - v.2.val) % s = r := by omega
  unfold kpos
  simp only [e]
  exact hrk

theorem g1_prof_on {s : ℕ} (v : Bool × Fin s) (w : Fin s → ℤ) (h : Fin s × Fin s) (j : Fin s)
    (hj : kpos v j = h.1.val) (hh : h.2.val = s - 1 - h.1.val) : prof v w h = w j := by
  unfold prof
  rw [Finset.sum_eq_single j]
  · rw [if_pos ⟨hj.symm, by rw [hh, hj]⟩]
  · intro b _ hb
    rw [if_neg]
    rintro ⟨h1, _⟩
    exact hb (kpos_inj v (h1.symm.trans hj.symm))
  · intro hj'
    exact absurd (Finset.mem_univ j) hj'

theorem prof_diag {s : ℕ} (v : Bool × Fin s) (w : Fin s → ℤ) (j : Fin s) :
    prof v w (⟨kpos v j, kpos_lt v j⟩, ⟨s - 1 - kpos v j, by have := kpos_lt v j; omega⟩) = w j := by
  exact g1_prof_on v w _ j rfl rfl

theorem prof_off {s : ℕ} (v : Bool × Fin s) (w : Fin s → ℤ) (h : Fin s × Fin s)
    (hh : h.2.val ≠ s - 1 - h.1.val) : prof v w h = 0 := by
  unfold prof
  apply Finset.sum_eq_zero
  intro j _
  rw [if_neg]
  rintro ⟨h1, h2⟩
  apply hh
  omega

theorem prof_on {s : ℕ} (v : Bool × Fin s) (w : Fin s → ℤ) (h : Fin s × Fin s) (j : Fin s)
    (hj : kpos v j = h.1.val) (hh : h.2.val = s - 1 - h.1.val) : prof v w h = w j := by
  exact g1_prof_on v w h j hj hh

theorem prof_sep {s : ℕ} (v : Bool × Fin s) (w : Fin s → ℤ) :
    ∀ a h : Fin s × Fin s, prof v w a ≠ 0 → prof v w h ≠ 0 → a ≠ h → a.1 ≠ h.1 ∧ a.2 ≠ h.2 := by
  intro a h ha hh hne
  have ha' : a.2.val = s - 1 - a.1.val := by
    by_contra c
    exact ha (prof_off v w a c)
  have hh' : h.2.val = s - 1 - h.1.val := by
    by_contra c
    exact hh (prof_off v w h c)
  have la := a.1.isLt
  have lh := h.1.isLt
  constructor
  · intro e
    apply hne
    have e1 := congrArg Fin.val e
    exact Prod.ext e (Fin.ext (by omega))
  · intro e
    apply hne
    have e2 := congrArg Fin.val e
    exact Prod.ext (Fin.ext (by omega)) e

theorem prof_sum {s : ℕ} (v : Bool × Fin s) (w : Fin s → ℤ) :
    ∑ h : Fin s × Fin s, prof v w h = ∑ j, w j := by
  unfold prof
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single
    ((⟨kpos v j, kpos_lt v j⟩, ⟨s - 1 - kpos v j, by have := kpos_lt v j; omega⟩) : Fin s × Fin s)]
  · rw [if_pos ⟨rfl, rfl⟩]
  · intro b _ hb
    rw [if_neg]
    rintro ⟨h1, h2⟩
    apply hb
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  · intro hj'
    exact absurd (Finset.mem_univ _) hj'

theorem prof_bound {s : ℕ} (v : Bool × Fin s) (w : Fin s → ℤ) (l : ℕ) :
    (∀ h : Fin s × Fin s, 3 * (prof v w h).natAbs ≤ 2 * l) ↔ ∀ j, 3 * (w j).natAbs ≤ 2 * l := by
  constructor
  · intro H j
    have := H (⟨kpos v j, kpos_lt v j⟩, ⟨s - 1 - kpos v j, by have := kpos_lt v j; omega⟩)
    rwa [prof_diag] at this
  · intro H h
    by_cases hh : h.2.val = s - 1 - h.1.val
    · obtain ⟨j, hj⟩ := kpos_surj v h.1.val h.1.isLt
      rw [prof_on v w h j hj hh]
      exact H j
    · rw [prof_off v w h hh]
      simp

end PEqualNP.Outside.L_lib_2638_aux.T2

namespace PEqualNP.Outside.L_lib_2638_aux.T2

open Finset

theorem cdist_self {s : ℕ} (lo hi : Fin s → ℤ) (u : Fin s) : cdist lo hi u u = 0 := by
  unfold cdist
  rw [arcS_self, arcS_self]
  simp

theorem cdist_nx_le {s : ℕ} (hs : 2 ≤ s) (lo hi : Fin s → ℤ) (hlh : ∀ j, lo j ≤ hi j)
    (hlo : ∑ j, lo j ≤ 0) (hhi : 0 ≤ ∑ j, hi j) (u j : Fin s) :
    cdist lo hi u (nx j) ≤ cdist lo hi u j + hi j := by
  have hX := arcS_nx hi u j
  have hYc := arcS_compl lo (nx j) u
  have hY2 := arcS_nx lo u j
  have hY0c := arcS_compl lo j u
  have hn := nx_ne_self hs j
  have hl := hlh j
  unfold cdist
  by_cases h1 : j = u
  · subst h1
    rw [arcS_self, arcS_self]
    rw [arcS_self] at hX hY2
    simp only [hn, ite_false] at hX hY2 hYc
    simp only [min_def]; split_ifs <;> linarith
  · simp only [h1, ite_false] at hY0c
    by_cases h2 : nx j = u
    · subst h2
      have s1 := arcS_self hi (nx j)
      have s2 := arcS_self lo (nx j)
      simp only [ite_true] at hX hY2 hYc
      simp only [min_def]; split_ifs <;> linarith
    · simp only [h2, ite_false] at hX hY2 hYc
      simp only [min_def]; split_ifs <;> linarith

theorem cdist_le_nx {s : ℕ} (hs : 2 ≤ s) (lo hi : Fin s → ℤ) (hlh : ∀ j, lo j ≤ hi j)
    (hlo : ∑ j, lo j ≤ 0) (hhi : 0 ≤ ∑ j, hi j) (u j : Fin s) :
    cdist lo hi u j ≤ cdist lo hi u (nx j) - lo j := by
  have hX := arcS_nx hi u j
  have hYc := arcS_compl lo (nx j) u
  have hY2 := arcS_nx lo u j
  have hY0c := arcS_compl lo j u
  have hjj := arcS_nx lo j j
  have hn := nx_ne_self hs j
  have hl := hlh j
  have s3 := arcS_self lo j
  unfold cdist
  by_cases h1 : j = u
  · subst h1
    rw [arcS_self, arcS_self]
    rw [arcS_self] at hX hY2
    simp only [hn, ite_false] at hX hY2 hYc
    simp only [min_def]; split_ifs <;> linarith
  · simp only [h1, ite_false] at hY0c
    by_cases h2 : nx j = u
    · subst h2
      have s1 := arcS_self hi (nx j)
      have s2 := arcS_self lo (nx j)
      simp only [hn, ite_true, ite_false] at hX hY2 hYc hjj hY0c
      simp only [min_def]; split_ifs <;> linarith
    · simp only [h2, ite_false] at hX hY2 hYc
      simp only [min_def]; split_ifs <;> linarith

theorem arcS_le_cdist {s : ℕ} (lo hi w : Fin s → ℤ) (hw : ∀ j, lo j ≤ w j ∧ w j ≤ hi j)
    (hsum : ∑ j, w j = 0) (u v : Fin s) : arcS w u v ≤ cdist lo hi u v := by
  unfold cdist
  have h1 := arcS_mono w hi (fun j => (hw j).2) u v
  have h2 := arcS_mono lo w (fun j => (hw j).1) v u
  have h3 : arcS w u v + arcS w v u = 0 := by
    rw [arcS_compl]; split_ifs <;> simp [hsum]
  exact le_min h1 (by linarith)

end PEqualNP.Outside.L_lib_2638_aux.T2

namespace PEqualNP.Outside.L_lib_2638_aux.T2

open Finset

def g2_d {s : ℕ} (k : ℕ) (hk : k < s) : Fin s × Fin s := (⟨k, hk⟩, ⟨s - 1 - k, by omega⟩)

def g2_P {s : ℕ} (v : Bool × Fin s) (w : Fin s → ℤ) (t : ℕ) : ℤ :=
  ∑ j : Fin s, if kpos v j < t then w j else 0

def g2_Q {s : ℕ} (a : Fin s) (w : Fin s → ℤ) (m : ℕ) : ℤ :=
  ∑ j : Fin s, if (j.val + s - a.val) % s < m then w j else 0

theorem g2_mod {s x : ℕ} (hx : x < 2 * s) : x % s = if x < s then x else x - s := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem g2_sum_eq {s : ℕ} (v : Bool × Fin s) (w : Fin s → ℤ) (I : Finset (Fin s × Fin s)) :
    ∑ h ∈ I, prof v w h = ∑ j, if g2_d (kpos v j) (kpos_lt v j) ∈ I then w j else 0 := by
  unfold prof
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← Finset.sum_ite_eq I (g2_d (kpos v j) (kpos_lt v j)) (fun _ => w j)]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  have key : (h.1.val = kpos v j ∧ h.2.val = s - 1 - kpos v j) ↔
      g2_d (kpos v j) (kpos_lt v j) = h := by
    constructor
    · rintro ⟨h1, h2⟩
      exact Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm)
    · rintro rfl
      exact ⟨rfl, rfl⟩
  by_cases hc : g2_d (kpos v j) (kpos_lt v j) = h
  · rw [ite_eq_left hc, ite_eq_left (key.mpr hc)]
  · rw [ite_eq_right hc, ite_eq_right (fun h' => hc (key.mp h'))]

theorem g2_closed_prefix {s : ℕ} (I : Finset (Fin s × Fin s)) (hI : closedI I) :
    ∃ t ≤ s, ∀ k (hk : k < s), g2_d k hk ∈ I ↔ k < t := by
  classical
  have hex : ∃ k, ¬ (∃ hk : k < s, g2_d k hk ∈ I) := ⟨s, fun ⟨hk, _⟩ => by omega⟩
  refine ⟨Nat.find hex, Nat.find_min' hex (fun ⟨hk, _⟩ => by omega), ?_⟩
  intro k hk
  constructor
  · intro hm
    by_contra hlt
    apply Nat.find_spec hex
    refine ⟨by omega, ?_⟩
    exact hI _ hm _ ⟨Fin.mk_le_mk.mpr (by omega), Fin.mk_le_mk.mpr (by omega)⟩
  · intro hlt
    obtain ⟨_, h⟩ := not_not.mp (Nat.find_min hex hlt)
    exact h

def g2_It (s t : ℕ) : Finset (Fin s × Fin s) :=
  univ.filter (fun h => h.1.val < t ∧ s - t ≤ h.2.val)

theorem g2_closed_It (s t : ℕ) : closedI (g2_It s t) := by
  intro h hh a ha
  obtain ⟨h1, h2⟩ := ha
  simp only [g2_It, Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
  rw [Fin.le_def] at h1 h2
  omega

theorem g2_mem_It {s t : ℕ} (ht : t ≤ s) (k : ℕ) (hk : k < s) : g2_d k hk ∈ g2_It s t ↔ k < t := by
  simp only [g2_It, g2_d, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

theorem g2_key {s : ℕ} (v : Bool × Fin s) (w : Fin s → ℤ) :
    (∀ I : Finset (Fin s × Fin s), closedI I → ∑ h ∈ I, prof v w h ≤ 0) ↔
      ∀ t ≤ s, g2_P v w t ≤ 0 := by
  constructor
  · intro h t ht
    have := h (g2_It s t) (g2_closed_It s t)
    rw [g2_sum_eq] at this
    have e : ∑ j, (if g2_d (kpos v j) (kpos_lt v j) ∈ g2_It s t then w j else 0) = g2_P v w t := by
      unfold g2_P
      refine sum_congr rfl (fun j _ => ?_)
      simp only [g2_mem_It ht]
    rwa [e] at this
  · intro h I hI
    obtain ⟨t, ht, hiff⟩ := g2_closed_prefix I hI
    rw [g2_sum_eq]
    have e : ∑ j, (if g2_d (kpos v j) (kpos_lt v j) ∈ I then w j else 0) = g2_P v w t := by
      unfold g2_P
      refine sum_congr rfl (fun j _ => ?_)
      simp only [hiff]
    rw [e]
    exact h t ht

theorem g2_arc_Q {s : ℕ} (a u : Fin s) (w : Fin s → ℤ) :
    arcS w a u = g2_Q a w ((u.val + s - a.val) % s) := by
  rfl

theorem g2_Q_s {s : ℕ} (a : Fin s) (w : Fin s → ℤ) : g2_Q a w s = ∑ j, w j := by
  unfold g2_Q
  refine sum_congr rfl (fun j _ => ?_)
  have := j.isLt
  rw [ite_eq_left (Nat.mod_lt _ (by omega))]

theorem g2_range {s : ℕ} (a : Fin s) (w : Fin s → ℤ) (R : ℤ → Prop) (h0 : R (∑ j, w j)) :
    (∀ m ≤ s, R (g2_Q a w m)) ↔ ∀ u, R (arcS w a u) := by
  constructor
  · intro h u
    rw [g2_arc_Q]
    exact h _ (Nat.le_of_lt (Nat.mod_lt _ (by have := u.isLt; omega)))
  · intro h m hm
    rcases Nat.lt_or_ge m s with hlt | hge
    · have hs : 0 < s := by omega
      set u : Fin s := ⟨(m + a.val) % s, Nat.mod_lt _ hs⟩ with hu
      have hu' : u.val = (m + a.val) % s := rfl
      have ha := a.isLt
      have e : (u.val + s - a.val) % s = m := by
        rw [hu']
        have h1 := g2_mod (s := s) (x := m + a.val) (by omega)
        split_ifs at h1 with c1
        · rw [h1]
          have h2 := g2_mod (s := s) (x := m + a.val + s - a.val) (by omega)
          split_ifs at h2 with c2 <;> omega
        · rw [h1]
          have h2 := g2_mod (s := s) (x := m + a.val - s + s - a.val) (by omega)
          split_ifs at h2 with c2 <;> omega
      have := h u
      rwa [g2_arc_Q, e] at this
    · have : m = s := by omega
      subst this
      rw [g2_Q_s]
      exact h0

theorem g2_P_false {s : ℕ} (a : Fin s) (w : Fin s → ℤ) (t : ℕ) : g2_P (false, a) w t = g2_Q a w t := by
  simp [g2_P, g2_Q, kpos]

theorem g2_P_true {s : ℕ} (b : Fin s) (w : Fin s → ℤ) (t : ℕ) :
    g2_P (true, b) w t = ∑ j, w j - g2_Q b w (s - t) := by
  unfold g2_P g2_Q
  rw [← Finset.sum_sub_distrib]
  refine sum_congr rfl (fun j _ => ?_)
  show (if s - 1 - (j.val + s - b.val) % s < t then w j else 0) =
    w j - (if (j.val + s - b.val) % s < s - t then w j else 0)
  have := Nat.mod_lt (j.val + s - b.val) (show 0 < s by have := j.isLt; omega)
  by_cases c : s - 1 - (j.val + s - b.val) % s < t
  · rw [ite_eq_left c, ite_eq_right (by omega)]
    ring
  · rw [ite_eq_right c, ite_eq_left (by omega)]
    ring

theorem prof_ideal_false {s : ℕ} (a : Fin s) (w : Fin s → ℤ) (hw : ∑ j, w j = 0) :
    (∀ I : Finset (Fin s × Fin s), closedI I → ∑ h ∈ I, prof (false, a) w h ≤ 0) ↔
      ∀ u, arcS w a u ≤ 0 := by
  rw [g2_key, ← g2_range a w (fun x => x ≤ 0) (by simp [hw])]
  simp only [g2_P_false]

theorem prof_ideal_true {s : ℕ} (b : Fin s) (w : Fin s → ℤ) (hw : ∑ j, w j = 0) :
    (∀ I : Finset (Fin s × Fin s), closedI I → ∑ h ∈ I, prof (true, b) w h ≤ 0) ↔
      ∀ u, 0 ≤ arcS w b u := by
  rw [g2_key, ← g2_range b w (fun x => 0 ≤ x) (by simp [hw])]
  simp only [g2_P_true, hw, zero_sub, neg_nonpos]
  constructor
  · intro h m hm
    have := h (s - m) (by omega)
    rwa [show s - (s - m) = m by omega] at this
  · intro h t _
    exact h (s - t) (by omega)

end PEqualNP.Outside.L_lib_2638_aux.T2

namespace PEqualNP.Outside.L_lib_2638_aux.T2

open Finset

theorem g5_span_ge {s : ℕ} (lo hi : Fin s → ℤ) (u v : Fin s) :
    -(cdist lo hi u v) ≤ (spanS lo hi : ℤ) := by
  have h1 : (-(cdist lo hi u v)).toNat ≤
      Finset.univ.sup (fun v : Fin s => (-(cdist lo hi u v)).toNat) :=
    Finset.le_sup (f := fun v : Fin s => (-(cdist lo hi u v)).toNat) (Finset.mem_univ v)
  have h2 : Finset.univ.sup (fun v : Fin s => (-(cdist lo hi u v)).toNat) ≤ spanS lo hi :=
    Finset.le_sup (f := fun u : Fin s => Finset.univ.sup fun v : Fin s => (-(cdist lo hi u v)).toNat)
      (Finset.mem_univ u)
  have h3 : -(cdist lo hi u v) ≤ ((-(cdist lo hi u v)).toNat : ℤ) := Int.self_le_toNat _
  have h4 : ((-(cdist lo hi u v)).toNat : ℤ) ≤ (spanS lo hi : ℤ) := by exact_mod_cast h1.trans h2
  linarith

theorem g5_swing_ge {s : ℕ} (w : Fin s → ℤ) (u v : Fin s) : arcS w u v ≤ (swingS w : ℤ) := by
  have h1 : (arcS w u v).toNat ≤ Finset.univ.sup (fun v : Fin s => (arcS w u v).toNat) :=
    Finset.le_sup (f := fun v : Fin s => (arcS w u v).toNat) (Finset.mem_univ v)
  have h2 : Finset.univ.sup (fun v : Fin s => (arcS w u v).toNat) ≤ swingS w :=
    Finset.le_sup (f := fun u : Fin s => Finset.univ.sup fun v : Fin s => (arcS w u v).toNat)
      (Finset.mem_univ u)
  have h3 : arcS w u v ≤ ((arcS w u v).toNat : ℤ) := Int.self_le_toNat _
  have h4 : ((arcS w u v).toNat : ℤ) ≤ (swingS w : ℤ) := by exact_mod_cast h1.trans h2
  linarith

theorem g5_swing_le {s : ℕ} (w : Fin s → ℤ) (R : ℤ) (hR : 0 ≤ R) (h : ∀ u v, arcS w u v ≤ R) :
    (swingS w : ℤ) ≤ R := by
  have : swingS w ≤ R.toNat := by
    apply Finset.sup_le
    intro u _
    apply Finset.sup_le
    intro v _
    exact Int.toNat_le_toNat (h u v)
  have h2 : ((R.toNat : ℕ) : ℤ) = R := Int.toNat_of_nonneg hR
  have h3 : (swingS w : ℤ) ≤ ((R.toNat : ℕ) : ℤ) := by exact_mod_cast this
  linarith

theorem g5_compl {s : ℕ} (w : Fin s → ℤ) (hsum : ∑ j, w j = 0) (u v : Fin s) :
    arcS w v u = -arcS w u v := by
  have := arcS_compl w u v
  rw [hsum] at this
  split_ifs at this <;> linarith

theorem g5_part2 {s : ℕ} (lo hi : Fin s → ℤ) (A B : Finset (Fin s)) (w : Fin s → ℤ)
    (hw : servesS lo hi A B w) : spanS lo hi ≤ swingS w := by
  obtain ⟨hb, hsum, -, -⟩ := hw
  apply Finset.sup_le
  intro u _
  apply Finset.sup_le
  intro v _
  rw [Int.toNat_le]
  have h1 := arcS_le_cdist lo hi w hb hsum u v
  have h2 := g5_compl w hsum u v
  have h3 := g5_swing_ge w v u
  linarith

theorem g5_part1 {s : ℕ} (lo hi : Fin s → ℤ) (A B : Finset (Fin s)) (w : Fin s → ℤ)
    (hw : servesS lo hi A B w) : critS lo hi A B := by
  have hspan := g5_part2 lo hi A B w hw
  obtain ⟨hb, hsum, hA, hB⟩ := hw
  refine ⟨?_, ?_, ?_⟩
  · intro a ha u
    have h1 := arcS_le_cdist lo hi w hb hsum u a
    have h2 := g5_compl w hsum a u
    have h3 := hA a ha u
    linarith
  · intro b hb' v
    have h1 := arcS_le_cdist lo hi w hb hsum b v
    have h3 := hB b hb' v
    linarith
  · intro a ha b hb'
    have h1 := arcS_le_cdist lo hi w hb hsum b a
    have h2 : (swingS w : ℤ) ≤ arcS w b a := by
      apply g5_swing_le w _ (hB b hb' a)
      intro u v
      have e1 := arcS_shift w hsum b u v
      have e2 := arcS_shift w hsum b a v
      have e3 := hA a ha v
      have e4 := hB b hb' u
      linarith
    have h3 : (spanS lo hi : ℤ) ≤ (swingS w : ℤ) := by exact_mod_cast hspan
    linarith

theorem g5_heights {s : ℕ} (hs : 2 ≤ s) (lo hi : Fin s → ℤ) (hlh : ∀ j, lo j ≤ hi j)
    (hlo : ∑ j, lo j ≤ 0) (hhi : 0 ≤ ∑ j, hi j) (A B : Finset (Fin s))
    (hc : critS lo hi A B) :
    ∃ H : Fin s → ℤ, (∀ v, 0 ≤ H v) ∧ (∀ v, H v ≤ (spanS lo hi : ℤ)) ∧ (∀ b ∈ B, H b ≤ 0) ∧
      (∀ a ∈ A, (spanS lo hi : ℤ) ≤ H a) ∧ (∀ j, H (nx j) ≤ H j + hi j) ∧
      (∀ j, H j ≤ H (nx j) - lo j) := by
  obtain ⟨hcA, hcB, hcAB⟩ := hc
  set R : ℤ := (spanS lo hi : ℤ) with hRdef
  have hR0 : (0 : ℤ) ≤ R := Nat.cast_nonneg _
  have hne : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let c : Fin s → ℤ := fun u => if u ∈ B then 0 else R
  have hcR : ∀ u, c u ≤ R := by
    intro u
    by_cases hu : u ∈ B
    · simp [c, hu, hR0]
    · simp [c, hu]
  let H : Fin s → ℤ := fun v => Finset.univ.inf' hne (fun u => c u + cdist lo hi u v)
  have hHle : ∀ u v, H v ≤ c u + cdist lo hi u v := fun u v =>
    Finset.inf'_le (fun u => c u + cdist lo hi u v) (Finset.mem_univ u)
  have hHex : ∀ v, ∃ u, H v = c u + cdist lo hi u v := by
    intro v
    obtain ⟨u, -, hu⟩ := Finset.exists_mem_eq_inf' hne (fun u => c u + cdist lo hi u v)
    exact ⟨u, hu⟩
  refine ⟨H, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    apply Finset.le_inf'
    intro u _
    by_cases hu : u ∈ B
    · have := hcB u hu v
      simp only [c, hu, ite_true]
      linarith
    · have := g5_span_ge lo hi u v
      simp only [c, hu, ite_false]
      linarith
  · intro v
    have := hHle v v
    rw [cdist_self] at this
    have := hcR v
    linarith
  · intro b hb
    have := hHle b b
    rw [cdist_self] at this
    simpa [c, hb] using this
  · intro a ha
    apply Finset.le_inf'
    intro u _
    by_cases hu : u ∈ B
    · have := hcAB a ha u hu
      simp only [c, hu, ite_true]
      linarith
    · have := hcA a ha u
      simp only [c, hu, ite_false]
      linarith
  · intro j
    obtain ⟨u, hu⟩ := hHex j
    have h1 := hHle u (nx j)
    have h2 := cdist_nx_le hs lo hi hlh hlo hhi u j
    linarith
  · intro j
    obtain ⟨u, hu⟩ := hHex (nx j)
    have h1 := hHle u j
    have h2 := cdist_le_nx hs lo hi hlh hlo hhi u j
    linarith

theorem core_thm {s : ℕ} (hs : 2 ≤ s) (lo hi : Fin s → ℤ) (hlh : ∀ j, lo j ≤ hi j)
    (hlo : ∑ j, lo j ≤ 0) (hhi : 0 ≤ ∑ j, hi j) (A B : Finset (Fin s)) :
    ((∃ w, servesS lo hi A B w) ↔ critS lo hi A B) ∧
      (∀ w, servesS lo hi A B w → spanS lo hi ≤ swingS w) ∧
      (critS lo hi A B → ∃ w, servesS lo hi A B w ∧ swingS w = spanS lo hi) := by
  have p3 : critS lo hi A B → ∃ w, servesS lo hi A B w ∧ swingS w = spanS lo hi := by
    intro hc
    obtain ⟨H, h0, hR, hBz, hAR, hd1, hd2⟩ := g5_heights hs lo hi hlh hlo hhi A B hc
    have hR0 : (0 : ℤ) ≤ (spanS lo hi : ℤ) := Nat.cast_nonneg _
    have hw : servesS lo hi A B (fun j => H (nx j) - H j) := by
      refine ⟨?_, sum_tele H, ?_, ?_⟩
      · intro j
        constructor
        · have := hd2 j; linarith
        · have := hd1 j; linarith
      · intro a ha u
        rw [arcS_tele]
        have := hR u
        have := hAR a ha
        linarith
      · intro b hb u
        rw [arcS_tele]
        have := h0 u
        have := hBz b hb
        linarith
    refine ⟨_, hw, ?_⟩
    apply le_antisymm _ (g5_part2 lo hi A B _ hw)
    have : (swingS (fun j => H (nx j) - H j) : ℤ) ≤ (spanS lo hi : ℤ) := by
      apply g5_swing_le _ _ hR0
      intro u v
      rw [arcS_tele]
      have := hR v
      have := h0 u
      linarith
    exact_mod_cast this
  refine ⟨⟨?_, ?_⟩, fun w hw => g5_part2 lo hi A B w hw, p3⟩
  · rintro ⟨w, hw⟩
    exact g5_part1 lo hi A B w hw
  · intro hc
    obtain ⟨w, hw, -⟩ := p3 hc
    exact ⟨w, hw⟩

end PEqualNP.Outside.L_lib_2638_aux.T2

open PEqualNP.Outside.L_lib_2638_aux.T2 in
theorem PEqualNP.Outside.L_lib_2638 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ s b l : ℕ, 3 ≤ s → 0 < b → 2 ≤ l →
  let p := b+l
  let D := s*p+b
  let mesh := fun (x y : ℕ) => x % p ≤ b ∨ y % p ≤ b
  let C := ℕ → ℕ → Fin 3
  let legal := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, mesh x y →
    (x < D → mesh (x+1) y → f x y ≠ f (x+1) y) ∧
    (y < D → mesh x (y+1) → f x y ≠ f x (y+1))
  let rim := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, x=0 ∨ x=D ∨ y=0 ∨ y=D →
    (f x y).val = (x+y) % 3
  let step := fun (a c : Fin 3) => if (a.val+1) % 3 = c.val then (1 : ℤ) else -1
  let hx := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f (x+i) y) (f (x+i+1) y)
  let vy := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f x (y+i)) (f x (y+i+1))
  let around := fun (f : C) (x y : ℕ) =>
    hx f x y + vy f (x+l) y - hx f x (y+l) - vy f x y
  let F := Fin s × Fin s
  let V := F → ℤ
  let fits := fun (w : V) => ∃ f : C, legal f ∧ rim f ∧
    ∀ i : F, around f (i.1.val*p+b) (i.2.val*p+b) = 6*w i
  let J := Fin s
  let W := J → ℤ
  let layout := Bool × J
  let answers := fun (v : layout) (w : W) => fits (fun h =>
    ∑ j : J,
      let r := (j.val + s - v.2.val) % s
      let k := if v.1 then s-1-r else r
      if h.1.val = k ∧ h.2.val = s-1-k then w j else 0)
  let arc := fun (w : W) (u v : J) => ∑ j : J,
    if (j.val+s-u.val) % s < (v.val+s-u.val) % s then w j else 0
  ∀ lo hi : W, (∀ j, lo j ≤ hi j ∧ 3*(lo j).natAbs ≤ 2*l ∧ 3*(hi j).natAbs ≤ 2*l) →
    (∑ j, lo j) ≤ 0 → 0 ≤ (∑ j, hi j) →
    let dist := fun u v => min (arc hi u v) (-arc lo v u)
    let span := (Finset.univ.sup fun u : J => Finset.univ.sup fun v : J => (-(dist u v)).toNat)
    let swing := fun (w : W) => Finset.univ.sup fun u : J =>
      Finset.univ.sup fun v : J => (arc w u v).toNat
    ∀ A B : Finset J,
      let serves := fun (w : W) => (∀ j, lo j ≤ w j ∧ w j ≤ hi j) ∧ (∑ j, w j) = 0 ∧
        (∀ a ∈ A, answers (false,a) w) ∧ ∀ b' ∈ B, answers (true,b') w
      let criterion := (∀ a ∈ A, ∀ u, 0 ≤ dist u a) ∧ (∀ b' ∈ B, ∀ v, 0 ≤ dist b' v) ∧
        ∀ a ∈ A, ∀ b' ∈ B, (span : ℤ) ≤ dist b' a
      ((∃ w, serves w) ↔ criterion) ∧
        (∀ w, serves w → span ≤ swing w) ∧
        (criterion → ∃ w, serves w ∧ swing w = span)) := by
  intro s b l hs hb hl p D mesh C legal rim step hx vy around F V fits J W layout answers arc lo hi hbd hlo hhi
    dist span swing A B serves criterion
  have key := PEqualNP.Outside.L_lib_2638_aux.mainSibling s b l (by omega) hb hl
  have harc : ∀ (w : W) (u v : J), arc w u v = arcS w u v := by
    intro w u v
    simp only [arc, arcS]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : (j.val + s - u.val) % s < (v.val + s - u.val) % s <;> simp [h]
  have hans : ∀ (v : layout) (w : W), answers v w ↔ fits (prof v w) := by
    intro v w
    simp only [answers]
    apply Iff.of_eq
    congr 1
    funext h
    simp only [prof, kpos]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hv : v.1 = true <;> simp only [hv]
  have hfits : ∀ (v : layout) (w : W), fits (prof v w) ↔
      ((∑ h : F, prof v w h) = 0 ∧ (∀ h : F, 3 * (prof v w h).natAbs ≤ 2 * l) ∧
        ∀ I : Finset F, closedI I → (∑ h ∈ I, prof v w h) ≤ 0) := by
    intro v w
    exact key (prof v w) (prof_sep v w)
  have hfalse : ∀ (a : J) (w : W), answers (false, a) w ↔
      ((∑ j, w j) = 0 ∧ (∀ j, 3 * (w j).natAbs ≤ 2 * l) ∧ ∀ u, arcS w a u ≤ 0) := by
    intro a w
    rw [hans, hfits, prof_sum, prof_bound]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, (prof_ideal_false a w h1).1 h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, (prof_ideal_false a w h1).2 h3⟩
  have htrue : ∀ (a : J) (w : W), answers (true, a) w ↔
      ((∑ j, w j) = 0 ∧ (∀ j, 3 * (w j).natAbs ≤ 2 * l) ∧ ∀ u, 0 ≤ arcS w a u) := by
    intro a w
    rw [hans, hfits, prof_sum, prof_bound]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, (prof_ideal_true a w h1).1 h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, (prof_ideal_true a w h1).2 h3⟩
  have hdist : ∀ u v : J, dist u v = cdist lo hi u v := by
    intro u v
    simp only [dist, cdist, harc]
  have hspan : span = spanS lo hi := by
    simp only [span, spanS, hdist]
    rfl
  have hswing : ∀ w : W, swing w = swingS w := by
    intro w
    simp only [swing, swingS, harc]
    rfl
  have hserves : ∀ w : W, serves w ↔ servesS lo hi A B w := by
    intro w
    simp only [serves, servesS]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, fun a ha => ((hfalse a w).1 (h3 a ha)).2.2,
        fun b' hb' => ((htrue b' w).1 (h4 b' hb')).2.2⟩
    · rintro ⟨h1, h2, h3, h4⟩
      have hB : ∀ j, 3 * (w j).natAbs ≤ 2 * l := by
        intro j
        have := hbd j
        have := h1 j
        omega
      exact ⟨h1, h2, fun a ha => (hfalse a w).2 ⟨h2, hB, h3 a ha⟩,
        fun b' hb' => (htrue b' w).2 ⟨h2, hB, h4 b' hb'⟩⟩
  have hcrit : criterion ↔ critS lo hi A B := by
    simp only [criterion, critS, hdist, hspan]
    exact Iff.rfl
  rw [hcrit, hspan]
  simp only [hserves, hswing]
  exact core_thm (by omega) lo hi (fun j => (hbd j).1) hlo hhi A B
