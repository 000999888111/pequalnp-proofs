import PEqualNP.Defs
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Logic.Equiv.Fintype

namespace PEqualNP.Outside.L_lib_2493_aux.Mesh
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

end PEqualNP.Outside.L_lib_2493_aux.Mesh

namespace PEqualNP.Outside.L_lib_2493_aux.Mesh.General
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

end PEqualNP.Outside.L_lib_2493_aux.Mesh.General

namespace PEqualNP.Outside.L_lib_2493_aux.Mesh.Several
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

end PEqualNP.Outside.L_lib_2493_aux.Mesh.Several

namespace PEqualNP.Outside.L_lib_2493_aux.Main

open PEqualNP.Outside.L_lib_2493_aux.Mesh
open PEqualNP.Outside.L_lib_2493_aux.Mesh.General
open PEqualNP.Outside.L_lib_2493_aux.Mesh.Several

abbrev F (m n : ℕ) := Cell (m + n)

def good {m n : ℕ} (a : Fin m → F m n) (c : Fin n → F m n) : Prop :=
  Function.Injective (fun t : Fin m ⊕ Fin n => ((Sum.elim a c) t).1) ∧
  Function.Injective (fun t : Fin m ⊕ Fin n => ((Sum.elim a c) t).2) ∧
  StrictMono (fun i => (a i).1) ∧ StrictMono (fun i => (a i).2) ∧
  StrictMono (fun j => (c j).1) ∧ StrictMono (fun j => (c j).2)

noncomputable def load {m n : ℕ} (a : Fin m → F m n) (c : Fin n → F m n)
    (u : Fin m → ℤ) (v : Fin n → ℤ) (h : F m n) : ℤ :=
  (∑ i : Fin m, @ite ℤ (a i = h) (Classical.propDecidable _) (u i) 0) +
  (∑ j : Fin n, @ite ℤ (c j = h) (Classical.propDecidable _) (v j) 0)

def relPos {m n : ℕ} (a : Fin m → F m n) (c : Fin n → F m n) (i : Fin m) (j : Fin n) : Prop :=
  Before (c j) (a i)

def relNeg {m n : ℕ} (a : Fin m → F m n) (c : Fin n → F m n) (i : Fin m) (j : Fin n) : Prop :=
  Before (a i) (c j)

def termIdeals {m n : ℕ} (a : Fin m → F m n) (c : Fin n → F m n)
    (u : Fin m → ℤ) (v : Fin n → ℤ) : Prop :=
  ∀ (SA : Finset (Fin m)) (SC : Finset (Fin n)),
    (∀ i ∈ SA, ∀ j, relPos a c i j → j ∈ SC) →
    (∀ j ∈ SC, ∀ i, relNeg a c i j → i ∈ SA) →
    (∑ i ∈ SA, u i) + (∑ j ∈ SC, v j) ≤ 0

lemma good_a_inj {m n : ℕ} {a : Fin m → F m n} {c : Fin n → F m n} (hg : good a c) :
    Function.Injective a := by
  intro i1 i2 h
  have h1 : (Sum.elim a c (Sum.inl i1)).1 = (Sum.elim a c (Sum.inl i2)).1 := by
    simp [h]
  have h2 := hg.1 h1
  exact Sum.inl.inj h2

lemma good_c_inj {m n : ℕ} {a : Fin m → F m n} {c : Fin n → F m n} (hg : good a c) :
    Function.Injective c := by
  intro j1 j2 h
  have h1 : (Sum.elim a c (Sum.inr j1)).1 = (Sum.elim a c (Sum.inr j2)).1 := by
    simp [h]
  have h2 := hg.1 h1
  exact Sum.inr.inj h2

lemma good_disj {m n : ℕ} {a : Fin m → F m n} {c : Fin n → F m n} (hg : good a c)
    (i : Fin m) (j : Fin n) : a i ≠ c j := by
  intro h
  have h1 : (Sum.elim a c (Sum.inl i)).1 = (Sum.elim a c (Sum.inr j)).1 := by
    simp [h]
  exact Sum.inl_ne_inr (hg.1 h1)

lemma load_a {m n : ℕ} {a : Fin m → F m n} {c : Fin n → F m n} (hg : good a c)
    (u : Fin m → ℤ) (v : Fin n → ℤ) (i : Fin m) :
    load a c u v (a i) = u i := by
  classical
  unfold load
  have s1 : (∑ i' : Fin m, @ite ℤ (a i' = a i) (Classical.propDecidable _) (u i') 0) = u i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro i' _ hne
      have hna : a i' ≠ a i := fun h => hne (good_a_inj hg h)
      simp [hna]
    · intro h; exact absurd (Finset.mem_univ i) h
  have s2 : (∑ j : Fin n, @ite ℤ (c j = a i) (Classical.propDecidable _) (v j) 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have hne : c j ≠ a i := (good_disj hg i j).symm
    simp [hne]
  rw [s1, s2, add_zero]

lemma load_c {m n : ℕ} {a : Fin m → F m n} {c : Fin n → F m n} (hg : good a c)
    (u : Fin m → ℤ) (v : Fin n → ℤ) (j : Fin n) :
    load a c u v (c j) = v j := by
  classical
  unfold load
  have s1 : (∑ i : Fin m, @ite ℤ (a i = c j) (Classical.propDecidable _) (u i) 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hne : a i ≠ c j := good_disj hg i j
    simp [hne]
  have s2 : (∑ j' : Fin n, @ite ℤ (c j' = c j) (Classical.propDecidable _) (v j') 0) = v j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hne
      have hnc : c j' ≠ c j := fun h => hne (good_c_inj hg h)
      simp [hnc]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [s1, s2, zero_add]

lemma load_ne_zero {m n : ℕ} {a : Fin m → F m n} {c : Fin n → F m n}
    {u : Fin m → ℤ} {v : Fin n → ℤ} {h : F m n} (hnz : load a c u v h ≠ 0) :
    (∃ i, h = a i) ∨ (∃ j, h = c j) := by
  by_contra hnone
  push_neg at hnone
  apply hnz
  unfold load
  have s1 : (∑ i : Fin m, @ite ℤ (a i = h) (Classical.propDecidable _) (u i) 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have : a i ≠ h := (hnone.1 i).symm
    simp [this]
  have s2 : (∑ j : Fin n, @ite ℤ (c j = h) (Classical.propDecidable _) (v j) 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have : c j ≠ h := (hnone.2 j).symm
    simp [this]
  rw [s1, s2, add_zero]

lemma load_separate {m n : ℕ} {a : Fin m → F m n} {c : Fin n → F m n} (hg : good a c)
    (u : Fin m → ℤ) (v : Fin n → ℤ) : Separate (load a c u v) := by
  intro p q hp hq hne
  rcases load_ne_zero hp with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;>
  rcases load_ne_zero hq with ⟨i', rfl⟩ | ⟨j', rfl⟩
  · constructor
    · intro h; exact hne (congrArg a (Sum.inl.inj (hg.1 (by simpa using h))))
    · intro h; exact hne (congrArg a (Sum.inl.inj (hg.2.1 (by simpa using h))))
  · constructor
    · intro h; exact Sum.inl_ne_inr (hg.1 (by simpa using h))
    · intro h; exact Sum.inl_ne_inr (hg.2.1 (by simpa using h))
  · constructor
    · intro h; exact Sum.inr_ne_inl (hg.1 (by simpa using h))
    · intro h; exact Sum.inr_ne_inl (hg.2.1 (by simpa using h))
  · constructor
    · intro h; exact hne (congrArg c (Sum.inr.inj (hg.1 (by simpa using h))))
    · intro h; exact hne (congrArg c (Sum.inr.inj (hg.2.1 (by simpa using h))))

lemma load_sum_subset {m n : ℕ} {a : Fin m → F m n} {c : Fin n → F m n} (hg : good a c)
    (u : Fin m → ℤ) (v : Fin n → ℤ) (K : Finset (F m n)) :
    (∑ h ∈ K, load a c u v h) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin m => a i ∈ K), u i) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin n => c j ∈ K), v j) := by
  classical
  let SA := Finset.univ.filter (fun i : Fin m => a i ∈ K)
  let SC := Finset.univ.filter (fun j : Fin n => c j ∈ K)
  have hsub : SA.image a ∪ SC.image c ⊆ K := by
    intro h hh
    rcases Finset.mem_union.mp hh with h1 | h2
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
      exact (Finset.mem_filter.mp hi).2
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h2
      exact (Finset.mem_filter.mp hj).2
  have hzero : ∀ h ∈ K, h ∉ SA.image a ∪ SC.image c → load a c u v h = 0 := by
    intro h hK hnot
    by_contra hnz
    apply hnot
    rcases load_ne_zero hnz with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK⟩, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK⟩, rfl⟩)
  have hdisj : Disjoint (SA.image a) (SC.image c) := by
    rw [Finset.disjoint_left]
    intro h h1 h2
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2
    exact good_disj hg i j hj.symm
  rw [← Finset.sum_subset hsub hzero, Finset.sum_union hdisj]
  rw [Finset.sum_image (fun i1 _ i2 _ h => good_a_inj hg h)]
  rw [Finset.sum_image (fun j1 _ j2 _ h => good_c_inj hg h)]
  rw [Finset.sum_congr rfl (fun i _ => load_a hg u v i)]
  rw [Finset.sum_congr rfl (fun j _ => load_c hg u v j)]

lemma load_sum_univ {m n : ℕ} {a : Fin m → F m n} {c : Fin n → F m n} (hg : good a c)
    (u : Fin m → ℤ) (v : Fin n → ℤ) :
    (∑ h : F m n, load a c u v h) = (∑ i : Fin m, u i) + (∑ j : Fin n, v j) := by
  have := load_sum_subset hg u v Finset.univ
  simpa using this

lemma load_cap_iff {m n l : ℕ} {a : Fin m → F m n} {c : Fin n → F m n} (hg : good a c)
    (u : Fin m → ℤ) (v : Fin n → ℤ) :
    (∀ h : F m n, 3 * (load a c u v h).natAbs ≤ 2 * l) ↔
      (∀ i : Fin m, 3 * (u i).natAbs ≤ 2 * l) ∧ (∀ j : Fin n, 3 * (v j).natAbs ≤ 2 * l) := by
  constructor
  · intro h
    refine ⟨fun i => ?_, fun j => ?_⟩
    · simpa [load_a hg] using h (a i)
    · simpa [load_c hg] using h (c j)
  · rintro ⟨hu, hv⟩ h
    by_cases hnz : load a c u v h = 0
    · rw [hnz]; simp
    · rcases load_ne_zero hnz with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · simpa [load_a hg] using hu i
      · simpa [load_c hg] using hv j

lemma before_a_a {m n : ℕ} {a : Fin m → F m n} {c : Fin n → F m n} (hg : good a c)
    (i1 i2 : Fin m) : Before (a i1) (a i2) ↔ i1 = i2 := by
  constructor
  · rintro ⟨h1, h2⟩
    have le1 : i1 ≤ i2 := hg.2.2.1.le_iff_le.mp h1
    have le2 : i2 ≤ i1 := hg.2.2.2.1.le_iff_le.mp h2
    exact le_antisymm le1 le2
  · rintro rfl; exact ⟨le_rfl, le_rfl⟩

lemma before_c_c {m n : ℕ} {a : Fin m → F m n} {c : Fin n → F m n} (hg : good a c)
    (j1 j2 : Fin n) : Before (c j1) (c j2) ↔ j1 = j2 := by
  constructor
  · rintro ⟨h1, h2⟩
    have le1 : j1 ≤ j2 := hg.2.2.2.2.1.le_iff_le.mp h1
    have le2 : j2 ≤ j1 := hg.2.2.2.2.2.le_iff_le.mp h2
    exact le_antisymm le1 le2
  · rintro rfl; exact ⟨le_rfl, le_rfl⟩

lemma rel_disj {m n : ℕ} {a : Fin m → F m n} {c : Fin n → F m n} (hg : good a c)
    (i : Fin m) (j : Fin n) : ¬ (relPos a c i j ∧ relNeg a c i j) := by
  rintro ⟨hp, hn⟩
  have h1 : (a i).1 = (c j).1 := le_antisymm hn.1 hp.1
  exact Sum.inl_ne_inr (hg.1 (by simpa using h1))

lemma rel_same_dir_c {m n : ℕ} {a : Fin m → F m n} {c : Fin n → F m n} (hg : good a c)
    (i1 i2 : Fin m) (j : Fin n) (hp : relPos a c i1 j) (hn : relNeg a c i2 j) : False := by
  have hx : (a i2).1 ≤ (a i1).1 := le_trans hn.1 hp.1
  have hy : (a i1).2 ≤ (a i2).2 := le_trans hp.2 hn.2
  have le1 : i2 ≤ i1 := hg.2.2.1.le_iff_le.mp hx
  have le2 : i1 ≤ i2 := hg.2.2.2.1.le_iff_le.mp hy
  have heq : i1 = i2 := le_antisymm le2 le1
  subst heq
  exact rel_disj hg i1 j ⟨hp, hn⟩

lemma rel_same_dir_a {m n : ℕ} {a : Fin m → F m n} {c : Fin n → F m n} (hg : good a c)
    (i : Fin m) (j1 j2 : Fin n) (hn : relNeg a c i j1) (hp : relPos a c i j2) : False := by
  have hx : (c j2).1 ≤ (c j1).1 := le_trans hp.1 hn.1
  have hy : (c j1).2 ≤ (c j2).2 := le_trans hn.2 hp.2
  have le1 : j2 ≤ j1 := hg.2.2.2.2.1.le_iff_le.mp hx
  have le2 : j1 ≤ j2 := hg.2.2.2.2.2.le_iff_le.mp hy
  have heq : j1 = j2 := le_antisymm le2 le1
  subst heq
  exact rel_disj hg i j1 ⟨hp, hn⟩

lemma ideals_iff_termIdeals {m n : ℕ} {a : Fin m → F m n} {c : Fin n → F m n} (hg : good a c)
    (u : Fin m → ℤ) (v : Fin n → ℤ) :
    (∀ K : Finset (F m n), (∀ h ∈ K, ∀ x, Before x h → x ∈ K) →
      (∑ h ∈ K, load a c u v h) ≤ 0) ↔ termIdeals a c u v := by
  classical
  constructor
  · intro hK SA SC hpos hneg
    let T : Finset (F m n) := SA.image a ∪ SC.image c
    let K : Finset (F m n) := Finset.univ.filter (fun x => ∃ t ∈ T, Before x t)
    have hK_cl : ∀ h ∈ K, ∀ x, Before x h → x ∈ K := by
      intro h hh x hxh
      obtain ⟨t, ht, hht⟩ := (Finset.mem_filter.mp hh).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, ht, le_trans hxh.1 hht.1, le_trans hht.2 hxh.2⟩
    have hle := hK K hK_cl
    rw [load_sum_subset hg u v K] at hle
    have hSA : Finset.univ.filter (fun i : Fin m => a i ∈ K) = SA := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, K, T, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨t, ⟨i', hi', rfl⟩ | ⟨j', hj', rfl⟩, hbef⟩
        · have heq := (before_a_a hg i i').mp hbef
          rwa [heq]
        · exact hneg j' hj' i hbef
      · intro hi
        exact ⟨a i, Or.inl ⟨i, hi, rfl⟩, le_rfl, le_rfl⟩
    have hSC : Finset.univ.filter (fun j : Fin n => c j ∈ K) = SC := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, K, T, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨t, ⟨i', hi', rfl⟩ | ⟨j', hj', rfl⟩, hbef⟩
        · exact hpos i' hi' j hbef
        · have heq := (before_c_c hg j j').mp hbef
          rwa [heq]
      · intro hj
        exact ⟨c j, Or.inr ⟨j, hj, rfl⟩, le_rfl, le_rfl⟩
    rwa [hSA, hSC] at hle
  · intro hT K hK_cl
    rw [load_sum_subset hg u v K]
    apply hT
    · intro i hi j hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK_cl (a i) (Finset.mem_filter.mp hi).2 (c j) hp⟩
    · intro j hj i hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK_cl (c j) (Finset.mem_filter.mp hj).2 (a i) hn⟩

lemma possible_load_iff {m n b l : ℕ} (hl : 2 ≤ l)
    {a : Fin m → F m n} {c : Fin n → F m n} (hg : good a c)
    (u : Fin m → ℤ) (v : Fin n → ℤ) :
    possible b l (load a c u v) ↔
      ((∑ i : Fin m, u i) + (∑ j : Fin n, v j) = 0) ∧
      (∀ i : Fin m, 3 * (u i).natAbs ≤ 2 * l) ∧
      (∀ j : Fin n, 3 * (v j).natAbs ≤ 2 * l) ∧
      termIdeals a c u v := by
  rw [characterization hl (load a c u v) (load_separate hg u v)]
  rw [load_sum_univ hg, load_cap_iff hg, ideals_iff_termIdeals hg]
  tauto

lemma possible_load_zero {m n b l : ℕ} (hl : 2 ≤ l)
    {a : Fin m → F m n} {c : Fin n → F m n} (hg : good a c) :
    possible b l (load a c (fun _ => 0) (fun _ => 0)) := by
  rw [possible_load_iff hl hg]
  refine ⟨by simp, fun _ => by simp, fun _ => by simp, ?_⟩
  intro SA SC _ _
  simp

lemma possible_load_mono {m n b l : ℕ} (hl : 2 ≤ l)
    {a1 : Fin m → F m n} {c1 : Fin n → F m n} (hg1 : good a1 c1)
    {a2 : Fin m → F m n} {c2 : Fin n → F m n} (hg2 : good a2 c2)
    (hp : ∀ i j, relPos a1 c1 i j → relPos a2 c2 i j)
    (hn : ∀ i j, relNeg a1 c1 i j → relNeg a2 c2 i j)
    {u : Fin m → ℤ} {v : Fin n → ℤ}
    (h1 : possible b l (load a1 c1 u v)) :
    possible b l (load a2 c2 u v) := by
  rw [possible_load_iff hl hg1] at h1
  rw [possible_load_iff hl hg2]
  refine ⟨h1.1, h1.2.1, h1.2.2.1, ?_⟩
  intro SA SC hclP hclN
  exact h1.2.2.2 SA SC (fun i hi j hij => hclP i hi j (hp i j hij))
    (fun j hj i hij => hclN j hj i (hn i j hij))

def unitVec {k : ℕ} (i0 : Fin k) (val : ℤ) (i : Fin k) : ℤ :=
  if i = i0 then val else 0

lemma possible_unit_pos {m n b l : ℕ} (hl : 2 ≤ l)
    {a : Fin m → F m n} {c : Fin n → F m n} (hg : good a c)
    (i0 : Fin m) (j0 : Fin n) :
    possible b l (load a c (unitVec i0 1) (unitVec j0 (-1))) ↔ relPos a c i0 j0 := by
  classical
  rw [possible_load_iff hl hg]
  have hsum : (∑ i : Fin m, unitVec i0 1 i) + (∑ j : Fin n, unitVec j0 (-1) j) = 0 := by
    simp [unitVec]
  have hcap1 : ∀ i : Fin m, 3 * (unitVec i0 1 i).natAbs ≤ 2 * l := by
    intro i; unfold unitVec; split_ifs <;> omega
  have hcap2 : ∀ j : Fin n, 3 * (unitVec j0 (-1) j).natAbs ≤ 2 * l := by
    intro j; unfold unitVec; split_ifs <;> omega
  constructor
  · rintro ⟨_, _, _, hideals⟩
    by_contra hnot
    let SA : Finset (Fin m) := {i0}
    let SC : Finset (Fin n) := Finset.univ.filter (fun j => relPos a c i0 j)
    have hclP : ∀ i ∈ SA, ∀ j, relPos a c i j → j ∈ SC := by
      intro i hi j hij
      rw [Finset.mem_singleton] at hi; subst hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
    have hclN : ∀ j ∈ SC, ∀ i, relNeg a c i j → i ∈ SA := by
      intro j hj i hij
      exact False.elim (rel_same_dir_c hg i0 i j (Finset.mem_filter.mp hj).2 hij)
    have hle := hideals SA SC hclP hclN
    have sA : (∑ i ∈ SA, unitVec i0 1 i) = 1 := by simp [SA, unitVec]
    have hj0 : j0 ∉ SC := by simp [SC, hnot]
    have sC : (∑ j ∈ SC, unitVec j0 (-1) j) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hne : j ≠ j0 := fun h => hj0 (h ▸ hj)
      simp [unitVec, hne]
    omega
  · intro hrel
    refine ⟨hsum, hcap1, hcap2, ?_⟩
    intro SA SC hclP _
    by_cases hi0 : i0 ∈ SA
    · have hj0 : j0 ∈ SC := hclP i0 hi0 j0 hrel
      have sA : (∑ i ∈ SA, unitVec i0 1 i) = 1 := by simp [unitVec, hi0]
      have sC : (∑ j ∈ SC, unitVec j0 (-1) j) = -1 := by simp [unitVec, hj0]
      omega
    · have sA : (∑ i ∈ SA, unitVec i0 1 i) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have : i ≠ i0 := fun h => hi0 (h ▸ hi)
        simp [unitVec, this]
      have sC : (∑ j ∈ SC, unitVec j0 (-1) j) ≤ 0 := by
        apply Finset.sum_nonpos
        intro j _
        unfold unitVec; split_ifs <;> omega
      omega

lemma possible_unit_neg {m n b l : ℕ} (hl : 2 ≤ l)
    {a : Fin m → F m n} {c : Fin n → F m n} (hg : good a c)
    (i0 : Fin m) (j0 : Fin n) :
    possible b l (load a c (unitVec i0 (-1)) (unitVec j0 1)) ↔ relNeg a c i0 j0 := by
  classical
  rw [possible_load_iff hl hg]
  have hsum : (∑ i : Fin m, unitVec i0 (-1) i) + (∑ j : Fin n, unitVec j0 1 j) = 0 := by
    simp [unitVec]
  have hcap1 : ∀ i : Fin m, 3 * (unitVec i0 (-1) i).natAbs ≤ 2 * l := by
    intro i; unfold unitVec; split_ifs <;> omega
  have hcap2 : ∀ j : Fin n, 3 * (unitVec j0 1 j).natAbs ≤ 2 * l := by
    intro j; unfold unitVec; split_ifs <;> omega
  constructor
  · rintro ⟨_, _, _, hideals⟩
    by_contra hnot
    let SC : Finset (Fin n) := {j0}
    let SA : Finset (Fin m) := Finset.univ.filter (fun i => relNeg a c i j0)
    have hclN : ∀ j ∈ SC, ∀ i, relNeg a c i j → i ∈ SA := by
      intro j hj i hij
      rw [Finset.mem_singleton] at hj; subst hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
    have hclP : ∀ i ∈ SA, ∀ j, relPos a c i j → j ∈ SC := by
      intro i hi j hij
      exact False.elim (rel_same_dir_a hg i j0 j (Finset.mem_filter.mp hi).2 hij)
    have hle := hideals SA SC hclP hclN
    have sC : (∑ j ∈ SC, unitVec j0 1 j) = 1 := by simp [SC, unitVec]
    have hi0 : i0 ∉ SA := by simp [SA, hnot]
    have sA : (∑ i ∈ SA, unitVec i0 (-1) i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hne : i ≠ i0 := fun h => hi0 (h ▸ hi)
      simp [unitVec, hne]
    omega
  · intro hrel
    refine ⟨hsum, hcap1, hcap2, ?_⟩
    intro SA SC _ hclN
    by_cases hj0 : j0 ∈ SC
    · have hi0 : i0 ∈ SA := hclN j0 hj0 i0 hrel
      have sA : (∑ i ∈ SA, unitVec i0 (-1) i) = -1 := by simp [unitVec, hi0]
      have sC : (∑ j ∈ SC, unitVec j0 1 j) = 1 := by simp [unitVec, hj0]
      omega
    · have sC : (∑ j ∈ SC, unitVec j0 1 j) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have : j ≠ j0 := fun h => hj0 (h ▸ hj)
        simp [unitVec, this]
      have sA : (∑ i ∈ SA, unitVec i0 (-1) i) ≤ 0 := by
        apply Finset.sum_nonpos
        intro i _
        unfold unitVec; split_ifs <;> omega
      omega

lemma signs_when_no_neg {m n b l : ℕ} (hl : 2 ≤ l)
    {a : Fin m → F m n} {c : Fin n → F m n} (hg : good a c)
    (hnoneg : ∀ i j, ¬ relNeg a c i j)
    {u : Fin m → ℤ} {v : Fin n → ℤ}
    (hreal : possible b l (load a c u v)) :
    (∀ i : Fin m, 0 ≤ u i) ∧ (∀ j : Fin n, v j ≤ 0) := by
  classical
  rw [possible_load_iff hl hg] at hreal
  obtain ⟨htot, _, _, hideals⟩ := hreal
  constructor
  · intro i0
    have hle := hideals (Finset.univ.erase i0) Finset.univ
      (fun _ _ j _ => Finset.mem_univ j)
      (fun j _ i hij => False.elim (hnoneg i j hij))
    have hs : (∑ i ∈ Finset.univ.erase i0, u i) + u i0 = ∑ i : Fin m, u i :=
      Finset.sum_erase_add Finset.univ u (Finset.mem_univ i0)
    omega
  · intro j0
    have hle := hideals ∅ {j0}
      (fun _ hi => False.elim (Finset.notMem_empty _ hi))
      (fun j _ i hij => False.elim (hnoneg i j hij))
    simpa using hle

lemma signs_when_no_pos {m n b l : ℕ} (hl : 2 ≤ l)
    {a : Fin m → F m n} {c : Fin n → F m n} (hg : good a c)
    (hnopos : ∀ i j, ¬ relPos a c i j)
    {u : Fin m → ℤ} {v : Fin n → ℤ}
    (hreal : possible b l (load a c u v)) :
    (∀ i : Fin m, u i ≤ 0) ∧ (∀ j : Fin n, 0 ≤ v j) := by
  classical
  rw [possible_load_iff hl hg] at hreal
  obtain ⟨htot, _, _, hideals⟩ := hreal
  constructor
  · intro i0
    have hle := hideals {i0} ∅
      (fun i _ j hij => False.elim (hnopos i j hij))
      (fun _ hj => False.elim (Finset.notMem_empty _ hj))
    simpa using hle
  · intro j0
    have hle := hideals Finset.univ (Finset.univ.erase j0)
      (fun i _ j hij => False.elim (hnopos i j hij))
      (fun _ _ i _ => Finset.mem_univ i)
    have hs : (∑ j ∈ Finset.univ.erase j0, v j) + v j0 = ∑ j : Fin n, v j :=
      Finset.sum_erase_add Finset.univ v (Finset.mem_univ j0)
    omega

-- Chain construction
def alpha (m k j : ℕ) : ℕ := m - min m (k - j * m)

lemma alpha_le (m k j : ℕ) : alpha m k j ≤ m := by
  unfold alpha; omega

lemma alpha_mono_j (m k : ℕ) {j1 j2 : ℕ} (h : j1 ≤ j2) : alpha m k j1 ≤ alpha m k j2 := by
  unfold alpha
  have hm : j1 * m ≤ j2 * m := Nat.mul_le_mul_right m h
  omega

lemma alpha_anti_k (m : ℕ) {k1 k2 : ℕ} (h : k1 ≤ k2) (j : ℕ) : alpha m k2 j ≤ alpha m k1 j := by
  unfold alpha; omega

def chainXa (m n k : ℕ) (i : Fin m) : Fin (m + n) :=
  ⟨i.val + (Finset.univ.filter (fun j : Fin n => alpha m k j.val ≤ i.val)).card, by
    have h1 : (Finset.univ.filter (fun j : Fin n => alpha m k j.val ≤ i.val)).card ≤ n := by
      calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = n := by simp
    have h2 := i.isLt
    omega⟩

def chainXc (m n k : ℕ) (j : Fin n) : Fin (m + n) :=
  ⟨alpha m k j.val + j.val, by
    have h1 := alpha_le m k j.val
    have h2 := j.isLt
    omega⟩

lemma chainXa_strictMono (m n k : ℕ) : StrictMono (chainXa m n k) := by
  intro i1 i2 hlt
  change (chainXa m n k i1).val < (chainXa m n k i2).val
  dsimp [chainXa]
  have hsub : Finset.univ.filter (fun j : Fin n => alpha m k j.val ≤ i1.val) ⊆
      Finset.univ.filter (fun j : Fin n => alpha m k j.val ≤ i2.val) := by
    intro j hj
    have h1 := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans h1 (le_of_lt hlt)⟩
  have hle := Finset.card_le_card hsub
  have hv : i1.val < i2.val := hlt
  omega

lemma chainXc_strictMono (m n k : ℕ) : StrictMono (chainXc m n k) := by
  intro j1 j2 hlt
  change (chainXc m n k j1).val < (chainXc m n k j2).val
  dsimp [chainXc]
  have ha := alpha_mono_j m k (le_of_lt hlt)
  have hv : j1.val < j2.val := hlt
  omega

lemma chainX_cmp (m n k : ℕ) (i : Fin m) (j : Fin n) :
    (i.val < alpha m k j.val → chainXa m n k i < chainXc m n k j) ∧
    (alpha m k j.val ≤ i.val → chainXc m n k j < chainXa m n k i) := by
  let S := Finset.univ.filter (fun j' : Fin n => alpha m k j'.val ≤ i.val)
  constructor
  · intro hlt
    change i.val + S.card < alpha m k j.val + j.val
    have hsub : S ⊆ Finset.univ.filter (fun j' : Fin n => j'.val < j.val) := by
      intro j' hj'
      have h1 := (Finset.mem_filter.mp hj').2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hge
      have hle : j.val ≤ j'.val := by omega
      have ha := alpha_mono_j m k hle
      omega
    have hcard : (Finset.univ.filter (fun j' : Fin n => j'.val < j.val)).card = j.val := by
      have hbij : (Finset.range j.val).card = (Finset.univ.filter (fun j' : Fin n => j'.val < j.val)).card := by
        apply Finset.card_bij (fun r hr => ⟨r, lt_trans (Finset.mem_range.mp hr) j.isLt⟩)
        · intro r hr; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩
        · intro r1 _ r2 _ h; exact congrArg Fin.val h
        · intro j' hj'
          exact ⟨j'.val, Finset.mem_range.mpr (Finset.mem_filter.mp hj').2, Fin.ext rfl⟩
      rw [← hbij, Finset.card_range]
    have hsc : S.card ≤ j.val := hcard ▸ Finset.card_le_card hsub
    omega
  · intro hle
    change alpha m k j.val + j.val < i.val + S.card
    have hsub : Finset.univ.filter (fun j' : Fin n => j'.val ≤ j.val) ⊆ S := by
      intro j' hj'
      have h1 := (Finset.mem_filter.mp hj').2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (alpha_mono_j m k h1) hle⟩
    have hcard : (Finset.univ.filter (fun j' : Fin n => j'.val ≤ j.val)).card = j.val + 1 := by
      have hbij : (Finset.range (j.val + 1)).card = (Finset.univ.filter (fun j' : Fin n => j'.val ≤ j.val)).card := by
        apply Finset.card_bij (fun r hr => ⟨r, by have := Finset.mem_range.mp hr; have := j.isLt; omega⟩)
        · intro r hr; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; have := Finset.mem_range.mp hr; omega⟩
        · intro r1 _ r2 _ h; exact congrArg Fin.val h
        · intro j' hj'
          exact ⟨j'.val, Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj').2; omega), Fin.ext rfl⟩
      rw [← hbij, Finset.card_range]
    have hsc : j.val + 1 ≤ S.card := hcard ▸ Finset.card_le_card hsub
    omega

def chainPosA (m n k : ℕ) (i : Fin m) : F m n :=
  (chainXa m n k i, ⟨i.val, by have := i.isLt; omega⟩)

def chainPosC (m n k : ℕ) (j : Fin n) : F m n :=
  (chainXc m n k j, ⟨m + j.val, by have := j.isLt; omega⟩)

def chainNegA (m n k : ℕ) (i : Fin m) : F m n :=
  ((chainPosA m n k i).2, (chainPosA m n k i).1)

def chainNegC (m n k : ℕ) (j : Fin n) : F m n :=
  ((chainPosC m n k j).2, (chainPosC m n k j).1)

lemma chainPos_good (m n k : ℕ) : good (chainPosA m n k) (chainPosC m n k) := by
  refine ⟨?_, ?_, chainXa_strictMono m n k, ?_, chainXc_strictMono m n k, ?_⟩
  · intro t1 t2 h
    cases t1 with
    | inl i1 =>
      cases t2 with
      | inl i2 => exact congrArg Sum.inl ((chainXa_strictMono m n k).injective (by simpa [chainPosA] using h))
      | inr j2 =>
        exfalso
        have heq : chainXa m n k i1 = chainXc m n k j2 := by simpa [chainPosA, chainPosC] using h
        by_cases hlt : i1.val < alpha m k j2.val
        · exact (ne_of_lt ((chainX_cmp m n k i1 j2).1 hlt)) heq
        · exact (ne_of_gt ((chainX_cmp m n k i1 j2).2 (by omega))) heq
    | inr j1 =>
      cases t2 with
      | inl i2 =>
        exfalso
        have heq : chainXc m n k j1 = chainXa m n k i2 := by simpa [chainPosA, chainPosC] using h
        by_cases hlt : i2.val < alpha m k j1.val
        · exact (ne_of_gt ((chainX_cmp m n k i2 j1).1 hlt)) heq
        · exact (ne_of_lt ((chainX_cmp m n k i2 j1).2 (by omega))) heq
      | inr j2 => exact congrArg Sum.inr ((chainXc_strictMono m n k).injective (by simpa [chainPosC] using h))
  · intro t1 t2 h
    cases t1 with
    | inl i1 =>
      cases t2 with
      | inl i2 =>
        have hv : i1.val = i2.val := by simpa [chainPosA] using h
        exact congrArg Sum.inl (Fin.ext hv)
      | inr j2 =>
        exfalso
        have hv : i1.val = m + j2.val := by simpa [chainPosA, chainPosC] using h
        have := i1.isLt; omega
    | inr j1 =>
      cases t2 with
      | inl i2 =>
        exfalso
        have hv : m + j1.val = i2.val := by simpa [chainPosA, chainPosC] using h
        have := i2.isLt; omega
      | inr j2 =>
        have hv : j1.val = j2.val := by simpa [chainPosC] using h
        exact congrArg Sum.inr (Fin.ext hv)
  · intro i1 i2 hlt; exact hlt
  · intro j1 j2 hlt; change m + j1.val < m + j2.val; have : j1.val < j2.val := hlt; omega

lemma chainNeg_good (m n k : ℕ) : good (chainNegA m n k) (chainNegC m n k) := by
  have hg := chainPos_good m n k
  refine ⟨?_, ?_, hg.2.2.2.1, hg.2.2.1, hg.2.2.2.2.2, hg.2.2.2.2.1⟩
  · intro t1 t2 h
    apply hg.2.1
    cases t1 <;> cases t2 <;> simpa [chainNegA, chainNegC] using h
  · intro t1 t2 h
    apply hg.1
    cases t1 <;> cases t2 <;> simpa [chainNegA, chainNegC] using h

lemma chainPos_relNeg (m n k : ℕ) (i : Fin m) (j : Fin n) :
    ¬ relNeg (chainPosA m n k) (chainPosC m n k) i j := by
  rintro ⟨_, hy⟩
  change m + j.val ≤ i.val at hy
  have := i.isLt; omega

lemma chainPos_relPos (m n k : ℕ) (i : Fin m) (j : Fin n) :
    relPos (chainPosA m n k) (chainPosC m n k) i j ↔ alpha m k j.val ≤ i.val := by
  constructor
  · rintro ⟨hx, _⟩
    by_contra hlt
    have hc := (chainX_cmp m n k i j).1 (by omega)
    exact not_lt_of_ge hx hc
  · intro hle
    refine ⟨le_of_lt ((chainX_cmp m n k i j).2 hle), ?_⟩
    change i.val ≤ m + j.val
    have := i.isLt; omega

lemma chainNeg_relPos (m n k : ℕ) (i : Fin m) (j : Fin n) :
    ¬ relPos (chainNegA m n k) (chainNegC m n k) i j := by
  rintro ⟨hx, _⟩
  change m + j.val ≤ i.val at hx
  have := i.isLt; omega

lemma chainNeg_relNeg (m n k : ℕ) (i : Fin m) (j : Fin n) :
    relNeg (chainNegA m n k) (chainNegC m n k) i j ↔ alpha m k j.val ≤ i.val := by
  constructor
  · rintro ⟨_, hy⟩
    by_contra hlt
    have hc := (chainX_cmp m n k i j).1 (by omega)
    exact not_lt_of_ge hy hc
  · intro hle
    refine ⟨?_, le_of_lt ((chainX_cmp m n k i j).2 hle)⟩
    change i.val ≤ m + j.val
    have := i.isLt; omega

lemma alpha_step_diff {m n k : ℕ} (hm : 0 < m) (hk : k < m * n) :
    ∃ (i : Fin m) (j : Fin n), ¬ (alpha m k j.val ≤ i.val) ∧ alpha m (k + 1) j.val ≤ i.val := by
  have hjlt : k / m < n := Nat.div_lt_of_lt_mul hk
  have hmod : k % m < m := Nat.mod_lt k hm
  refine ⟨⟨m - 1 - k % m, by omega⟩, ⟨k / m, hjlt⟩, ?_, ?_⟩
  · dsimp [alpha]
    have hdiv : k / m * m + k % m = k := by
      have := Nat.div_add_mod k m
      rw [Nat.mul_comm] at this
      exact this
    omega
  · dsimp [alpha]
    have hdiv : k / m * m + k % m = k := by
      have := Nat.div_add_mod k m
      rw [Nat.mul_comm] at this
      exact this
    omega

lemma alpha_zero_false (m : ℕ) (i : Fin m) (j : ℕ) : ¬ (alpha m 0 j ≤ i.val) := by
  dsimp [alpha]; have := i.isLt; omega

lemma alpha_full_true (m n : ℕ) (i : Fin m) (j : Fin n) : alpha m (m * n) j.val ≤ i.val := by
  dsimp [alpha]
  have hj : j.val + 1 ≤ n := j.isLt
  have hmul : (j.val + 1) * m ≤ n * m := Nat.mul_le_mul_right m hj
  rw [Nat.add_mul, one_mul, Nat.mul_comm n m] at hmul
  omega

end PEqualNP.Outside.L_lib_2493_aux.Main

theorem PEqualNP.Outside.L_lib_2493 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ m n b l : ℕ, 0 < n → n ≤ m → 0 < b → 2 ≤ l →
  let s := m+n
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
  let I := Fin m
  let J := Fin n
  let good := fun (a : I → F) (c : J → F) =>
    Function.Injective (fun t : I ⊕ J => ((Sum.elim a c) t).1) ∧
    Function.Injective (fun t : I ⊕ J => ((Sum.elim a c) t).2) ∧
    StrictMono (fun i => (a i).1) ∧ StrictMono (fun i => (a i).2) ∧
    StrictMono (fun j => (c j).1) ∧ StrictMono (fun j => (c j).2)
  let realizes := fun (a : I → F) (c : J → F) (u : I → ℤ) (v : J → ℤ) =>
    fits (fun h => (∑ i, if a i = h then u i else 0) + ∑ j, if c j = h then v j else 0)
  let P := {g : (I → F) × (J → F) // good g.1 g.2}
  let Menu := (I → Set ℤ) × (J → Set ℤ)
  let same := fun (g h : P) => ∀ u v,
    realizes g.val.1 g.val.2 u v ↔ realizes h.val.1 h.val.2 u v
  let yes := fun (g : P) (Q : Menu) => ∃ u v, realizes g.val.1 g.val.2 u v ∧
    (∀ i, u i ∈ Q.1 i) ∧ ∀ j, v j ∈ Q.2 j
  let interval := fun (S : Set ℤ) => ∀ x y z : ℤ, x ≤ y → y ≤ z → x ∈ S → z ∈ S → y ∈ S
  let convex := fun (Q : Menu) => (∀ i, interval (Q.1 i)) ∧ ∀ j, interval (Q.2 j)
  let solve := fun (allow : Menu → Prop) (q : ℕ) => ∃ ask : Fin q → Menu,
    (∀ t, allow (ask t)) ∧ ∀ g h, (∀ t, yes g (ask t) ↔ yes h (ask t)) → same g h
  (∀ q, solve convex q ↔ 2*m*n ≤ q) ∧
  (∀ q, solve (fun _ => True) q → m*n+1 ≤ q) ∧ solve (fun _ => True) (m*n+n) := by

  intro m n b l hn hnm hb hl s p D mesh C legal rim step hx vy around F V fits I J good realizes P Menu same yes interval convex solve
  classical
  have hm : 0 < m := lt_of_lt_of_le hn hnm
  have hreal_eq : ∀ (a : I → F) (c : J → F) (u : I → ℤ) (v : J → ℤ),
      realizes a c u v ↔
        PEqualNP.Outside.L_lib_2493_aux.Mesh.General.possible b l
          (PEqualNP.Outside.L_lib_2493_aux.Main.load a c u v) := by
    intro a c u v
    dsimp only [realizes, fits,
      PEqualNP.Outside.L_lib_2493_aux.Main.load,
      PEqualNP.Outside.L_lib_2493_aux.Mesh.General.possible,
      PEqualNP.Outside.L_lib_2493_aux.Mesh.legal, PEqualNP.Outside.L_lib_2493_aux.Mesh.mesh,
      PEqualNP.Outside.L_lib_2493_aux.Mesh.rim, PEqualNP.Outside.L_lib_2493_aux.Mesh.circ,
      PEqualNP.Outside.L_lib_2493_aux.Mesh.east, PEqualNP.Outside.L_lib_2493_aux.Mesh.north,
      PEqualNP.Outside.L_lib_2493_aux.Mesh.path, PEqualNP.Outside.L_lib_2493_aux.Mesh.step,
      legal, mesh, rim, around, hx, vy, step, s, p, D]
    simp only [PEqualNP.Outside.L_lib_2493_aux.Mesh.normalize_ite]
    exact Iff.rfl
  have hgood_eq : ∀ (a : I → F) (c : J → F),
      good a c ↔ PEqualNP.Outside.L_lib_2493_aux.Main.good a c := fun _ _ => Iff.rfl
  have hsame_iff : ∀ g h : P, same g h ↔
      (∀ i j, PEqualNP.Outside.L_lib_2493_aux.Main.relPos g.val.1 g.val.2 i j ↔
        PEqualNP.Outside.L_lib_2493_aux.Main.relPos h.val.1 h.val.2 i j) ∧
      (∀ i j, PEqualNP.Outside.L_lib_2493_aux.Main.relNeg g.val.1 g.val.2 i j ↔
        PEqualNP.Outside.L_lib_2493_aux.Main.relNeg h.val.1 h.val.2 i j) := by
    intro g h
    have hgg := (hgood_eq g.val.1 g.val.2).mp g.property
    have hgh := (hgood_eq h.val.1 h.val.2).mp h.property
    constructor
    · intro hs
      constructor
      · intro i j
        have h1 := hs (PEqualNP.Outside.L_lib_2493_aux.Main.unitVec i 1)
          (PEqualNP.Outside.L_lib_2493_aux.Main.unitVec j (-1))
        rw [hreal_eq, hreal_eq,
          PEqualNP.Outside.L_lib_2493_aux.Main.possible_unit_pos hl hgg,
          PEqualNP.Outside.L_lib_2493_aux.Main.possible_unit_pos hl hgh] at h1
        exact h1
      · intro i j
        have h1 := hs (PEqualNP.Outside.L_lib_2493_aux.Main.unitVec i (-1))
          (PEqualNP.Outside.L_lib_2493_aux.Main.unitVec j 1)
        rw [hreal_eq, hreal_eq,
          PEqualNP.Outside.L_lib_2493_aux.Main.possible_unit_neg hl hgg,
          PEqualNP.Outside.L_lib_2493_aux.Main.possible_unit_neg hl hgh] at h1
        exact h1
    · rintro ⟨hp, hn'⟩ u v
      rw [hreal_eq, hreal_eq]
      constructor
      · exact PEqualNP.Outside.L_lib_2493_aux.Main.possible_load_mono hl hgg hgh
          (fun i j => (hp i j).mp) (fun i j => (hn' i j).mp)
      · exact PEqualNP.Outside.L_lib_2493_aux.Main.possible_load_mono hl hgh hgg
          (fun i j => (hp i j).mpr) (fun i j => (hn' i j).mpr)
  let gPos : ℕ → P := fun k =>
    ⟨(PEqualNP.Outside.L_lib_2493_aux.Main.chainPosA m n k,
      PEqualNP.Outside.L_lib_2493_aux.Main.chainPosC m n k),
     (hgood_eq _ _).mpr (PEqualNP.Outside.L_lib_2493_aux.Main.chainPos_good m n k)⟩
  let gNeg : ℕ → P := fun k =>
    ⟨(PEqualNP.Outside.L_lib_2493_aux.Main.chainNegA m n k,
      PEqualNP.Outside.L_lib_2493_aux.Main.chainNegC m n k),
     (hgood_eq _ _).mpr (PEqualNP.Outside.L_lib_2493_aux.Main.chainNeg_good m n k)⟩
  have hgPos_mono : ∀ {k1 k2 : ℕ}, k1 ≤ k2 → ∀ Q : Menu, yes (gPos k1) Q → yes (gPos k2) Q := by
    intro k1 k2 hle Q ⟨u, v, hr, hu, hv⟩
    refine ⟨u, v, ?_, hu, hv⟩
    rw [hreal_eq] at hr ⊢
    refine PEqualNP.Outside.L_lib_2493_aux.Main.possible_load_mono hl
      (PEqualNP.Outside.L_lib_2493_aux.Main.chainPos_good m n k1)
      (PEqualNP.Outside.L_lib_2493_aux.Main.chainPos_good m n k2) ?_ ?_ hr
    · intro i j hij
      rw [PEqualNP.Outside.L_lib_2493_aux.Main.chainPos_relPos] at hij ⊢
      exact le_trans (PEqualNP.Outside.L_lib_2493_aux.Main.alpha_anti_k m hle j.val) hij
    · intro i j hij
      exact False.elim (PEqualNP.Outside.L_lib_2493_aux.Main.chainPos_relNeg m n k1 i j hij)
  have hgNeg_mono : ∀ {k1 k2 : ℕ}, k1 ≤ k2 → ∀ Q : Menu, yes (gNeg k1) Q → yes (gNeg k2) Q := by
    intro k1 k2 hle Q ⟨u, v, hr, hu, hv⟩
    refine ⟨u, v, ?_, hu, hv⟩
    rw [hreal_eq] at hr ⊢
    refine PEqualNP.Outside.L_lib_2493_aux.Main.possible_load_mono hl
      (PEqualNP.Outside.L_lib_2493_aux.Main.chainNeg_good m n k1)
      (PEqualNP.Outside.L_lib_2493_aux.Main.chainNeg_good m n k2) ?_ ?_ hr
    · intro i j hij
      exact False.elim (PEqualNP.Outside.L_lib_2493_aux.Main.chainNeg_relPos m n k1 i j hij)
    · intro i j hij
      rw [PEqualNP.Outside.L_lib_2493_aux.Main.chainNeg_relNeg] at hij ⊢
      exact le_trans (PEqualNP.Outside.L_lib_2493_aux.Main.alpha_anti_k m hle j.val) hij
  have hgPos_step_ne : ∀ k < m * n, ¬ same (gPos k) (gPos (k + 1)) := by
    intro k hk hs
    obtain ⟨i, j, hnot, hyes⟩ := PEqualNP.Outside.L_lib_2493_aux.Main.alpha_step_diff hm hk
    have hp := ((hsame_iff (gPos k) (gPos (k + 1))).mp hs).1 i j
    rw [PEqualNP.Outside.L_lib_2493_aux.Main.chainPos_relPos,
      PEqualNP.Outside.L_lib_2493_aux.Main.chainPos_relPos] at hp
    exact hnot (hp.mpr hyes)
  have hgNeg_step_ne : ∀ k < m * n, ¬ same (gNeg k) (gNeg (k + 1)) := by
    intro k hk hs
    obtain ⟨i, j, hnot, hyes⟩ := PEqualNP.Outside.L_lib_2493_aux.Main.alpha_step_diff hm hk
    have hn' := ((hsame_iff (gNeg k) (gNeg (k + 1))).mp hs).2 i j
    rw [PEqualNP.Outside.L_lib_2493_aux.Main.chainNeg_relNeg,
      PEqualNP.Outside.L_lib_2493_aux.Main.chainNeg_relNeg] at hn'
    exact hnot (hn'.mpr hyes)
  have hconv_zero : ∀ Q : Menu, convex Q → yes (gPos (m * n)) Q → yes (gNeg (m * n)) Q →
      ∀ g : P, yes g Q := by
    intro Q hQ ⟨u1, v1, hr1, hu1, hv1⟩ ⟨u2, v2, hr2, hu2, hv2⟩ g
    rw [hreal_eq] at hr1 hr2
    obtain ⟨hu1p, hv1n⟩ := PEqualNP.Outside.L_lib_2493_aux.Main.signs_when_no_neg hl
      (PEqualNP.Outside.L_lib_2493_aux.Main.chainPos_good m n (m * n))
      (PEqualNP.Outside.L_lib_2493_aux.Main.chainPos_relNeg m n (m * n)) hr1
    obtain ⟨hu2n, hv2p⟩ := PEqualNP.Outside.L_lib_2493_aux.Main.signs_when_no_pos hl
      (PEqualNP.Outside.L_lib_2493_aux.Main.chainNeg_good m n (m * n))
      (PEqualNP.Outside.L_lib_2493_aux.Main.chainNeg_relPos m n (m * n)) hr2
    refine ⟨fun _ => 0, fun _ => 0, ?_, fun i => hQ.1 i (u2 i) 0 (u1 i) (hu2n i) (hu1p i) (hu2 i) (hu1 i),
      fun j => hQ.2 j (v1 j) 0 (v2 j) (hv1n j) (hv2p j) (hv1 j) (hv2 j)⟩
    rw [hreal_eq]
    exact PEqualNP.Outside.L_lib_2493_aux.Main.possible_load_zero hl ((hgood_eq _ _).mp g.property)
  have hchain_inj : ∀ {q : ℕ} (ask : Fin q → Menu)
      (hsep : ∀ g h, (∀ t, yes g (ask t) ↔ yes h (ask t)) → same g h),
      (∃ f1 : Fin (m * n) → Fin q, Function.Injective f1 ∧
        ∀ k : Fin (m * n), ¬ yes (gPos k.val) (ask (f1 k)) ∧ yes (gPos (k.val + 1)) (ask (f1 k))) ∧
      (∃ f2 : Fin (m * n) → Fin q, Function.Injective f2 ∧
        ∀ k : Fin (m * n), ¬ yes (gNeg k.val) (ask (f2 k)) ∧ yes (gNeg (k.val + 1)) (ask (f2 k))) := by
    intro q ask hsep
    constructor
    · have hex : ∀ k : Fin (m * n), ∃ t : Fin q,
          ¬ yes (gPos k.val) (ask t) ∧ yes (gPos (k.val + 1)) (ask t) := by
        intro k
        by_contra hall
        push_neg at hall
        apply hgPos_step_ne k.val k.isLt
        apply hsep
        intro t
        constructor
        · exact hgPos_mono (Nat.le_succ k.val) (ask t)
        · intro h1; by_contra h0; exact hall t h0 h1
      choose f1 hf1 using hex
      refine ⟨f1, ?_, hf1⟩
      intro k1 k2 heq
      by_contra hne
      rcases lt_or_gt_of_ne (fun hv => hne (Fin.ext hv)) with hlt | hlt
      · have hy := hgPos_mono (show k1.val + 1 ≤ k2.val by omega) (ask (f1 k1)) (hf1 k1).2
        rw [heq] at hy
        exact (hf1 k2).1 hy
      · have hy := hgPos_mono (show k2.val + 1 ≤ k1.val by omega) (ask (f1 k2)) (hf1 k2).2
        rw [← heq] at hy
        exact (hf1 k1).1 hy
    · have hex : ∀ k : Fin (m * n), ∃ t : Fin q,
          ¬ yes (gNeg k.val) (ask t) ∧ yes (gNeg (k.val + 1)) (ask t) := by
        intro k
        by_contra hall
        push_neg at hall
        apply hgNeg_step_ne k.val k.isLt
        apply hsep
        intro t
        constructor
        · exact hgNeg_mono (Nat.le_succ k.val) (ask t)
        · intro h1; by_contra h0; exact hall t h0 h1
      choose f2 hf2 using hex
      refine ⟨f2, ?_, hf2⟩
      intro k1 k2 heq
      by_contra hne
      rcases lt_or_gt_of_ne (fun hv => hne (Fin.ext hv)) with hlt | hlt
      · have hy := hgNeg_mono (show k1.val + 1 ≤ k2.val by omega) (ask (f2 k1)) (hf2 k1).2
        rw [heq] at hy
        exact (hf2 k2).1 hy
      · have hy := hgNeg_mono (show k2.val + 1 ≤ k1.val by omega) (ask (f2 k2)) (hf2 k2).2
        rw [← heq] at hy
        exact (hf2 k1).1 hy
  refine ⟨?_, ?_, ?_⟩
  -- Part 1: solve convex q <-> 2*m*n <= q
  · intro q
    constructor
    · rintro ⟨ask, hconv, hsep⟩
      obtain ⟨⟨f1, hf1_inj, hf1⟩, ⟨f2, hf2_inj, hf2⟩⟩ := hchain_inj ask hsep
      let f : Fin (m * n) ⊕ Fin (m * n) → Fin q := Sum.elim f1 f2
      have hf_inj : Function.Injective f := by
        intro x1 x2 heq
        cases x1 with
        | inl k1 =>
          cases x2 with
          | inl k2 => exact congrArg Sum.inl (hf1_inj heq)
          | inr k2 =>
            exfalso
            have ht : f1 k1 = f2 k2 := heq
            have hy1 : yes (gPos (m * n)) (ask (f1 k1)) :=
              hgPos_mono (show k1.val + 1 ≤ m * n by omega) (ask (f1 k1)) (hf1 k1).2
            have hy2 : yes (gNeg (m * n)) (ask (f1 k1)) := by
              rw [ht]
              exact hgNeg_mono (show k2.val + 1 ≤ m * n by omega) (ask (f2 k2)) (hf2 k2).2
            exact (hf1 k1).1 (hconv_zero (ask (f1 k1)) (hconv (f1 k1)) hy1 hy2 (gPos k1.val))
        | inr k1 =>
          cases x2 with
          | inl k2 =>
            exfalso
            have ht : f2 k1 = f1 k2 := heq
            have hy1 : yes (gPos (m * n)) (ask (f2 k1)) := by
              rw [ht]
              exact hgPos_mono (show k2.val + 1 ≤ m * n by omega) (ask (f1 k2)) (hf1 k2).2
            have hy2 : yes (gNeg (m * n)) (ask (f2 k1)) :=
              hgNeg_mono (show k1.val + 1 ≤ m * n by omega) (ask (f2 k1)) (hf2 k1).2
            exact (hf2 k1).1 (hconv_zero (ask (f2 k1)) (hconv (f2 k1)) hy1 hy2 (gNeg k1.val))
          | inr k2 => exact congrArg Sum.inr (hf2_inj heq)
      have hcard := Fintype.card_le_of_injective f hf_inj
      simp only [Fintype.card_sum, Fintype.card_fin] at hcard
      have h2mn : 2 * m * n = 2 * (m * n) := by ring
      omega
    · intro hq
      have h2mn : 2 * m * n = 2 * (m * n) := by ring
      let probePos : I → J → Menu := fun i0 j0 =>
        (fun i => {PEqualNP.Outside.L_lib_2493_aux.Main.unitVec i0 1 i},
         fun j => {PEqualNP.Outside.L_lib_2493_aux.Main.unitVec j0 (-1) j})
      let probeNeg : I → J → Menu := fun i0 j0 =>
        (fun i => {PEqualNP.Outside.L_lib_2493_aux.Main.unitVec i0 (-1) i},
         fun j => {PEqualNP.Outside.L_lib_2493_aux.Main.unitVec j0 1 j})
      let dummy : Menu := (fun _ => {(0 : ℤ)}, fun _ => {(0 : ℤ)})
      have hsing_int : ∀ x : ℤ, interval ({x} : Set ℤ) := by
        intro x a b c hab hbc ha hc
        simp only [Set.mem_singleton_iff] at ha hc ⊢
        omega
      let ask : Fin q → Menu := fun t =>
        if h1 : t.val < m * n then
          probePos ⟨t.val / n, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq h1 (Nat.mul_comm m n))⟩
            ⟨t.val % n, Nat.mod_lt _ hn⟩
        else if h2 : t.val < 2 * m * n then
          let r := t.val - m * n
          probeNeg ⟨r / n, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (show r < m * n by omega) (Nat.mul_comm m n))⟩
            ⟨r % n, Nat.mod_lt _ hn⟩
        else dummy
      refine ⟨ask, ?_, ?_⟩
      · intro t
        dsimp only [ask]
        split_ifs
        · exact ⟨fun i => hsing_int _, fun j => hsing_int _⟩
        · exact ⟨fun i => hsing_int _, fun j => hsing_int _⟩
        · exact ⟨fun i => hsing_int _, fun j => hsing_int _⟩
      · intro g h heq
        have hgg := (hgood_eq g.val.1 g.val.2).mp g.property
        have hgh := (hgood_eq h.val.1 h.val.2).mp h.property
        have hypos : ∀ (x : P) (i0 : I) (j0 : J),
            yes x (probePos i0 j0) ↔ PEqualNP.Outside.L_lib_2493_aux.Main.relPos x.val.1 x.val.2 i0 j0 := by
          intro x i0 j0
          have hgx := (hgood_eq x.val.1 x.val.2).mp x.property
          rw [← PEqualNP.Outside.L_lib_2493_aux.Main.possible_unit_pos hl hgx i0 j0, ← hreal_eq]
          constructor
          · rintro ⟨u, v, hr, hu, hv⟩
            have hueq : u = PEqualNP.Outside.L_lib_2493_aux.Main.unitVec i0 1 :=
              funext fun i => Set.mem_singleton_iff.mp (hu i)
            have hveq : v = PEqualNP.Outside.L_lib_2493_aux.Main.unitVec j0 (-1) :=
              funext fun j => Set.mem_singleton_iff.mp (hv j)
            rwa [← hueq, ← hveq]
          · intro hr
            exact ⟨_, _, hr, fun _ => Set.mem_singleton _, fun _ => Set.mem_singleton _⟩
        have hyneg : ∀ (x : P) (i0 : I) (j0 : J),
            yes x (probeNeg i0 j0) ↔ PEqualNP.Outside.L_lib_2493_aux.Main.relNeg x.val.1 x.val.2 i0 j0 := by
          intro x i0 j0
          have hgx := (hgood_eq x.val.1 x.val.2).mp x.property
          rw [← PEqualNP.Outside.L_lib_2493_aux.Main.possible_unit_neg hl hgx i0 j0, ← hreal_eq]
          constructor
          · rintro ⟨u, v, hr, hu, hv⟩
            have hueq : u = PEqualNP.Outside.L_lib_2493_aux.Main.unitVec i0 (-1) :=
              funext fun i => Set.mem_singleton_iff.mp (hu i)
            have hveq : v = PEqualNP.Outside.L_lib_2493_aux.Main.unitVec j0 1 :=
              funext fun j => Set.mem_singleton_iff.mp (hv j)
            rwa [← hueq, ← hveq]
          · intro hr
            exact ⟨_, _, hr, fun _ => Set.mem_singleton _, fun _ => Set.mem_singleton _⟩
        rw [hsame_iff]
        constructor
        · intro i j
          have idx_lt : i.val * n + j.val < m * n := by
            have hi := i.isLt; have hj := j.isLt
            calc i.val * n + j.val < i.val * n + n := by omega
              _ = (i.val + 1) * n := by ring
              _ ≤ m * n := Nat.mul_le_mul_right n hi
          let t : Fin q := ⟨i.val * n + j.val, by omega⟩
          have ht : ask t = probePos i j := by
            dsimp only [ask, t]
            rw [dif_pos idx_lt]
            congr 1
            · apply Fin.ext
              dsimp only
              have := Nat.mul_add_div hn i.val j.val
              have hdiv : j.val / n = 0 := Nat.div_eq_of_lt j.isLt
              rw [Nat.mul_comm i.val n, this, hdiv, add_zero]
            · apply Fin.ext
              dsimp only
              rw [Nat.mul_comm i.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
          have h1 := heq t
          rw [ht, hypos, hypos] at h1
          exact h1
        · intro i j
          have idx_lt : i.val * n + j.val < m * n := by
            have hi := i.isLt; have hj := j.isLt
            calc i.val * n + j.val < i.val * n + n := by omega
              _ = (i.val + 1) * n := by ring
              _ ≤ m * n := Nat.mul_le_mul_right n hi
          let t : Fin q := ⟨m * n + (i.val * n + j.val), by omega⟩
          have ht : ask t = probeNeg i j := by
            dsimp only [ask, t]
            have hnot1 : ¬ (m * n + (i.val * n + j.val) < m * n) := by omega
            have hlt2 : m * n + (i.val * n + j.val) < 2 * m * n := by omega
            rw [dif_neg hnot1, dif_pos hlt2]
            have hsub : m * n + (i.val * n + j.val) - m * n = i.val * n + j.val := by omega
            simp only [hsub]
            congr 1
            · apply Fin.ext
              dsimp only
              have := Nat.mul_add_div hn i.val j.val
              have hdiv : j.val / n = 0 := Nat.div_eq_of_lt j.isLt
              rw [Nat.mul_comm i.val n, this, hdiv, add_zero]
            · apply Fin.ext
              dsimp only
              rw [Nat.mul_comm i.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
          have h1 := heq t
          rw [ht, hyneg, hyneg] at h1
          exact h1
  -- Part 2: solve (fun _ => True) q -> m*n + 1 <= q
  · rintro q ⟨ask, _, hsep⟩
    obtain ⟨⟨f1, hf1_inj, hf1⟩, ⟨f2, hf2_inj, hf2⟩⟩ := hchain_inj ask hsep
    have hle : m * n ≤ q := by
      have hcard := Fintype.card_le_of_injective f1 hf1_inj
      simpa using hcard
    by_contra hlt
    have hq_eq : q = m * n := by omega
    have hf1_surj : Function.Surjective f1 :=
      (Fintype.bijective_iff_injective_and_card f1).mpr ⟨hf1_inj, by simp [hq_eq]⟩ |>.2
    have hf2_surj : Function.Surjective f2 :=
      (Fintype.bijective_iff_injective_and_card f2).mpr ⟨hf2_inj, by simp [hq_eq]⟩ |>.2
    have hsame_ends : same (gPos (m * n)) (gNeg (m * n)) := by
      apply hsep
      intro t
      obtain ⟨k1, rfl⟩ := hf1_surj t
      obtain ⟨k2, hk2⟩ := hf2_surj (f1 k1)
      have hy1 : yes (gPos (m * n)) (ask (f1 k1)) :=
        hgPos_mono (show k1.val + 1 ≤ m * n by omega) (ask (f1 k1)) (hf1 k1).2
      have hy2 : yes (gNeg (m * n)) (ask (f1 k1)) := by
        rw [← hk2]
        exact hgNeg_mono (show k2.val + 1 ≤ m * n by omega) (ask (f2 k2)) (hf2 k2).2
      exact iff_of_true hy1 hy2
    have h00 := ((hsame_iff (gPos (m * n)) (gNeg (m * n))).mp hsame_ends).1 ⟨0, hm⟩ ⟨0, hn⟩
    have hp : PEqualNP.Outside.L_lib_2493_aux.Main.relPos
        (gPos (m * n)).val.1 (gPos (m * n)).val.2 ⟨0, hm⟩ ⟨0, hn⟩ := by
      rw [PEqualNP.Outside.L_lib_2493_aux.Main.chainPos_relPos]
      exact PEqualNP.Outside.L_lib_2493_aux.Main.alpha_full_true m n ⟨0, hm⟩ ⟨0, hn⟩
    exact PEqualNP.Outside.L_lib_2493_aux.Main.chainNeg_relPos m n (m * n) ⟨0, hm⟩ ⟨0, hn⟩ (h00.mp hp)
  -- Part 3: solve (fun _ => True) (m*n + n)
  · let probePair : I → J → Menu := fun i0 j0 =>
      (fun i => if i = i0 then ({-1, 1} : Set ℤ) else {0},
       fun j => if j = j0 then ({-1, 1} : Set ℤ) else {0})
    let probeDir : J → Menu := fun j0 =>
      (fun _ => ({0, 1} : Set ℤ),
       fun j => if j = j0 then ({-1} : Set ℤ) else {0})
    let ask : Fin (m * n + n) → Menu := fun t =>
      if h1 : t.val < m * n then
        probePair ⟨t.val / n, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq h1 (Nat.mul_comm m n))⟩
          ⟨t.val % n, Nat.mod_lt _ hn⟩
      else
        probeDir ⟨t.val - m * n, by omega⟩
    refine ⟨ask, fun _ => trivial, ?_⟩
    intro g h heq
    have hpair_iff : ∀ (x : P) (i0 : I) (j0 : J),
        yes x (probePair i0 j0) ↔
          PEqualNP.Outside.L_lib_2493_aux.Main.relPos x.val.1 x.val.2 i0 j0 ∨
          PEqualNP.Outside.L_lib_2493_aux.Main.relNeg x.val.1 x.val.2 i0 j0 := by
      intro x i0 j0
      have hgx := (hgood_eq x.val.1 x.val.2).mp x.property
      constructor
      · rintro ⟨u, v, hr, hu, hv⟩
        rw [hreal_eq] at hr
        have htot := ((PEqualNP.Outside.L_lib_2493_aux.Main.possible_load_iff hl hgx u v).mp hr).1
        have hu0 : ∀ i, i ≠ i0 → u i = 0 := fun i hne => by
          have := hu i; simp [probePair, hne] at this; exact this
        have hv0 : ∀ j, j ≠ j0 → v j = 0 := fun j hne => by
          have := hv j; simp [probePair, hne] at this; exact this
        have hsu : (∑ i : I, u i) = u i0 := by
          rw [Finset.sum_eq_single i0]
          · intro i _ hne; exact hu0 i hne
          · intro hc; exact absurd (Finset.mem_univ i0) hc
        have hsv : (∑ j : J, v j) = v j0 := by
          rw [Finset.sum_eq_single j0]
          · intro j _ hne; exact hv0 j hne
          · intro hc; exact absurd (Finset.mem_univ j0) hc
        have hui0 : u i0 = -1 ∨ u i0 = 1 := by
          have := hu i0; simp [probePair] at this; exact this
        have hvj0 : v j0 = -1 ∨ v j0 = 1 := by
          have := hv j0; simp [probePair] at this; exact this
        rw [hsu, hsv] at htot
        rcases hui0 with hu1 | hu1
        · have hv1 : v j0 = 1 := by omega
          have hueq : u = PEqualNP.Outside.L_lib_2493_aux.Main.unitVec i0 (-1) := by
            funext i; unfold PEqualNP.Outside.L_lib_2493_aux.Main.unitVec
            split_ifs with h'
            · subst h'; exact hu1
            · exact hu0 i h'
          have hveq : v = PEqualNP.Outside.L_lib_2493_aux.Main.unitVec j0 1 := by
            funext j; unfold PEqualNP.Outside.L_lib_2493_aux.Main.unitVec
            split_ifs with h'
            · subst h'; exact hv1
            · exact hv0 j h'
          rw [hueq, hveq, PEqualNP.Outside.L_lib_2493_aux.Main.possible_unit_neg hl hgx] at hr
          exact Or.inr hr
        · have hv1 : v j0 = -1 := by omega
          have hueq : u = PEqualNP.Outside.L_lib_2493_aux.Main.unitVec i0 1 := by
            funext i; unfold PEqualNP.Outside.L_lib_2493_aux.Main.unitVec
            split_ifs with h'
            · subst h'; exact hu1
            · exact hu0 i h'
          have hveq : v = PEqualNP.Outside.L_lib_2493_aux.Main.unitVec j0 (-1) := by
            funext j; unfold PEqualNP.Outside.L_lib_2493_aux.Main.unitVec
            split_ifs with h'
            · subst h'; exact hv1
            · exact hv0 j h'
          rw [hueq, hveq, PEqualNP.Outside.L_lib_2493_aux.Main.possible_unit_pos hl hgx] at hr
          exact Or.inl hr
      · rintro (hp | hn')
        · refine ⟨PEqualNP.Outside.L_lib_2493_aux.Main.unitVec i0 1,
            PEqualNP.Outside.L_lib_2493_aux.Main.unitVec j0 (-1), ?_, ?_, ?_⟩
          · rw [hreal_eq, PEqualNP.Outside.L_lib_2493_aux.Main.possible_unit_pos hl hgx]; exact hp
          · intro i; unfold PEqualNP.Outside.L_lib_2493_aux.Main.unitVec; dsimp [probePair]; split_ifs <;> simp
          · intro j; unfold PEqualNP.Outside.L_lib_2493_aux.Main.unitVec; dsimp [probePair]; split_ifs <;> simp
        · refine ⟨PEqualNP.Outside.L_lib_2493_aux.Main.unitVec i0 (-1),
            PEqualNP.Outside.L_lib_2493_aux.Main.unitVec j0 1, ?_, ?_, ?_⟩
          · rw [hreal_eq, PEqualNP.Outside.L_lib_2493_aux.Main.possible_unit_neg hl hgx]; exact hn'
          · intro i; unfold PEqualNP.Outside.L_lib_2493_aux.Main.unitVec; dsimp [probePair]; split_ifs <;> simp
          · intro j; unfold PEqualNP.Outside.L_lib_2493_aux.Main.unitVec; dsimp [probePair]; split_ifs <;> simp
    have hdir_iff : ∀ (x : P) (j0 : J),
        yes x (probeDir j0) ↔ ∃ i0 : I, PEqualNP.Outside.L_lib_2493_aux.Main.relPos x.val.1 x.val.2 i0 j0 := by
      intro x j0
      have hgx := (hgood_eq x.val.1 x.val.2).mp x.property
      constructor
      · rintro ⟨u, v, hr, hu, hv⟩
        rw [hreal_eq] at hr
        have htot := ((PEqualNP.Outside.L_lib_2493_aux.Main.possible_load_iff hl hgx u v).mp hr).1
        have hv0 : ∀ j, j ≠ j0 → v j = 0 := fun j hne => by
          have := hv j; simp [probeDir, hne] at this; exact this
        have hv1 : v j0 = -1 := by
          have := hv j0; simp [probeDir] at this; exact this
        have hsv : (∑ j : J, v j) = -1 := by
          rw [Finset.sum_eq_single j0]
          · exact hv1
          · intro j _ hne; exact hv0 j hne
          · intro hc; exact absurd (Finset.mem_univ j0) hc
        have hsu : (∑ i : I, u i) = 1 := by
          change (∑ i : I, u i) + (∑ j : J, v j) = 0 at htot
          omega
        have hu01 : ∀ i : I, u i = 0 ∨ u i = 1 := fun i => by
          have := hu i; simp [probeDir] at this; exact this
        have hex1 : ∃ i0 : I, u i0 = 1 := by
          by_contra hno
          push_neg at hno
          have hzero : (∑ i : I, u i) = 0 := by
            apply Finset.sum_eq_zero
            intro i _
            rcases hu01 i with h0 | h1
            · exact h0
            · exact False.elim (hno i h1)
          omega
        obtain ⟨i0, hi0⟩ := hex1
        have hu_other : ∀ i : I, i ≠ i0 → u i = 0 := by
          intro i hne
          rcases hu01 i with h0 | h1
          · exact h0
          · exfalso
            have hge2 : (2 : ℤ) ≤ ∑ i' : I, u i' := by
              have hsub : ({i0, i} : Finset I) ⊆ Finset.univ := Finset.subset_univ _
              have hnn : ∀ i' ∈ (Finset.univ : Finset I), i' ∉ ({i0, i} : Finset I) → 0 ≤ u i' := by
                intro i' _ _
                rcases hu01 i' with h0 | h1' <;> omega
              have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub hnn
              rw [Finset.sum_pair hne.symm, hi0, h1] at hle
              omega
            omega
        have hueq : u = PEqualNP.Outside.L_lib_2493_aux.Main.unitVec i0 1 := by
          funext i; unfold PEqualNP.Outside.L_lib_2493_aux.Main.unitVec
          split_ifs with h'
          · subst h'; exact hi0
          · exact hu_other i h'
        have hveq : v = PEqualNP.Outside.L_lib_2493_aux.Main.unitVec j0 (-1) := by
          funext j; unfold PEqualNP.Outside.L_lib_2493_aux.Main.unitVec
          split_ifs with h'
          · subst h'; exact hv1
          · exact hv0 j h'
        rw [hueq, hveq, PEqualNP.Outside.L_lib_2493_aux.Main.possible_unit_pos hl hgx] at hr
        exact ⟨i0, hr⟩
      · rintro ⟨i0, hp⟩
        refine ⟨PEqualNP.Outside.L_lib_2493_aux.Main.unitVec i0 1,
          PEqualNP.Outside.L_lib_2493_aux.Main.unitVec j0 (-1), ?_, ?_, ?_⟩
        · rw [hreal_eq, PEqualNP.Outside.L_lib_2493_aux.Main.possible_unit_pos hl hgx]; exact hp
        · intro i; unfold PEqualNP.Outside.L_lib_2493_aux.Main.unitVec; dsimp [probeDir]; split_ifs <;> simp
        · intro j; unfold PEqualNP.Outside.L_lib_2493_aux.Main.unitVec; dsimp [probeDir]; split_ifs <;> simp
    have hpair_eq : ∀ (i : I) (j : J),
        (PEqualNP.Outside.L_lib_2493_aux.Main.relPos g.val.1 g.val.2 i j ∨
          PEqualNP.Outside.L_lib_2493_aux.Main.relNeg g.val.1 g.val.2 i j) ↔
        (PEqualNP.Outside.L_lib_2493_aux.Main.relPos h.val.1 h.val.2 i j ∨
          PEqualNP.Outside.L_lib_2493_aux.Main.relNeg h.val.1 h.val.2 i j) := by
      intro i j
      have idx_lt : i.val * n + j.val < m * n := by
        have hi := i.isLt; have hj := j.isLt
        calc i.val * n + j.val < i.val * n + n := by omega
          _ = (i.val + 1) * n := by ring
          _ ≤ m * n := Nat.mul_le_mul_right n hi
      let t : Fin (m * n + n) := ⟨i.val * n + j.val, by omega⟩
      have ht : ask t = probePair i j := by
        dsimp only [ask, t]
        rw [dif_pos idx_lt]
        congr 1
        · apply Fin.ext
          dsimp only
          have := Nat.mul_add_div hn i.val j.val
          have hdiv : j.val / n = 0 := Nat.div_eq_of_lt j.isLt
          rw [Nat.mul_comm i.val n, this, hdiv, add_zero]
        · apply Fin.ext
          dsimp only
          rw [Nat.mul_comm i.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      have h1 := heq t
      rw [ht, hpair_iff, hpair_iff] at h1
      exact h1
    have hdir_eq : ∀ (j : J),
        (∃ i : I, PEqualNP.Outside.L_lib_2493_aux.Main.relPos g.val.1 g.val.2 i j) ↔
        (∃ i : I, PEqualNP.Outside.L_lib_2493_aux.Main.relPos h.val.1 h.val.2 i j) := by
      intro j
      let t : Fin (m * n + n) := ⟨m * n + j.val, by have := j.isLt; omega⟩
      have ht : ask t = probeDir j := by
        dsimp only [ask, t]
        have hnot1 : ¬ (m * n + j.val < m * n) := by omega
        rw [dif_neg hnot1]
        congr 1
        exact Fin.ext (by dsimp only; omega)
      have h1 := heq t
      rw [ht, hdir_iff, hdir_iff] at h1
      exact h1
    have hgg := (hgood_eq g.val.1 g.val.2).mp g.property
    have hgh := (hgood_eq h.val.1 h.val.2).mp h.property
    have hpos_eq : ∀ i j,
        PEqualNP.Outside.L_lib_2493_aux.Main.relPos g.val.1 g.val.2 i j ↔
        PEqualNP.Outside.L_lib_2493_aux.Main.relPos h.val.1 h.val.2 i j := by
      intro i j
      constructor
      · intro hp
        rcases (hpair_eq i j).mp (Or.inl hp) with hp' | hn'
        · exact hp'
        · obtain ⟨i', hi'⟩ := (hdir_eq j).mp ⟨i, hp⟩
          exact False.elim (PEqualNP.Outside.L_lib_2493_aux.Main.rel_same_dir_c hgh i' i j hi' hn')
      · intro hp
        rcases (hpair_eq i j).mpr (Or.inl hp) with hp' | hn'
        · exact hp'
        · obtain ⟨i', hi'⟩ := (hdir_eq j).mpr ⟨i, hp⟩
          exact False.elim (PEqualNP.Outside.L_lib_2493_aux.Main.rel_same_dir_c hgg i' i j hi' hn')
    rw [hsame_iff]
    refine ⟨hpos_eq, fun i j => ?_⟩
    constructor
    · intro hn'
      rcases (hpair_eq i j).mp (Or.inr hn') with hp' | hn''
      · exact False.elim (PEqualNP.Outside.L_lib_2493_aux.Main.rel_disj hgg i j ⟨(hpos_eq i j).mpr hp', hn'⟩)
      · exact hn''
    · intro hn'
      rcases (hpair_eq i j).mpr (Or.inr hn') with hp' | hn''
      · exact False.elim (PEqualNP.Outside.L_lib_2493_aux.Main.rel_disj hgh i j ⟨(hpos_eq i j).mp hp', hn'⟩)
      · exact hn''
