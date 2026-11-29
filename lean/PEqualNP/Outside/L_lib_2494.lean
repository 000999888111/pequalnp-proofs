import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2494.Geo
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

def mesh (p b x y : ℕ) := x%p ≤ b ∨ y%p ≤ b
def legal (D p b : ℕ) (f : Coloring) := ∀ x ≤ D, ∀ y ≤ D, mesh p b x y →
    (x<D → mesh p b (x+1) y → f x y≠f (x+1) y) ∧
    (y<D → mesh p b x (y+1) → f x y≠f x (y+1))
def rim (D : ℕ) (f : Coloring) := ∀ x ≤ D, ∀ y ≤ D, x=0 ∨ x=D ∨ y=0 ∨ y=D →
    (f x y).val=(x+y)%3

theorem square : ∀ a b c d : Fin 3, a≠b → b≠c → d≠c → a≠d →
    step a b + step b c - step d c - step a d=0 := by decide

theorem solid {D p b} {f : Coloring} (law : legal D p b f) {x y w h : ℕ}
    (bx : x+w ≤ D) (by' : y+h ≤ D)
    (cells : ∀ i ≤ w, ∀ j ≤ h, mesh p b (x+i) (y+j)) : circ f x y w h=0 := by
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
    {i y h : ℕ} (bx : i*p+b ≤ D) (by' : y+h ≤ D) : circ f (i*p) y b h=0 := by
  apply solid law bx by'
  intro u hu v hv
  exact Or.inl (by simpa [Nat.add_mod,Nat.mod_eq_of_lt (lt_of_le_of_lt hu bp)] using hu)

theorem ystrip {D p b} {f : Coloring} (law : legal D p b f) (bp : b<p)
    {x j w : ℕ} (bx : x+w ≤ D) (by' : j*p+b ≤ D) : circ f x (j*p) w b=0 := by
  apply solid law bx by'
  intro u hu v hv
  exact Or.inr (by simpa [Nat.add_mod,Nat.mod_eq_of_lt (lt_of_le_of_lt hv bp)] using hv)

theorem coarse {D p b l} {f : Coloring} (law : legal D p b f) (bp : b<p)
    (hp : p=b+l) {i j : ℕ} (bx : i*p+p ≤ D) (by' : j*p+p ≤ D) :
    circ f (i*p) (j*p) p p=circ f (i*p+b) (j*p+b) l l := by
  rw [show circ f (i*p) (j*p) p p=circ f (i*p) (j*p) b p+circ f (i*p+b) (j*p) l p
    from hp ▸ splitX f (i*p) (j*p) b l p]
  rw [xstrip law bp (by omega) by',zero_add]
  calc
    circ f (i*p+b) (j*p) l p = circ f (i*p+b) (j*p) l b + circ f (i*p+b) (j*p+b) l l := by
      conv_lhs => arg 5; rw [hp]
      exact splitY ..
    _ = _ := by rw [ystrip law bp (by omega) (by omega),zero_add]

theorem path_bounds (v : ℕ → Fin 3) (x n : ℕ) : -(n:ℤ) ≤ path v x n ∧ path v x n ≤ n := by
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
    (aff : ∀ i ≤ n, (v (x+i)).val=(x+i+o)%3) : path v x n=n := by
  have unit (i : ℕ) (hi : i<n) : step (v (x+i)) (v (x+i+1))=1 := by
    have a:=aff i (by omega)
    have c:=aff (i+1) (by omega)
    simp only [← Nat.add_assoc] at c
    unfold step
    rw [a,c]
    split <;> omega
  simp [path,sum_congr rfl (fun i hi => unit i (mem_range.mp hi))]

theorem dim_bound {s i : ℕ} (p b : ℕ) (hi : i<s) : i*p+p ≤ s*p+b := by
  have h:=Nat.mul_le_mul_right p (show i+1 ≤ s by omega)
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
    (bx : x+n ≤ D) (by' : y ≤ D) (edge : y=0 ∨ y=D) : east f x y n=n := by
  apply affine_path _ y
  intro i hi
  exact pin (x+i) (by omega) y by' (Or.inr (Or.inr edge))

theorem north_rim {D : ℕ} {f : Coloring} (pin : rim D f) {x y n : ℕ}
    (bx : x ≤ D) (by' : y+n ≤ D) (edge : x=0 ∨ x=D) : north f x y n=n := by
  apply affine_path _ x
  intro i hi
  have v:=pin x bx (y+i) (by omega) (by tauto)
  simpa [Nat.add_comm] using v

theorem row_transport {D : ℕ} {f : Coloring} (pin : rim D f) {y h : ℕ}
    (by' : y+h ≤ D) (zero : circ f 0 y D h=0) : east f 0 y D=east f 0 (y+h) D := by
  simp only [circ,Nat.zero_add] at zero
  rw [north_rim pin (le_refl D) by' (Or.inr rfl),
      north_rim pin (Nat.zero_le D) by' (Or.inl rfl)] at zero
  omega

abbrev Cell (s : ℕ) := Fin s × Fin s

theorem full_run {f : Coloring} {y h D : ℕ} (pin : rim D f) (bound : y+h ≤ D) :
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

theorem prefix_max (v : ℕ→Fin 3) {n D : ℕ} (hn : n ≤ D) (full : path v 0 D=D) : path v 0 n=n := by
  have eq : D=n+(D-n) := by omega
  rw [eq,path_add,Nat.zero_add,Nat.cast_add] at full
  have upper:=path_bounds v 0 n
  have rest:=path_bounds v n (D-n)
  omega

noncomputable def mark (q : Prop) : ℤ := @ite ℤ q (Classical.propDecidable q) 1 0
@[simp] theorem mark_true (q : Prop) (h : q) : mark q=1 := ite_eq_left h
@[simp] theorem mark_false (q : Prop) (h : ¬q) : mark q=0 := ite_eq_right h
theorem mark_le (q : Prop) : 0 ≤ mark q ∧ mark q ≤ 1 := by by_cases h : q <;> simp [h]
theorem mark_succ (a x : ℕ) : mark (a<x+1)-mark (a<x)=mark (x=a) := by
  rcases lt_trichotomy a x with h|h|h
  · simp [h,show a<x+1 by omega,show x≠a by omega]
  · subst x; simp
  · simp [show ¬a<x+1 by omega,show ¬a<x by omega,show x≠a by omega]

theorem interval_diff {a b y : ℕ} (h : a ≤ b) :
    mark (a<y)-mark (b<y)=mark (a<y ∧ y ≤ b) := by
  by_cases ha : a<y <;> by_cases hb : b<y <;> by_cases hc : y ≤ b <;> simp_all <;> omega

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
def Route.crossX (r : Route) (x y : ℕ) := x=r.bend ∧ r.lo<y ∧ y ≤ r.hi
def Route.crossY (r : Route) (x y : ℕ) :=
  (y=r.hi ∧ r.start<x ∧ x ≤ r.bend) ∨ (y=r.lo ∧ r.bend<x ∧ x ≤ r.stop)

theorem Route.dx (r : Route) (x y : ℕ) (h : r.lo ≤ r.hi) :
    r.potential (x+1) y-r.potential x y =
      mark (r.crossX x y)+mark (x=r.start)*mark (r.hi<y) -mark (x=r.stop)*mark (r.lo<y) := by
  simp only [Route.potential,Route.crossX,←mark_mul,←interval_diff h,←mark_succ]
  ring

theorem Route.dy (r : Route) (x y : ℕ) (a : r.start ≤ r.bend) (b : r.bend ≤ r.stop) :
    r.potential x (y+1)-r.potential x y=mark (r.crossY x y) := by
  have add (P Q : Prop) (ex : ¬(P∧Q)) : mark (P∨Q)=mark P+mark Q := by
    by_cases h : P <;> by_cases h' : Q <;> simp_all
  rw [Route.crossY,add _ _ (by rintro ⟨⟨_,_,l⟩,⟨_,u,_⟩⟩; omega)]
  simp only [Route.potential,←mark_mul,←interval_diff a,←interval_diff b,←mark_succ]
  ring

noncomputable def cutValue (start stop sy ey x y : ℕ) : ℤ :=
  mark (start<x)*mark (sy ≤ y)-mark (stop<x)*mark (ey ≤ y)
theorem cut_dx (start stop sy ey x y : ℕ) :
    cutValue start stop sy ey (x+1) y - cutValue start stop sy ey x y =
        mark (x=start)*mark (sy ≤ y)-mark (x=stop)*mark (ey ≤ y) := by
  simp only [cutValue,←mark_succ]
  ring

theorem cut_mixed (start stop sy ey x y w h : ℕ) :
    cutValue start stop sy ey (x+w) y - cutValue start stop sy ey x y -
    cutValue start stop sy ey (x+w) (y+h) + cutValue start stop sy ey x (y+h) =
    mark (x ≤ stop ∧ stop<x+w)*mark (y<ey ∧ ey ≤ y+h) -
    mark (x ≤ start ∧ start<x+w)*mark (y<sy ∧ sy ≤ y+h) := by
  have hor (a : ℕ) : mark (a<x+w)-mark (a<x)=mark (x ≤ a ∧ a<x+w) := by
    by_cases left : x ≤ a <;> by_cases right : a<x+w <;> by_cases lower : a<x <;> simp_all <;> omega
  have ver (a : ℕ) : mark (a ≤ y+h)-mark (a ≤ y)=mark (y<a ∧ a ≤ y+h) := by
    by_cases low : y<a <;> by_cases high : a ≤ y+h <;> by_cases lower : a ≤ y <;> simp_all <;> omega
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

theorem block_index {a c p x : ℕ} (ax : a*p ≤ x) (xa : x<a*p+p) (cx : c*p ≤ x) (xc : x<c*p+p) :
    a=c := by
  rcases lt_trichotomy a c with h|h|h
  · have v:=Nat.mul_le_mul_right p (show a+1 ≤ c by omega)
    rw [Nat.succ_mul] at v; omega
  · exact h
  · have v:=Nat.mul_le_mul_right p (show c+1 ≤ a by omega)
    rw [Nat.succ_mul] at v; omega

theorem rem_interior {a p b x : ℕ} (low : a*p+b<x) (high : x<a*p+p) : b<x%p := by
  have eq : x=a*p+(x-a*p) := by omega
  have h : x-a*p<p := by omega
  conv_rhs => rw [eq,Nat.add_mod,Nat.mul_mod_left,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt h]
  omega

theorem threshold_at_gap {a p b t y : ℕ} (lo : a*p+b ≤ t) (hi : t<a*p+p) (gap : y%p ≤ b) :
    (t<y) ↔ a*p+p ≤ y := by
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

end PEqualNP.Outside.L_lib_2494.Geo

namespace PEqualNP.Outside.L_lib_2494.Geo.General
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

end PEqualNP.Outside.L_lib_2494.Geo.General

namespace PEqualNP.Outside.L_lib_2494.Geo.Several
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
    ∀ q, 3*(w q).natAbs ≤ 2*l := by
  intro q
  let x:=q.1.val*p+b
  let y:=q.2.val*p+b
  have e:=path_bounds (fun i => f i y) x l
  have n:=path_bounds (f (x+l)) y l
  have t:=path_bounds (fun i => f i (y+l)) x l
  have v:=path_bounds (f x) y l
  have h:=winds q
  change path (fun i => f i y) x l+path (f (x+l)) y l-path (fun i => f i (y+l)) x l-path (f x) y l=6*w q at h
  have bound : 3*|w q| ≤ 2*(l:ℤ) := by
    rcases le_total 0 (w q) with pos|neg
    · rw [abs_of_nonneg pos]; omega
    · rw [abs_of_nonpos neg]; omega
  zify
  simpa only [Int.natCast_natAbs] using bound

theorem prefix_flux (n : ℕ) (F : ℕ→ℤ) (taking : ℕ→Prop) [DecidablePred taking]
    (left : F 0=0) (pos : ∀ i ≤ n, 0 ≤ F i) (down : ∀ i<n, taking (i+1) → taking i) :
    (∑ i ∈ range n, if taking i then F i-F (i+1) else 0) ≤ 0 := by
  let G:=fun i => if taking i then F i else 0
  have bound (i : ℕ) (hi : i<n) : (if taking i then F i-F (i+1) else 0)  ≤  G i-G (i+1) := by
    have p:=pos (i+1) (by omega)
    have d:=down i hi
    by_cases a : taking i <;> by_cases b : taking (i+1) <;> simp_all [G]
  have sum:=sum_le_sum (fun i (hi : i∈range n) => bound i (mem_range.mp hi))
  rw [sum_range_sub' G] at sum
  have start : G 0=0 := by simp [G,left]
  have finish : 0 ≤ G n := by by_cases h : taking n <;> simp [G,h,pos n (le_refl n)]
  omega

theorem suffix_flux (n : ℕ) (F : ℕ→ℤ) (taking : ℕ→Prop) [DecidablePred taking]
    (top : F n=0) (pos : ∀ i ≤ n, 0 ≤ F i) (up : ∀ i<n, taking i → taking (i+1)) :
    (∑ i ∈ range n, if taking i then F (i+1)-F i else 0) ≤ 0 := by
  let G:=fun i => if taking i then F i else 0
  have bound (i : ℕ) (hi : i<n) : (if taking i then F (i+1)-F i else 0)  ≤  G (i+1)-G i := by
    have p:=pos (i+1) (by omega)
    have u:=up i hi
    by_cases a : taking i <;> by_cases b : taking (i+1) <;> simp_all [G]
  have sum:=sum_le_sum (fun i (hi : i∈range n) => bound i (mem_range.mp hi))
  rw [sum_range_sub G] at sum
  have finish : G n=0 := by simp [G,top]
  have start : 0 ≤ G 0 := by by_cases h : taking 0 <;> simp [G,h,pos 0 (by omega)]
  omega

def Before {s : ℕ} (a h : Cell s) := a.1 ≤ h.1 ∧ h.2 ≤ a.2

theorem ideals {s p b l : ℕ} {f : Coloring} (law : legal (s*p+b) p b f) (pin : rim (s*p+b) f)
    (bp : b<p) (hp : p=b+l) {w : Cell s→ℤ}
    (winds : ∀ q : Cell s, circ f (q.1.val*p+b) (q.2.val*p+b) l l=6*w q)
    (I : Finset (Cell s)) (closed : ∀ h∈I, ∀ a, Before a h → a∈I) : (∑ h∈I, w h) ≤ 0 := by
  classical
  let D:=s*p+b
  let U:=fun i j : ℕ => (p:ℤ)-east f (i*p) (j*p) p
  let R:=fun i j : ℕ => (p:ℤ)-north f (i*p) (j*p) p
  have un (i j : ℕ) : 0 ≤ U i j := sub_nonneg.mpr (path_bounds _ _ _).2
  have rn (i j : ℕ) : 0 ≤ R i j := sub_nonneg.mpr (path_bounds _ _ _).2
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
  have rows (j : Fin s) : (∑ i : Fin s, vd i j) ≤ 0 := by
    let yes:=fun t : ℕ => ∃ i : Fin s, i.val=t ∧ (i,j)∈I
    have monotone (t : ℕ) (lt : t<s) : yes (t+1) → yes t := by
      rintro ⟨i,eq,inside⟩
      refine ⟨⟨t,lt⟩,rfl,closed _ inside _ ⟨?_,le_refl _⟩⟩
      change t  ≤  i.val; omega
    have bound:=prefix_flux s (fun t => R t j.val) yes (rt j) (fun t _ => rn t _) monotone
    rw [←Fin.sum_univ_eq_sum_range (fun t => if yes t then R t j.val-R (t+1) j.val else 0) s] at bound
    have eq (i : Fin s) : yes i.val ↔ (i,j)∈I := by
      constructor
      · rintro ⟨h,e,inside⟩
        exact Fin.ext e ▸ inside
      · intro inside; exact ⟨i,rfl,inside⟩
    simpa only [eq,vd] using bound
  have cols (i : Fin s) : (∑ j : Fin s, hd i j) ≤ 0 := by
    let yes:=fun t : ℕ => t=s ∨ ∃ j : Fin s, j.val=t ∧ (i,j)∈I
    have monotone (t : ℕ) (lt : t<s) : yes t → yes (t+1) := by
      rintro (eq|⟨j,eq,inside⟩)
      · omega
      · by_cases last : t+1=s
        · exact Or.inl last
        · have smaller : t+1<s := by omega
          exact Or.inr ⟨⟨t+1,smaller⟩,rfl,closed _ inside _ ⟨le_refl _,by change j.val ≤ t+1; omega⟩⟩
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
  have full : (∑ h∈I, 6*w h) ≤ 0 := by
    have filtered : univ.filter (fun h : Cell s => h∈I)=I := by ext; simp
    calc
      _ = ∑ h : Cell s, if h∈I then 6*w h else 0 := by rw [←sum_filter,filtered]
      _ = (∑ i : Fin s, ∑ j : Fin s, hd i j)+(∑ j : Fin s, ∑ i : Fin s, vd i j) := by
        rw [Fintype.sum_prod_type]
        simp_rw [each,sum_add_distrib]
        rw [sum_comm (f:=vd)]
      _  ≤  0 := add_nonpos (sum_nonpos (fun i _ => cols i)) (sum_nonpos (fun j _ => rows j))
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
    (cuts : ∀ I : Finset (Cell s), (∀ h∈I, ∀ a, Before a h → a∈I) → (∑ h∈I,w h) ≤ 0) :
    ∃ e : UnitAt (plus w) ≃ UnitAt (minus w), ∀ v, Before (e v).1 v.1 := by
  classical
  let choices:=fun v : UnitAt (plus w) => univ.filter (fun u : UnitAt (minus w) => Before u.1 v.1)
  have hall (S : Finset (UnitAt (plus w))) : S.card ≤ (S.biUnion choices).card := by
    let I:=univ.filter (fun q : Cell s => ∃ v∈S, Before q v.1)
    have mem (h : Cell s) : h∈I ↔ ∃ v∈S, Before h v.1 := by simp [I]
    have closed : ∀ h∈I, ∀ a, Before a h → a∈I := by
      intro h hh a prior
      obtain ⟨v,hv,prev⟩:=(mem h).mp hh
      exact (mem a).mpr ⟨v,hv,prior.1.trans prev.1,prev.2.trans prior.2⟩
    have le:=cuts I closed
    have when (h : Cell s) (hh : h∈I) : w h=(plus w h:ℤ)-(minus w h:ℤ) := difference w h
    rw [sum_congr rfl when,sum_sub_distrib,←Nat.cast_sum,←Nat.cast_sum] at le
    have num : (∑ q∈I,plus w q) ≤ ∑ q∈I,minus w q := by omega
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
  have hall (A : Finset G) : A.card ≤ (A.biUnion nb).card := by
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
def port {s l : ℕ} {d : Cell s→ℕ} (cap : ∀ h,3*d h ≤ 2*l) (t : Ticket d) : Group s l × Fin 2 :=
  ((t.1.1,⟨ticket_no t/2,by have h:=cap t.1.1; have a:=t.1.2.isLt; have b:=t.2.isLt; unfold ticket_no; omega⟩),
    ⟨ticket_no t%2,Nat.mod_lt _ (by decide)⟩)

theorem port_inj {s l : ℕ} {d : Cell s→ℕ} (cap : ∀ h,3*d h ≤ 2*l) : Function.Injective (port cap) := by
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
    (cap : ∀ h,3*(w h).natAbs ≤ 2*l)
    (cuts : ∀ I : Finset (Cell s), (∀ h∈I, ∀ a, Before a h → a∈I) → (∑ h∈I,w h) ≤ 0) :
    Nonempty (Network w l) := by
  classical
  obtain ⟨e,he⟩:=matching w total cuts
  have split_cap (q : Cell s) : 3*plus w q ≤ 2*l ∧ 3*minus w q ≤ 2*l := by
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
    r.start ≤ r.bend ∧ r.bend ≤ r.stop ∧ ybase p (src net u.1)+b ≤ r.hi ∧ r.hi<ceilingY p (src net u.1) ∧
    ybase p (dst u.1)+b ≤ r.lo ∧ r.lo<ceilingY p (dst u.1) ∧ r.lo ≤ r.hi := by
  obtain ⟨x,y⟩:=strict_order net sep u.1
  have left:=Nat.mul_le_mul_right p (show (src net u.1).1.val+1 ≤ (dst u.1).1.val from x)
  have up:=Nat.mul_le_mul_right p (show (dst u.1).2.val+1 ≤ (src net u.1).2.val from y)
  rw [Nat.succ_mul] at left up
  change xbase p (src net u.1)+p ≤ xbase p (dst u.1) at left
  change ybase p (dst u.1)+p ≤ ybase p (src net u.1) at up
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
    (by change xbase p (terminal net r u) ≤ x; omega) (by change x<xbase p (terminal net r u)+p; omega)
    (by change xbase p (terminal net t v) ≤ x; omega) (by change x<xbase p (terminal net t v)+p; omega)
  have same:=separate_x sep (nonzero net r u) (nonzero net t v) index
  rw [same] at xu
  apply identify net u v r t (fun eq => by simpa [r,t] using eq) same
  exact Fin.ext (by omega)

theorem level {s l p b} {w : Cell s→ℤ} (net : Network w l) (hl : 2 ≤ l) (hp : p=b+l)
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

theorem unique_v {s l p b} {w : Cell s→ℤ} (net : Network w l) (sep : Separate w) (hl : 2 ≤ l) (hp : p=b+l)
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
    (by change ybase p (terminal net r u) ≤ y; omega) (by change y<ybase p (terminal net r u)+p; omega)
    (by change ybase p (terminal net t v) ≤ y; omega) (by change y<ybase p (terminal net t v)+p; omega)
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

theorem corrected {s l p b} {w : Cell s→ℤ} (net : Network w l) (sep : Separate w) (hl : 2 ≤ l)
    (hp : p=b+l) {x y : ℕ} (at0 : mesh p b x y) (at1 : mesh p b (x+1) y) (u : Threads w) :
    let r:=layout net p b u
    r.potential (x+1) y-r.potential x y=mark (r.crossX x y) +
      (jump p b (src net u.1) (dst u.1) (x+1) y-jump p b (src net u.1) (dst u.1) x y) := by
  let r:=layout net p b u
  let a:=src net u.1
  let t:=dst u.1
  obtain ⟨_,_,shi,thi,slo,tlo,order⟩:=margins net sep hp u
  have hstart : mark (x=r.start)*mark (r.hi<y)=mark (x=beginX p b a)*mark (ceilingY p a ≤ y) := by
    change mark (x=beginX p b a)*_=_
    by_cases eq : x=beginX p b a
    · subst x
      have away:=rem_interior (a:=a.1.val) (p:=p) (b:=b) (x:=beginX p b a+1)
        (by dsimp [beginX,xbase]; omega) (by dsimp [beginX,xbase]; omega)
      have gap : y%p ≤ b := at1.resolve_left (by omega)
      have cut:=threshold_at_gap (a:=a.2.val) (p:=p) (b:=b) (t:=r.hi) shi thi gap
      change (r.hi<y) ↔ ceilingY p a ≤ y at cut
      rw [cut]
    · simp [eq]
  have hstop : mark (x=r.stop)*mark (r.lo<y)=mark (x=finishX p t)*mark (ceilingY p t ≤ y) := by
    change mark (x=finishX p t)*_=_
    by_cases eq : x=finishX p t
    · subst x
      have away:=rem_interior (a:=t.1.val) (p:=p) (b:=b) (x:=finishX p t)
        (by dsimp [finishX,xbase]; omega) (by dsimp [finishX,xbase]; omega)
      have gap : y%p ≤ b := at0.resolve_left (by omega)
      have cut:=threshold_at_gap (a:=t.2.val) (p:=p) (b:=b) (t:=r.lo) slo tlo gap
      change (r.lo<y) ↔ ceilingY p t ≤ y at cut
      rw [cut]
    · simp [eq]
  change r.potential (x+1) y-r.potential x y=_
  rw [Route.dx _ _ _ order,hstart,hstop,jump,jump,cut_dx]
  ring

theorem dx {s l p b} {w : Cell s→ℤ} (net : Network w l) (sep : Separate w) (hl : 2 ≤ l) (hp : p=b+l)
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

theorem dy {s l p b} {w : Cell s→ℤ} (net : Network w l) (sep : Separate w) (hl : 2 ≤ l) (hp : p=b+l)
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

theorem legal_net {s l p b D} {w : Cell s→ℤ} (net : Network w l) (sep : Separate w) (hl : 2 ≤ l) (hp : p=b+l) :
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
        change xbase p (dst u.1)+p ≤ D at v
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
      change ceilingY p (src net u.1) ≤ D at by'
      have h : (layout net p b u).hi<D := by omega
      have low : (layout net p b u).lo<D := by omega
      simp only [Route.potential,mark_true _ h,mark_true _ low,mul_one,sub_self,mul_zero,add_zero]
      rfl
    refine ⟨-2*∑ j : Jobs w, (mark (beginX p b (src net j)<x)-mark (finishX p (dst j)<x)),?_⟩
    change height net p b x D=_
    simp only [height,top,three (fun j : Jobs w => mark (beginX p b (src net j)<x)-mark (finishX p (dst j)<x))]
    ring

theorem corners {s l p b : ℕ} (a t z : Cell s) (hl : 2 ≤ l) (hp : p=b+l) :
    let x:=z.1.val*p+b
    let y:=z.2.val*p+b
    jump p b a t (x+l) y-jump p b a t x y-jump p b a t (x+l) (y+l)+jump p b a t x (y+l)=
      mark (z=t)-mark (z=a) := by
  let x:=z.1.val*p+b
  let y:=z.2.val*p+b
  have bump (r t : ℕ) : (r*p+b<t*p+p ∧ t*p+p ≤ r*p+b+l) ↔ r=t := by
    constructor
    · rintro ⟨lo,hi⟩
      apply block_index (p:=p) (x:=t*p+p-1) <;> omega
    · rintro rfl; omega
  have west (t : Cell s) : (x ≤ beginX p b t ∧ beginX p b t<x+l) ↔ z.1.val=t.1.val := by
    constructor
    · rintro ⟨lo,hi⟩
      apply block_index (p:=p) (x:=beginX p b t)
      all_goals dsimp [x,beginX,xbase] at *; omega
    · intro eq; simp only [x,beginX,xbase,eq]; omega
  have east (t : Cell s) : (x ≤ finishX p t ∧ finishX p t<x+l) ↔ z.1.val=t.1.val := by
    constructor
    · rintro ⟨lo,hi⟩
      apply block_index (p:=p) (x:=finishX p t)
      all_goals dsimp [x,finishX,xbase] at *; omega
    · intro eq; simp only [x,finishX,xbase,eq]; omega
  have row (t : Cell s) : (y<ceilingY p t ∧ ceilingY p t ≤ y+l) ↔ z.2.val=t.2.val :=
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

theorem wound {s l p b} {w : Cell s→ℤ} (net : Network w l) (sep : Separate w) (hl : 2 ≤ l)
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
  have low (i : ℕ) : (i*p+b)%p ≤ b := by simp [Nat.add_mod,Nat.mod_eq_of_lt (show b<p by omega)]
  have high (i : ℕ) : (i*p+b+l)%p ≤ b := by rw [Nat.add_assoc,←hp]; simp
  have horizont (x y n : ℕ) (line : y%p ≤ b) :
      east (coloring net p b) x y n=topHeight net p b (x+n) y-topHeight net p b x y := by
    apply integral (P:=fun i => topHeight net p b i y)
    intro i hi; exact (dx net sep hl hp (Or.inr line) (Or.inr line)).2
  have vert (x y n : ℕ) (line : x%p ≤ b) :
      north (coloring net p b) x y n=height net p b x (y+n)-height net p b x y := by
    apply integral (P:=fun j => height net p b x j)
    intro i hi; exact (dy net sep hl hp (Or.inl line)).2
  change circ (coloring net p b) x y l l=_
  rw [circ,horizont x y l (low _),vert (x+l) y l (high _),horizont x (y+l) l (high _),vert x y l (low _)]
  simp only [topHeight]
  linarith

theorem characterization {s l b : ℕ} (hl : 2 ≤ l) (w : Cell s→ℤ) (sep : Separate w) :
    possible b l w ↔ (∑ h,w h)=0 ∧ (∀ h,3*(w h).natAbs ≤ 2*l) ∧
      ∀ I : Finset (Cell s), (∀ h∈I, ∀ a, Before a h → a∈I) → (∑ h∈I,w h) ≤ 0 := by
  let p:=b+l
  have bp : b<p := by dsimp [p]; omega
  constructor
  · rintro ⟨f,law,pin,wind⟩
    exact ⟨conservation law pin bp rfl wind,individual wind,ideals law pin bp rfl wind⟩
  · rintro ⟨total,cap,cuts⟩
    obtain ⟨net⟩:=network_exists w total cap cuts
    exact ⟨coloring net p b,legal_net net sep hl rfl,rim_net net sep rfl,wound net sep hl rfl⟩

end PEqualNP.Outside.L_lib_2494.Geo.Several

namespace PEqualNP.Outside.L_lib_2494
open PEqualNP.Outside.L_lib_2494.Geo PEqualNP.Outside.L_lib_2494.Geo.General PEqualNP.Outside.L_lib_2494.Geo.Several in
theorem fits_char : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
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

end PEqualNP.Outside.L_lib_2494

namespace PEqualNP.Outside.L_lib_2494

inductive Tr (M : Type) (α : Type) : Type
  | ret : α → Tr M α
  | ask : M → Tr M α → Tr M α → Tr M α

namespace Tr
variable {M α β : Type}

def bind : Tr M α → (α → Tr M β) → Tr M β
  | ret a, k => k a
  | ask Q t f, k => ask Q (bind t k) (bind f k)

noncomputable def res (y : M → Prop) : Tr M α → α
  | ret a => a
  | ask Q t f => @ite _ (y Q) (Classical.propDecidable _) (res y t) (res y f)

noncomputable def cost (y : M → Prop) : Tr M α → ℕ
  | ret _ => 0
  | ask Q t f => 1 + @ite _ (y Q) (Classical.propDecidable _) (cost y t) (cost y f)

theorem res_bind (y : M → Prop) (t : Tr M α) (k : α → Tr M β) :
    res y (bind t k) = res y (k (res y t)) := by
  induction t with
  | ret a => rfl
  | ask Q t f iht ihf =>
    simp only [bind, res]
    by_cases h : y Q
    · simp only [if_pos h]; exact iht
    · simp only [if_neg h]; exact ihf

theorem cost_bind (y : M → Prop) (t : Tr M α) (k : α → Tr M β) :
    cost y (bind t k) = cost y t + cost y (k (res y t)) := by
  induction t with
  | ret a => simp only [bind, res, cost]; omega
  | ask Q t f iht ihf =>
    simp only [bind, res, cost]
    by_cases h : y Q
    · simp only [if_pos h]; rw [iht]; omega
    · simp only [if_neg h]; rw [ihf]; omega

def step : Tr M α → Bool → Tr M α
  | ret a, _ => ret a
  | ask _ t f, b => cond b t f

def qof (Q0 : M) : Tr M α → M
  | ret _ => Q0
  | ask Q _ _ => Q

noncomputable def ans (y : M → Prop) (Q0 : M) (T : Tr M α) : Bool :=
  @decide (y (qof Q0 T)) (Classical.propDecidable _)

noncomputable def trace (y : M → Prop) (Q0 : M) : ℕ → Tr M α → Tr M α
  | 0, T => T
  | k+1, T => trace y Q0 k (step T (ans y Q0 T))

theorem trace_succ (y : M → Prop) (Q0 : M) (k : ℕ) (T : Tr M α) :
    trace y Q0 (k+1) T = step (trace y Q0 k T) (ans y Q0 (trace y Q0 k T)) := by
  induction k generalizing T with
  | zero => rfl
  | succ k ih =>
    show trace y Q0 (k+1) (step T (ans y Q0 T)) = _
    rw [ih]; rfl

theorem ans_iff (y : M → Prop) (Q0 : M) (T : Tr M α) : ans y Q0 T = true ↔ y (qof Q0 T) := by
  unfold ans; exact @decide_eq_true_iff _ (Classical.propDecidable _)

theorem determ (Q0 : M) (T : Tr M α) : ∀ (k : ℕ) (y y' : M → Prop), cost y T ≤ k →
    (∀ t < k, ans y Q0 (trace y Q0 t T) = ans y' Q0 (trace y' Q0 t T)) →
    res y T = res y' T := by
  induction T with
  | ret a => intros; rfl
  | ask Q a b iha ihb =>
    intro k y y' hc H
    simp only [cost] at hc
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have h0 : ans y Q0 (ask Q a b) = ans y' Q0 (ask Q a b) := H 0 (by omega)
    have e1 : ans y Q0 (ask Q a b) = true ↔ y Q := ans_iff y Q0 _
    have e2 : ans y' Q0 (ask Q a b) = true ↔ y' Q := ans_iff y' Q0 _
    have h0' : y Q ↔ y' Q := by rw [← e1, ← e2, h0]
    by_cases h : y Q
    · have h' : y' Q := h0'.1 h
      simp only [res, if_pos h, if_pos h']
      simp only [if_pos h] at hc
      apply iha k y y' (by omega)
      intro t ht
      have := H (t+1) (by omega)
      have ea : ans y Q0 (ask Q a b) = true := e1.2 h
      have ea' : ans y' Q0 (ask Q a b) = true := e2.2 h'
      have t1 : trace y Q0 (t+1) (ask Q a b) = trace y Q0 t a := by
        show trace y Q0 t (step (ask Q a b) (ans y Q0 (ask Q a b))) = _
        rw [ea]; rfl
      have t2 : trace y' Q0 (t+1) (ask Q a b) = trace y' Q0 t a := by
        show trace y' Q0 t (step (ask Q a b) (ans y' Q0 (ask Q a b))) = _
        rw [ea']; rfl
      rw [t1, t2] at this; exact this
    · have h' : ¬ y' Q := fun hh => h (h0'.2 hh)
      simp only [res, if_neg h, if_neg h']
      simp only [if_neg h] at hc
      apply ihb k y y' (by omega)
      intro t ht
      have := H (t+1) (by omega)
      have ea : ans y Q0 (ask Q a b) = false := by
        rw [← Bool.not_eq_true]; exact fun hh => h (e1.1 hh)
      have ea' : ans y' Q0 (ask Q a b) = false := by
        rw [← Bool.not_eq_true]; exact fun hh => h' (e2.1 hh)
      have t1 : trace y Q0 (t+1) (ask Q a b) = trace y Q0 t b := by
        show trace y Q0 t (step (ask Q a b) (ans y Q0 (ask Q a b))) = _
        rw [ea]; rfl
      have t2 : trace y' Q0 (t+1) (ask Q a b) = trace y' Q0 t b := by
        show trace y' Q0 t (step (ask Q a b) (ans y' Q0 (ask Q a b))) = _
        rw [ea']; rfl
      rw [t1, t2] at this; exact this

theorem solve_tree {P Menu : Type} (allow : Menu → Prop) (Yes : P → Menu → Prop) (enc : M → Menu)
    (henc : ∀ Q, allow (enc Q)) (T : Tr M α) (Q0 : M) (q : ℕ)
    (hc : ∀ g, cost (fun Q => Yes g (enc Q)) T ≤ q) :
    ∃ (ask : List Bool → Menu) (bits : P → Fin q → Bool), (∀ h, allow (ask h)) ∧
      (∀ g h, bits g = bits h →
        res (fun Q => Yes g (enc Q)) T = res (fun Q => Yes h (enc Q)) T) ∧
      ∀ g t, bits g t = true ↔ Yes g (ask ((List.ofFn (bits g)).take t.val)) := by
  refine ⟨fun hist => enc (qof Q0 (hist.foldl step T)),
    fun g t => ans (fun Q => Yes g (enc Q)) Q0 (trace (fun Q => Yes g (enc Q)) Q0 t.val T),
    fun h => henc _, ?_, ?_⟩
  · intro g h hb
    exact determ Q0 T q _ _ (hc g) (fun t ht => congrFun hb ⟨t, ht⟩)
  · intro g t
    have key : ∀ k ≤ q, ((List.ofFn (fun t : Fin q => ans (fun Q => Yes g (enc Q)) Q0
        (trace (fun Q => Yes g (enc Q)) Q0 t.val T))).take k).foldl step T
        = trace (fun Q => Yes g (enc Q)) Q0 k T := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        rw [List.take_succ_eq_append_getElem (by simp; omega), List.foldl_append, ih (by omega)]
        simp only [List.foldl_cons, List.foldl_nil, List.getElem_ofFn]
        rw [trace_succ]
    show ans _ Q0 _ = true ↔ _
    rw [ans_iff]
    show Yes g (enc _) ↔ Yes g (enc _)
    rw [key t.val (by omega)]

def q1 (Q : M) : Tr M Bool := ask Q (ret true) (ret false)

theorem res_q1 (y : M → Prop) (Q : M) : (res y (q1 Q) = true ↔ y Q) := by
  unfold q1; simp only [res]; by_cases h : y Q <;> simp [h]

theorem cost_q1 (y : M → Prop) (Q : M) : cost y (q1 Q) = 1 := by
  simp [q1, cost]

def scan (lt : ℕ → Tr M Bool) (d : ℕ) : ℕ → ℕ → Tr M ℕ
  | 0, B => ret B
  | f+1, B => bind (lt ((B+1)*2^d)) (fun r => cond r (ret B) (scan lt d f (B+1)))

def bis (lt : ℕ → Tr M Bool) : ℕ → ℕ → Tr M ℕ
  | 0, L => ret L
  | e+1, L => bind (lt (L + 2^e)) (fun r => cond r (bis lt e L) (bis lt e (L + 2^e)))

def find (lt : ℕ → Tr M Bool) (d K B : ℕ) : Tr M (ℕ × ℕ) :=
  bind (scan lt d (K - B) B) (fun B' => bind (bis lt d (B' * 2^d)) (fun z => ret (B', z)))

theorem scan_spec (y : M → Prop) (lt : ℕ → Tr M Bool) (d z : ℕ)
    (hlt : ∀ c, (res y (lt c) = true ↔ z < c) ∧ cost y (lt c) = 1) :
    ∀ f B, B * 2^d ≤ z → z < (B+f+1) * 2^d →
      res y (scan lt d f B) = z / 2^d ∧ cost y (scan lt d f B) + B ≤ z / 2^d + 1 := by
  intro f
  induction f with
  | zero =>
    intro B h1 h2
    have : z / 2^d = B := Nat.div_eq_of_lt_le h1 h2
    simp only [scan, res, cost]; omega
  | succ f ih =>
    intro B h1 h2
    simp only [scan, res_bind, cost_bind]
    obtain ⟨hr, hcst⟩ := hlt ((B+1)*2^d)
    by_cases hz : z < (B+1)*2^d
    · have hrt : res y (lt ((B+1)*2^d)) = true := hr.2 hz
      rw [hrt]
      have : z / 2^d = B := Nat.div_eq_of_lt_le h1 hz
      simp only [Bool.cond_true, res, cost]; omega
    · have hrf : res y (lt ((B+1)*2^d)) = false := by
        rw [← Bool.not_eq_true]; exact fun h => hz (hr.1 h)
      rw [hrf]
      obtain ⟨i1, i2⟩ := ih (B+1) (by omega)
        (by have e : B+1+f+1 = B+(f+1)+1 := by omega
            rw [e]; exact h2)
      simp only [Bool.cond_false]; omega

theorem bis_spec (y : M → Prop) (lt : ℕ → Tr M Bool) (z : ℕ)
    (hlt : ∀ c, (res y (lt c) = true ↔ z < c) ∧ cost y (lt c) = 1) :
    ∀ e L, L ≤ z → z < L + 2^e → res y (bis lt e L) = z ∧ cost y (bis lt e L) = e := by
  intro e
  induction e with
  | zero =>
    intro L h1 h2
    simp only [pow_zero] at h2
    simp only [bis, res, cost]
    exact ⟨by omega, trivial⟩
  | succ e ih =>
    intro L h1 h2
    simp only [bis, res_bind, cost_bind]
    obtain ⟨hr, hcst⟩ := hlt (L + 2^e)
    have hp : 2^(e+1) = 2^e + 2^e := by rw [pow_succ]; omega
    by_cases hz : z < L + 2^e
    · rw [hr.2 hz]
      obtain ⟨i1, i2⟩ := ih L h1 hz
      simp only [Bool.cond_true]; omega
    · have hrf : res y (lt (L + 2^e)) = false := by
        rw [← Bool.not_eq_true]; exact fun h => hz (hr.1 h)
      rw [hrf]
      obtain ⟨i1, i2⟩ := ih (L + 2^e) (by omega) (by omega)
      simp only [Bool.cond_false]; omega

theorem find_spec (y : M → Prop) (lt : ℕ → Tr M Bool) (d K z B : ℕ)
    (hlt : ∀ c, (res y (lt c) = true ↔ z < c) ∧ cost y (lt c) = 1)
    (h1 : B * 2^d ≤ z) (hB : B ≤ K) (h2 : z < (K+1) * 2^d) :
    res y (find lt d K B) = (z / 2^d, z) ∧ cost y (find lt d K B) + B ≤ z / 2^d + 1 + d := by
  obtain ⟨s1, s2⟩ := scan_spec y lt d z hlt (K - B) B h1
    (by have e : B + (K - B) + 1 = K + 1 := by omega
        rw [e]; exact h2)
  have hpos : 0 < 2^d := by positivity
  obtain ⟨b1, b2⟩ := bis_spec y lt z hlt d (z / 2^d * 2^d) (Nat.div_mul_le_self z (2^d))
    (Nat.lt_div_mul_add hpos)
  simp only [find, res_bind, cost_bind, s1, b1, b2, res, cost]
  exact ⟨trivial, by omega⟩

end Tr

end PEqualNP.Outside.L_lib_2494

namespace PEqualNP.Outside.L_lib_2494
namespace Tr

abbrev Qy := ℕ × Bool × Bool × ℕ
abbrev Info := Bool × Bool × ℕ × ℕ

def ltLo (k : ℕ) (p : Bool) (c : ℕ) : Tr Qy Bool := q1 (k, p, true, c)
def ltHi (k : ℕ) (p : Bool) (c : ℕ) : Tr Qy Bool := bind (q1 (k, p, false, c)) (fun r => ret (!r))

def loop (m d K : ℕ) : ℕ → ℕ → ℕ → ℕ → Tr Qy (ℕ → Info)
  | 0, _, _, _ => ret (fun _ => (false, false, 0, 0))
  | r+1, k, B1, B2 =>
    bind (q1 (k, true, true, m)) fun p =>
    bind (q1 (k, false, true, m)) fun q =>
    cond (p || q)
      (bind (find (ltLo k p) d K B1) fun lo =>
       bind (find (ltHi k p) d K B2) fun hi =>
       bind (loop m d K r (k+1) lo.1 hi.1) fun F =>
       ret (fun k' => if k' = k then (p, q, lo.2, hi.2) else F k'))
      (loop m d K r (k+1) B1 B2)

def info (X Y : ℕ → ℕ) (k : ℕ) : Info :=
  if X k = Y k then (false, false, 0, 0)
  else (decide (Y k < X k), decide (X k < Y k), min (X k) (Y k), max (X k) (Y k) - 1)

def Model (m n : ℕ) (X Y : ℕ → ℕ) (y : Qy → Prop) : Prop :=
  (∀ k < n, X k ≤ m ∧ Y k ≤ m) ∧ (∀ k k', k ≤ k' → k' < n → X k ≤ X k' ∧ Y k ≤ Y k') ∧
  ∀ k < n, ∀ (sg pre : Bool) (cut : ℕ), y (k, sg, pre, cut) ↔
    ∃ i < m, (if pre = true then i < cut else cut ≤ i) ∧
      (if sg = true then Y k ≤ i ∧ i < X k else X k ≤ i ∧ i < Y k)

theorem m1 {m n : ℕ} {X Y : ℕ → ℕ} {y : Qy → Prop} (hM : Model m n X Y y) {k : ℕ} (hk : k < n) :
    y (k, true, true, m) ↔ Y k < X k := by
  rw [hM.2.2 k hk]
  have := hM.1 k hk
  constructor
  · rintro ⟨i, hi, (h1 : i < m), (h2 : Y k ≤ i ∧ i < X k)⟩; omega
  · intro h; exact ⟨Y k, by omega, (by omega : Y k < m), (⟨le_refl _, h⟩ : Y k ≤ Y k ∧ Y k < X k)⟩

theorem m2 {m n : ℕ} {X Y : ℕ → ℕ} {y : Qy → Prop} (hM : Model m n X Y y) {k : ℕ} (hk : k < n) :
    y (k, false, true, m) ↔ X k < Y k := by
  rw [hM.2.2 k hk]
  have := hM.1 k hk
  constructor
  · rintro ⟨i, hi, (h1 : i < m), (h2 : X k ≤ i ∧ i < Y k)⟩; omega
  · intro h; exact ⟨X k, by omega, (by omega : X k < m), (⟨le_refl _, h⟩ : X k ≤ X k ∧ X k < Y k)⟩

theorem m3 {m n : ℕ} {X Y : ℕ → ℕ} {y : Qy → Prop} (hM : Model m n X Y y) {k : ℕ} (hk : k < n)
    (hne : X k ≠ Y k) (c : ℕ) :
    y (k, decide (Y k < X k), true, c) ↔ min (X k) (Y k) < c := by
  rw [hM.2.2 k hk]
  have := hM.1 k hk
  by_cases hlt : Y k < X k
  · rw [decide_eq_true hlt]
    constructor
    · rintro ⟨i, hi, (h1 : i < c), (h2 : Y k ≤ i ∧ i < X k)⟩; omega
    · intro h
      exact ⟨Y k, by omega, (by omega : Y k < c), (⟨le_refl _, hlt⟩ : Y k ≤ Y k ∧ Y k < X k)⟩
  · rw [decide_eq_false hlt]
    constructor
    · rintro ⟨i, hi, (h1 : i < c), (h2 : X k ≤ i ∧ i < Y k)⟩; omega
    · intro h
      exact ⟨X k, by omega, (by omega : X k < c),
        (⟨le_refl _, by omega⟩ : X k ≤ X k ∧ X k < Y k)⟩

theorem m4 {m n : ℕ} {X Y : ℕ → ℕ} {y : Qy → Prop} (hM : Model m n X Y y) {k : ℕ} (hk : k < n)
    (hne : X k ≠ Y k) (c : ℕ) :
    y (k, decide (Y k < X k), false, c) ↔ ¬ (max (X k) (Y k) - 1 < c) := by
  rw [hM.2.2 k hk]
  have := hM.1 k hk
  by_cases hlt : Y k < X k
  · rw [decide_eq_true hlt]
    constructor
    · rintro ⟨i, hi, (h1 : c ≤ i), (h2 : Y k ≤ i ∧ i < X k)⟩; omega
    · intro h
      exact ⟨max c (Y k), by omega, (by omega : c ≤ max c (Y k)),
        (⟨by omega, by omega⟩ : Y k ≤ max c (Y k) ∧ max c (Y k) < X k)⟩
  · rw [decide_eq_false hlt]
    constructor
    · rintro ⟨i, hi, (h1 : c ≤ i), (h2 : X k ≤ i ∧ i < Y k)⟩; omega
    · intro h
      exact ⟨max c (X k), by omega, (by omega : c ≤ max c (X k)),
        (⟨by omega, by omega⟩ : X k ≤ max c (X k) ∧ max c (X k) < Y k)⟩

theorem loop_spec (m n d K : ℕ) (X Y : ℕ → ℕ) (y : Qy → Prop) (hM : Model m n X Y y)
    (hK1 : ∀ z, z ≤ m - 1 → z < (K+1) * 2^d) (hK2 : ∀ z, z ≤ m - 1 → z / 2^d ≤ K) :
    ∀ r k B1 B2, k + r = n → B1 ≤ K → B2 ≤ K →
      (∀ k', k ≤ k' → k' < n → X k' ≠ Y k' →
         B1 * 2^d ≤ min (X k') (Y k') ∧ B2 * 2^d ≤ max (X k') (Y k') - 1) →
      res y (loop m d K r k B1 B2)
        = (fun k' => if k ≤ k' ∧ k' < n then info X Y k' else (false, false, 0, 0)) ∧
      cost y (loop m d K r k B1 B2) + B1 + B2 ≤ r * (2*d+4) + 2*K := by
  intro r
  induction r with
  | zero =>
    intro k B1 B2 hk hB1 hB2 hinv
    refine ⟨?_, ?_⟩
    · simp only [loop, res]; funext k'; rw [if_neg (by omega)]
    · simp only [loop, cost]; omega
  | succ r ih =>
    intro k B1 B2 hk hB1 hB2 hinv
    have hkn : k < n := by omega
    have hp := (res_q1 y (k, true, true, m)).trans (m1 hM hkn)
    have hq := (res_q1 y (k, false, true, m)).trans (m2 hM hkn)
    have hbd := hM.1 k hkn
    have hmul : (r+1) * (2*d+4) = r * (2*d+4) + (2*d+4) := by ring
    simp only [loop, res_bind, cost_bind, cost_q1]
    generalize res y (q1 (k, true, true, m)) = p at hp ⊢
    generalize res y (q1 (k, false, true, m)) = q at hq ⊢
    by_cases hXY : X k = Y k
    · have hpf : p = false := by
        rw [← Bool.not_eq_true]; intro h; have := hp.1 h; omega
      have hqf : q = false := by
        rw [← Bool.not_eq_true]; intro h; have := hq.1 h; omega
      subst hpf; subst hqf
      simp only [Bool.or_false, Bool.cond_false]
      obtain ⟨i1, i2⟩ := ih (k+1) B1 B2 (by omega) hB1 hB2
        (fun k' h1 h2 h3 => hinv k' (by omega) h2 h3)
      refine ⟨?_, by omega⟩
      rw [i1]; funext k'
      by_cases hk' : k' = k
      · subst hk'
        rw [if_neg (by omega), if_pos ⟨le_refl _, hkn⟩]
        simp only [info, if_pos hXY]
      · have e : (k+1 ≤ k' ∧ k' < n) ↔ (k ≤ k' ∧ k' < n) := by omega
        simp only [e]
    · have hpd : p = decide (Y k < X k) := by
        rw [Bool.eq_iff_iff]; simp [hp]
      have hqd : q = decide (X k < Y k) := by
        rw [Bool.eq_iff_iff]; simp [hq]
      have hpq : (p || q) = true := by
        rcases Nat.lt_or_gt_of_ne hXY with h | h
        · rw [hqd, decide_eq_true h]; simp
        · rw [hpd, decide_eq_true h]; simp
      rw [hpq]
      simp only [Bool.cond_true, res_bind, cost_bind]
      have hltLo : ∀ c, (res y (ltLo k p c) = true ↔ min (X k) (Y k) < c) ∧
          cost y (ltLo k p c) = 1 := by
        intro c
        refine ⟨(res_q1 y _).trans ?_, cost_q1 y _⟩
        rw [hpd]; exact m3 hM hkn hXY c
      have hltHi : ∀ c, (res y (ltHi k p c) = true ↔ max (X k) (Y k) - 1 < c) ∧
          cost y (ltHi k p c) = 1 := by
        intro c
        have h4 := m4 hM hkn hXY c
        have h5 := res_q1 y ((k, p, false, c) : Qy)
        rw [hpd] at h5
        constructor
        · simp only [ltHi, res_bind, res]
          rw [hpd, Bool.not_eq_true', ← Bool.not_eq_true, h5, h4, not_not]
        · simp only [ltHi, cost_bind, cost_q1, cost]
      have hinvk := hinv k (le_refl _) hkn hXY
      have f1 := find_spec y (ltLo k p) d K (min (X k) (Y k)) B1 hltLo hinvk.1 hB1
        (hK1 _ (by omega))
      have f2 := find_spec y (ltHi k p) d K (max (X k) (Y k) - 1) B2 hltHi hinvk.2 hB2
        (hK1 _ (by omega))
      obtain ⟨i1, i2⟩ := ih (k+1) (min (X k) (Y k) / 2^d) ((max (X k) (Y k) - 1) / 2^d)
        (by omega) (hK2 _ (by omega)) (hK2 _ (by omega))
        (fun k' h1 h2 h3 => by
          have hm := hM.2.1 k k' (by omega) h2
          have d1 := Nat.div_mul_le_self (min (X k) (Y k)) (2^d)
          have d2 := Nat.div_mul_le_self (max (X k) (Y k) - 1) (2^d)
          constructor <;> omega)
      simp only [f1.1, f2.1, i1, res]
      refine ⟨?_, ?_⟩
      · funext k'
        by_cases hk' : k' = k
        · subst hk'
          rw [if_pos rfl, if_pos ⟨le_refl _, hkn⟩]
          simp only [info, if_neg hXY, hpd, hqd]
        · have e : (k+1 ≤ k' ∧ k' < n) ↔ (k ≤ k' ∧ k' < n) := by omega
          rw [if_neg hk']; simp only [e]
      · have g1 := f1.2
        have g2 := f2.2
        simp only [cost]
        omega

theorem info_dec (X Y X' Y' : ℕ → ℕ) (k : ℕ) (h : info X Y k = info X' Y' k) (i : ℕ) :
    ((Y k ≤ i ∧ i < X k) ↔ (Y' k ≤ i ∧ i < X' k)) ∧
    ((X k ≤ i ∧ i < Y k) ↔ (X' k ≤ i ∧ i < Y' k)) := by
  unfold info at h
  split_ifs at h with h1 h2 h2
  · omega
  · simp at h; omega
  · simp at h; omega
  · simp at h; omega

theorem search_main (m n d : ℕ) (X Y : ℕ → ℕ) (y : Qy → Prop)
    (hM : Model m n X Y y) :
    res y (loop m d ((m-1)/2^d) n 0 0 0)
      = (fun k' => if k' < n then info X Y k' else (false, false, 0, 0)) ∧
    cost y (loop m d ((m-1)/2^d) n 0 0 0) ≤ 2*n*(d+2) + 2*((m-1)/2^d) := by
  have hpos : 0 < 2^d := by positivity
  obtain ⟨i1, i2⟩ := loop_spec m n d ((m-1)/2^d) X Y y hM
    (fun z hz => lt_of_le_of_lt hz (by
      have := Nat.lt_div_mul_add (a := m-1) hpos
      rw [Nat.add_mul, Nat.one_mul]; exact this))
    (fun z hz => Nat.div_le_div_right hz) n 0 0 0 (by omega) (Nat.zero_le _) (Nat.zero_le _)
    (fun k' _ _ _ => by simp)
  refine ⟨?_, ?_⟩
  · rw [i1]; funext k'; simp
  · have e : n * (2*d+4) = 2*n*(d+2) := by ring
    omega

end Tr
end PEqualNP.Outside.L_lib_2494

namespace PEqualNP.Outside.L_lib_2494
open Finset

theorem ite_c {α : Sort _} (P : Prop) [d : Decidable P] (x y : α) :
    @ite α P (Classical.propDecidable P) x y = @ite α P d x y := by
  by_cases h : P <;> simp [h]

def Bef {s : ℕ} (a h : Fin s × Fin s) : Prop := a.1 ≤ h.1 ∧ h.2 ≤ a.2

def Good {m n s : ℕ} (a : Fin m → Fin s × Fin s) (c : Fin n → Fin s × Fin s) : Prop :=
    Function.Injective (fun t : Fin m ⊕ Fin n => ((Sum.elim a c) t).1) ∧
    Function.Injective (fun t : Fin m ⊕ Fin n => ((Sum.elim a c) t).2) ∧
    StrictMono (fun i => (a i).1) ∧ StrictMono (fun i => (a i).2) ∧
    StrictMono (fun j => (c j).1) ∧ StrictMono (fun j => (c j).2)

noncomputable def wt {m n s : ℕ} (a : Fin m → Fin s × Fin s) (c : Fin n → Fin s × Fin s)
    (u : Fin m → ℤ) (v : Fin n → ℤ) : Fin s × Fin s → ℤ :=
  fun h => (∑ i, @ite ℤ (a i = h) (Classical.propDecidable _) (u i) 0) +
    ∑ j, @ite ℤ (c j = h) (Classical.propDecidable _) (v j) 0

def FitsChar {s : ℕ} (l : ℕ) (fits : (Fin s × Fin s → ℤ) → Prop) : Prop :=
  ∀ w : Fin s × Fin s → ℤ,
    (∀ a h : Fin s × Fin s, w a ≠ 0 → w h ≠ 0 → a ≠ h → a.1 ≠ h.1 ∧ a.2 ≠ h.2) →
    (fits w ↔ (∑ h : Fin s × Fin s, w h) = 0 ∧ (∀ h : Fin s × Fin s, 3*(w h).natAbs ≤ 2*l) ∧
      ∀ I : Finset (Fin s × Fin s),
        (∀ h ∈ I, ∀ a : Fin s × Fin s, a.1 ≤ h.1 ∧ h.2 ≤ a.2 → a ∈ I) → (∑ h ∈ I, w h) ≤ 0)

theorem real_gen {ι : Type} [Fintype ι] {s l : ℕ} {fits : (Fin s × Fin s → ℤ) → Prop}
    (hf : FitsChar l fits) (pos : ι → Fin s × Fin s) (val : ι → ℤ)
    (i1 : Function.Injective (fun t => (pos t).1)) (i2 : Function.Injective (fun t => (pos t).2))
    (w : Fin s × Fin s → ℤ)
    (hw0 : ∀ h, w h = ∑ t, @ite ℤ (pos t = h) (Classical.propDecidable _) (val t) 0) :
    fits w ↔ (∑ t, val t) = 0 ∧ (∀ t, 3 * (val t).natAbs ≤ 2*l) ∧
      ∀ T : Finset ι, (∀ t ∈ T, ∀ t', Bef (pos t') (pos t) → t' ∈ T) → ∑ t ∈ T, val t ≤ 0 := by
  classical
  have hw : ∀ h, w h = ∑ t, if pos t = h then val t else 0 := by
    intro h; rw [hw0]; apply Finset.sum_congr rfl; intro t _
    by_cases e : pos t = h <;> simp [e]
  have hinj : Function.Injective pos := fun t t' h => i1 (congrArg Prod.fst h)
  have hat : ∀ t, w (pos t) = val t := by
    intro t; rw [hw]; simp [hinj.eq_iff]
  have hout : ∀ h, (∀ t, pos t ≠ h) → w h = 0 := by
    intro h hh; rw [hw]; exact Finset.sum_eq_zero (fun t _ => if_neg (hh t))
  have hsep : ∀ x h, w x ≠ 0 → w h ≠ 0 → x ≠ h → x.1 ≠ h.1 ∧ x.2 ≠ h.2 := by
    intro x h hx hh hne
    obtain ⟨t, rfl⟩ : ∃ t, pos t = x := by
      by_contra hc; exact hx (hout x (fun t ht => hc ⟨t, ht⟩))
    obtain ⟨t', rfl⟩ : ∃ t, pos t = h := by
      by_contra hc; exact hh (hout h (fun t ht => hc ⟨t, ht⟩))
    have htt : t ≠ t' := fun e => hne (by rw [e])
    exact ⟨fun e => htt (i1 e), fun e => htt (i2 e)⟩
  have hsumI : ∀ I : Finset (Fin s × Fin s),
      ∑ h ∈ I, w h = ∑ t ∈ univ.filter (fun t => pos t ∈ I), val t := by
    intro I
    simp only [hw]
    rw [Finset.sum_comm, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro t _
    rw [Finset.sum_ite_eq]
  have htot : ∑ h, w h = ∑ t, val t := by rw [hsumI univ]; simp
  rw [hf _ hsep, htot]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun t => by rw [← hat]; exact h2 _, fun T hT => ?_⟩
    have := h3 (univ.filter (fun x => ∃ t ∈ T, Bef x (pos t))) (by
      intro h hh x hx
      simp only [mem_filter, mem_univ, true_and] at hh ⊢
      obtain ⟨t, ht, hb⟩ := hh
      exact ⟨t, ht, ⟨le_trans hx.1 hb.1, le_trans hb.2 hx.2⟩⟩)
    rw [hsumI] at this
    have e : univ.filter (fun t => pos t ∈ univ.filter (fun x => ∃ t ∈ T, Bef x (pos t))) = T := by
      ext t; simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨t', ht', hb⟩; exact hT t' ht' t hb
      · intro ht; exact ⟨t, ht, le_refl _, le_refl _⟩
    rw [e] at this; exact this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun h => ?_, fun I hI => ?_⟩
    · by_cases hc : ∃ t, pos t = h
      · obtain ⟨t, rfl⟩ := hc; rw [hat]; exact h2 t
      · rw [hout h (fun t ht => hc ⟨t, ht⟩)]; simp
    · rw [hsumI]; apply h3
      intro t ht t' hb
      simp only [mem_filter, mem_univ, true_and] at ht ⊢
      exact hI _ ht _ hb

theorem real_iff {m n s l : ℕ} {fits : (Fin s × Fin s → ℤ) → Prop} (hf : FitsChar l fits)
    {a : Fin m → Fin s × Fin s} {c : Fin n → Fin s × Fin s} (hg : Good a c)
    (u : Fin m → ℤ) (v : Fin n → ℤ) :
    fits (wt a c u v) ↔ (∑ t, Sum.elim u v t) = 0 ∧ (∀ t, 3 * (Sum.elim u v t).natAbs ≤ 2*l) ∧
      ∀ T : Finset (Fin m ⊕ Fin n),
        (∀ t ∈ T, ∀ t', Bef (Sum.elim a c t') (Sum.elim a c t) → t' ∈ T) →
        ∑ t ∈ T, Sum.elim u v t ≤ 0 := by
  obtain ⟨i1, i2, -⟩ := hg
  exact real_gen hf (Sum.elim a c) (Sum.elim u v) i1 i2 (wt a c u v) (fun h => by
    simp only [wt, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rfl)

theorem bef_aa {m n s : ℕ} {a : Fin m → Fin s × Fin s} {c : Fin n → Fin s × Fin s}
    (hg : Good a c) (i i' : Fin m) : Bef (a i') (a i) ↔ i' = i := by
  obtain ⟨-, -, s1, s2, -, -⟩ := hg
  constructor
  · rintro ⟨h1, h2⟩
    exact le_antisymm (s1.le_iff_le.1 h1) (s2.le_iff_le.1 h2)
  · rintro rfl; exact ⟨le_refl _, le_refl _⟩

theorem bef_cc {m n s : ℕ} {a : Fin m → Fin s × Fin s} {c : Fin n → Fin s × Fin s}
    (hg : Good a c) (j j' : Fin n) : Bef (c j') (c j) ↔ j' = j := by
  obtain ⟨-, -, -, -, s3, s4⟩ := hg
  constructor
  · rintro ⟨h1, h2⟩
    exact le_antisymm (s3.le_iff_le.1 h1) (s4.le_iff_le.1 h2)
  · rintro rfl; exact ⟨le_refl _, le_refl _⟩

theorem same_of {m n s l : ℕ} {fits : (Fin s × Fin s → ℤ) → Prop} (hf : FitsChar l fits)
    {a a' : Fin m → Fin s × Fin s} {c c' : Fin n → Fin s × Fin s} (hg : Good a c)
    (hg' : Good a' c')
    (hrel : ∀ i j, (Bef (a i) (c j) ↔ Bef (a' i) (c' j)) ∧ (Bef (c j) (a i) ↔ Bef (c' j) (a' i)))
    (u : Fin m → ℤ) (v : Fin n → ℤ) : fits (wt a c u v) ↔ fits (wt a' c' u v) := by
  have full : ∀ t t', Bef (Sum.elim a c t') (Sum.elim a c t) ↔
      Bef (Sum.elim a' c' t') (Sum.elim a' c' t) := by
    rintro (i | j) (i' | j') <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · rw [bef_aa hg, bef_aa hg']
    · exact (hrel i j').2
    · exact (hrel i' j).1
    · rw [bef_cc hg, bef_cc hg']
  rw [real_iff hf hg, real_iff hf hg']
  simp only [full]

theorem pairsum {m n : ℕ} (i : Fin m) (j : Fin n) (x y : ℤ) (T : Finset (Fin m ⊕ Fin n)) :
    ∑ t ∈ T, Sum.elim (fun i' => if i' = i then x else 0) (fun j' => if j' = j then y else 0) t
      = (if Sum.inl i ∈ T then x else 0) + (if Sum.inr j ∈ T then y else 0) := by
  have e : ∀ t : Fin m ⊕ Fin n,
      Sum.elim (fun i' => if i' = i then x else 0) (fun j' => if j' = j then y else 0) t
        = (if t = Sum.inl i then x else 0) + (if t = Sum.inr j then y else 0) := by
    rintro (i' | j') <;> simp
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq']

def Bsig {m n s : ℕ} (σ : ℤ) (a : Fin m → Fin s × Fin s) (c : Fin n → Fin s × Fin s)
    (i : Fin m) (j : Fin n) : Prop :=
  if σ = 1 then Bef (a i) (c j) else Bef (c j) (a i)

theorem key_forward {m n s l : ℕ} {fits : (Fin s × Fin s → ℤ) → Prop} (hf : FitsChar l fits)
    {a : Fin m → Fin s × Fin s} {c : Fin n → Fin s × Fin s} (hg : Good a c)
    (j : Fin n) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (u : Fin m → ℤ) (v : Fin n → ℤ)
    (hfit : fits (wt a c u v)) (hv : ∀ j', v j' = if j' = j then σ else 0)
    (hu : ∀ i, u i = 0 ∨ u i = -σ) :
    ∃ i, u i ≠ 0 ∧ Bsig σ a c i j := by
  classical
  obtain ⟨h1, _, h3⟩ := (real_iff hf hg u v).1 hfit
  by_contra hno
  have hno' : ∀ i, Bsig σ a c i j → u i = 0 := fun i hb => by
    by_contra h; exact hno ⟨i, h, hb⟩
  rcases hσ with rfl | rfl
  · have hT := h3 (univ.filter (fun t => Bef (Sum.elim a c t) (c j))) (by
      intro t ht t' hb
      simp only [mem_filter, mem_univ, true_and] at ht ⊢
      exact ⟨le_trans hb.1 ht.1, le_trans ht.2 hb.2⟩)
    have hle : Sum.elim u v (Sum.inr j) ≤
        ∑ t ∈ univ.filter (fun t => Bef (Sum.elim a c t) (c j)), Sum.elim u v t := by
      apply Finset.single_le_sum (f := Sum.elim u v)
      · rintro (i | j') ht
        · simp only [mem_filter, mem_univ, true_and, Sum.elim_inl] at ht
          have := hno' i (by unfold Bsig; rw [if_pos rfl]; exact ht)
          simp only [Sum.elim_inl, this]; exact le_refl _
        · simp only [Sum.elim_inr, hv j']; split_ifs <;> norm_num
      · simp only [mem_filter, mem_univ, true_and, Sum.elim_inr]; exact ⟨le_refl _, le_refl _⟩
    have hvj : v j = 1 := by rw [hv j, if_pos rfl]
    rw [Sum.elim_inr, hvj] at hle
    omega
  · have hT := h3 (univ.filter (fun t => ¬ Bef (c j) (Sum.elim a c t))) (by
      intro t ht t' hb
      simp only [mem_filter, mem_univ, true_and] at ht ⊢
      intro hcb
      exact ht ⟨le_trans hcb.1 hb.1, le_trans hb.2 hcb.2⟩)
    have hsplit := Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin m ⊕ Fin n))
      (fun t => Bef (c j) (Sum.elim a c t)) (Sum.elim u v)
    beta_reduce at hsplit
    have hle : -(Sum.elim u v (Sum.inr j)) ≤
        ∑ t ∈ univ.filter (fun t => Bef (c j) (Sum.elim a c t)), -(Sum.elim u v t) := by
      apply Finset.single_le_sum (f := fun t => -(Sum.elim u v t))
      · rintro (i | j') ht
        · simp only [mem_filter, mem_univ, true_and, Sum.elim_inl] at ht
          have := hno' i (by unfold Bsig; rw [if_neg (by norm_num)]; exact ht)
          simp only [Sum.elim_inl, this]; norm_num
        · simp only [Sum.elim_inr, hv j']; split_ifs <;> norm_num
      · simp only [mem_filter, mem_univ, true_and, Sum.elim_inr]; exact ⟨le_refl _, le_refl _⟩
    rw [Finset.sum_neg_distrib] at hle
    have hvj : v j = -1 := by rw [hv j, if_pos rfl]
    rw [Sum.elim_inr, hvj] at hle
    omega

theorem key_backward {m n s l : ℕ} {fits : (Fin s × Fin s → ℤ) → Prop} (hf : FitsChar l fits)
    (hl : 2 ≤ l) {a : Fin m → Fin s × Fin s} {c : Fin n → Fin s × Fin s} (hg : Good a c)
    (i : Fin m) (j : Fin n) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (hb : Bsig σ a c i j) :
    fits (wt a c (fun i' => if i' = i then -σ else 0) (fun j' => if j' = j then σ else 0)) := by
  classical
  rw [real_iff hf hg]
  refine ⟨?_, ?_, ?_⟩
  · rw [pairsum]; simp
  · rintro (i' | j') <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;>
      rcases hσ with rfl | rfl <;> simp <;> omega
  · intro T hT
    rw [pairsum]
    rcases hσ with rfl | rfl
    · have himp : Sum.inr j ∈ T → Sum.inl i ∈ T := fun h => hT _ h _ (by simpa [Bsig] using hb)
      by_cases h1 : Sum.inr j ∈ T
      · rw [if_pos h1, if_pos (himp h1)]; norm_num
      · rw [if_neg h1]; split_ifs <;> norm_num
    · have himp : Sum.inl i ∈ T → Sum.inr j ∈ T := fun h => hT _ h _ (by simpa [Bsig] using hb)
      by_cases h1 : Sum.inl i ∈ T
      · rw [if_pos h1, if_pos (himp h1)]; norm_num
      · rw [if_neg h1]; split_ifs <;> norm_num

theorem pair_iff {m n s l : ℕ} {fits : (Fin s × Fin s → ℤ) → Prop} (hf : FitsChar l fits)
    (hl : 2 ≤ l) {a : Fin m → Fin s × Fin s} {c : Fin n → Fin s × Fin s} (hg : Good a c)
    (i : Fin m) (j : Fin n) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
    fits (wt a c (fun i' => if i' = i then -σ else 0) (fun j' => if j' = j then σ else 0))
      ↔ Bsig σ a c i j := by
  constructor
  · intro h
    obtain ⟨i', hi', hb⟩ := key_forward hf hg j σ hσ _ _ h (fun _ => rfl) (fun i' => by
      by_cases e : i' = i <;> simp [e])
    have : i' = i := by
      by_contra e; exact hi' (if_neg e)
    rw [← this]; exact hb
  · exact key_backward hf hl hg i j σ hσ

end PEqualNP.Outside.L_lib_2494

namespace PEqualNP.Outside.L_lib_2494
open Finset

theorem lower_card {m s : ℕ} (f : Fin m → Fin s) (hf : StrictMono f) (t : Fin s) (i : Fin m) :
    f i < t ↔ i.val < (univ.filter (fun i' : Fin m => f i' < t)).card := by
  constructor
  · intro h
    have hsub : Finset.Iic i ⊆ univ.filter (fun i' : Fin m => f i' < t) := by
      intro i' hi'
      simp only [mem_filter, mem_univ, true_and]
      exact lt_of_le_of_lt (hf.monotone (Finset.mem_Iic.1 hi')) h
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this; omega
  · intro h
    by_contra hc
    have hsub : univ.filter (fun i' : Fin m => f i' < t) ⊆ Finset.Iio i := by
      intro i' hi'
      simp only [mem_filter, mem_univ, true_and] at hi'
      rw [Finset.mem_Iio]
      by_contra hlt
      exact hc (lt_of_le_of_lt (hf.monotone (not_lt.1 hlt)) hi')
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this; omega

def Xc {m n s : ℕ} (a : Fin m → Fin s × Fin s) (c : Fin n → Fin s × Fin s) (k : ℕ) : ℕ :=
  if h : k < n then (univ.filter (fun i : Fin m => (a i).1 < (c ⟨k, h⟩).1)).card else 0

def Yc {m n s : ℕ} (a : Fin m → Fin s × Fin s) (c : Fin n → Fin s × Fin s) (k : ℕ) : ℕ :=
  if h : k < n then (univ.filter (fun i : Fin m => (a i).2 < (c ⟨k, h⟩).2)).card else 0

theorem xc_le {m n s : ℕ} (a : Fin m → Fin s × Fin s) (c : Fin n → Fin s × Fin s) (k : ℕ) :
    Xc a c k ≤ m := by
  unfold Xc; split_ifs
  · exact le_trans (Finset.card_le_univ _) (by simp)
  · exact Nat.zero_le _

theorem yc_le {m n s : ℕ} (a : Fin m → Fin s × Fin s) (c : Fin n → Fin s × Fin s) (k : ℕ) :
    Yc a c k ≤ m := by
  unfold Yc; split_ifs
  · exact le_trans (Finset.card_le_univ _) (by simp)
  · exact Nat.zero_le _

theorem xc_mono {m n s : ℕ} {a : Fin m → Fin s × Fin s} {c : Fin n → Fin s × Fin s}
    (hg : Good a c) {k k' : ℕ} (h : k ≤ k') (hk' : k' < n) : Xc a c k ≤ Xc a c k' := by
  obtain ⟨-, -, -, -, s3, s4⟩ := hg
  unfold Xc; rw [dif_pos (by omega), dif_pos hk']
  apply Finset.card_le_card
  intro i hi
  simp only [mem_filter, mem_univ, true_and] at hi ⊢
  exact lt_of_lt_of_le hi (s3.monotone (Fin.mk_le_mk.2 h))

theorem yc_mono {m n s : ℕ} {a : Fin m → Fin s × Fin s} {c : Fin n → Fin s × Fin s}
    (hg : Good a c) {k k' : ℕ} (h : k ≤ k') (hk' : k' < n) : Yc a c k ≤ Yc a c k' := by
  obtain ⟨-, -, -, -, s3, s4⟩ := hg
  unfold Yc; rw [dif_pos (by omega), dif_pos hk']
  apply Finset.card_le_card
  intro i hi
  simp only [mem_filter, mem_univ, true_and] at hi ⊢
  exact lt_of_lt_of_le hi (s4.monotone (Fin.mk_le_mk.2 h))

theorem bef_lt {m n s : ℕ} {a : Fin m → Fin s × Fin s} {c : Fin n → Fin s × Fin s}
    (hg : Good a c) (i : Fin m) (j : Fin n) :
    (a i).1 ≠ (c j).1 ∧ (a i).2 ≠ (c j).2 ∧
    ((a i).1 < (c j).1 ↔ i.val < Xc a c j.val) ∧ ((a i).2 < (c j).2 ↔ i.val < Yc a c j.val) := by
  obtain ⟨i1, i2, s1, s2, -, -⟩ := hg
  refine ⟨fun e => Sum.inl_ne_inr (@i1 (Sum.inl i) (Sum.inr j) e),
    fun e => Sum.inl_ne_inr (@i2 (Sum.inl i) (Sum.inr j) e), ?_, ?_⟩
  · unfold Xc; rw [dif_pos j.2]; exact lower_card (fun i => (a i).1) s1 (c j).1 i
  · unfold Yc; rw [dif_pos j.2]; exact lower_card (fun i => (a i).2) s2 (c j).2 i

theorem bef_ac {m n s : ℕ} {a : Fin m → Fin s × Fin s} {c : Fin n → Fin s × Fin s}
    (hg : Good a c) (i : Fin m) (j : Fin n) :
    Bef (a i) (c j) ↔ Yc a c j.val ≤ i.val ∧ i.val < Xc a c j.val := by
  obtain ⟨ne1, ne2, hx, hy⟩ := bef_lt hg i j
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨not_lt.1 (fun h => absurd (hy.2 h) (not_lt.2 h2)), hx.1 (lt_of_le_of_ne h1 ne1)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨le_of_lt (hx.2 h2), not_lt.1 (fun h => absurd (hy.1 h) (not_lt.2 h1))⟩

theorem bef_ca {m n s : ℕ} {a : Fin m → Fin s × Fin s} {c : Fin n → Fin s × Fin s}
    (hg : Good a c) (i : Fin m) (j : Fin n) :
    Bef (c j) (a i) ↔ Xc a c j.val ≤ i.val ∧ i.val < Yc a c j.val := by
  obtain ⟨ne1, ne2, hx, hy⟩ := bef_lt hg i j
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨not_lt.1 (fun h => absurd (hx.2 h) (not_lt.2 h1)), hy.1 (lt_of_le_of_ne h2 ne2)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨not_lt.1 (fun h => absurd (hx.1 h) (not_lt.2 h1)), le_of_lt (hy.2 h2)⟩

def YesG {m n s : ℕ} (fits : (Fin s × Fin s → ℤ) → Prop) (a : Fin m → Fin s × Fin s)
    (c : Fin n → Fin s × Fin s) (Q : (Fin m → Set ℤ) × (Fin n → Set ℤ)) : Prop :=
  ∃ u v, fits (wt a c u v) ∧ (∀ i, u i ∈ Q.1 i) ∧ ∀ j, v j ∈ Q.2 j

noncomputable def starQ {m n : ℕ} (anchor : Fin n) (sign : ℤ) (pre : Bool) (cut : ℕ) :
    (Fin m → Set ℤ) × (Fin n → Set ℤ) :=
  (fun i => @ite (Set ℤ) (@ite Prop (pre = true) (Classical.propDecidable _)
      (i.val < cut) (cut ≤ i.val)) (Classical.propDecidable _) {0, -sign} {0},
   fun j => {@ite ℤ (j = anchor) (Classical.propDecidable _) sign 0})

def StarP {m n : ℕ} (Q : (Fin m → Set ℤ) × (Fin n → Set ℤ)) : Prop :=
  ∃ (anchor : Fin n) (sign : ℤ) (pre : Bool) (cut : ℕ), (sign = 1 ∨ sign = -1) ∧
    (∀ j, Q.2 j = {@ite ℤ (j = anchor) (Classical.propDecidable _) sign 0}) ∧
    ∀ i, Q.1 i = @ite (Set ℤ) (@ite Prop (pre = true) (Classical.propDecidable _)
      (i.val < cut) (cut ≤ i.val)) (Classical.propDecidable _) {0, -sign} {0}

def segP (pre : Bool) (cut i : ℕ) : Prop := if pre = true then i < cut else cut ≤ i

theorem seg_c (pre : Bool) (cut i : ℕ) :
    @ite Prop (pre = true) (Classical.propDecidable _) (i < cut) (cut ≤ i) ↔ segP pre cut i := by
  cases pre <;> simp [segP]

theorem yes_star {m n s l : ℕ} {fits : (Fin s × Fin s → ℤ) → Prop} (hf : FitsChar l fits)
    (hl : 2 ≤ l) {a : Fin m → Fin s × Fin s} {c : Fin n → Fin s × Fin s} (hg : Good a c)
    (j : Fin n) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (pre : Bool) (cut : ℕ) :
    YesG fits a c (starQ j σ pre cut) ↔ ∃ i : Fin m, segP pre cut i.val ∧ Bsig σ a c i j := by
  constructor
  · rintro ⟨u, v, hfit, hu, hv⟩
    have hv' : ∀ j', v j' = if j' = j then σ else 0 := by
      intro j'
      have := hv j'
      simp only [starQ, Set.mem_singleton_iff] at this
      rw [this]; exact ite_c _ _ _
    have hu' : ∀ i, (u i = 0 ∨ u i = -σ) ∧ (u i ≠ 0 → segP pre cut i.val) := by
      intro i
      have := hu i
      simp only [starQ] at this
      by_cases e : segP pre cut i.val
      · rw [if_pos ((seg_c pre cut i.val).2 e)] at this
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
        exact ⟨this, fun _ => e⟩
      · rw [if_neg (fun h => e ((seg_c pre cut i.val).1 h))] at this
        simp only [Set.mem_singleton_iff] at this
        exact ⟨Or.inl this, fun h => absurd this h⟩
    obtain ⟨i, hi, hb⟩ := key_forward hf hg j σ hσ u v hfit hv' (fun i => (hu' i).1)
    exact ⟨i, (hu' i).2 hi, hb⟩
  · rintro ⟨i, hs, hb⟩
    refine ⟨fun i' => if i' = i then -σ else 0, fun j' => if j' = j then σ else 0,
      key_backward hf hl hg i j σ hσ hb, ?_, ?_⟩
    · intro i'
      simp only [starQ]
      by_cases e : i' = i
      · subst e
        rw [if_pos ((seg_c pre cut i'.val).2 hs), if_pos rfl]; simp
      · rw [if_neg e]; split_ifs <;> simp
    · intro j'
      simp only [starQ, Set.mem_singleton_iff]
      exact (ite_c _ _ _).symm

noncomputable def enc {m n : ℕ} (hn : 0 < n) (Q : Tr.Qy) : (Fin m → Set ℤ) × (Fin n → Set ℤ) :=
  starQ (if h : Q.1 < n then ⟨Q.1, h⟩ else ⟨0, hn⟩) (if Q.2.1 = true then 1 else -1)
    Q.2.2.1 Q.2.2.2

theorem enc_star {m n : ℕ} (hn : 0 < n) (Q : Tr.Qy) : StarP (enc (m := m) hn Q) :=
  ⟨_, _, _, _, by split_ifs <;> simp, fun j => rfl, fun i => rfl⟩

theorem model {m n s l : ℕ} {fits : (Fin s × Fin s → ℤ) → Prop} (hf : FitsChar l fits)
    (hl : 2 ≤ l) (hn : 0 < n) {a : Fin m → Fin s × Fin s} {c : Fin n → Fin s × Fin s}
    (hg : Good a c) :
    Tr.Model m n (Xc a c) (Yc a c) (fun Q => YesG fits a c (enc hn Q)) := by
  refine ⟨fun k _ => ⟨xc_le a c k, yc_le a c k⟩,
    fun k k' h hk' => ⟨xc_mono hg h hk', yc_mono hg h hk'⟩, ?_⟩
  intro k hk sg pre cut
  have e : enc (m := m) hn (k, sg, pre, cut)
      = starQ ⟨k, hk⟩ (if sg = true then 1 else -1) pre cut := by
    simp only [enc, dif_pos hk]
  show YesG fits a c (enc hn (k, sg, pre, cut)) ↔ _
  rw [e, yes_star hf hl hg ⟨k, hk⟩ _ (by split_ifs <;> simp) pre cut]
  cases sg
  · constructor
    · rintro ⟨i, h1, h2⟩
      have h2' : Bef (c ⟨k, hk⟩) (a i) := by simpa [Bsig] using h2
      have h3 : Xc a c k ≤ i.val ∧ i.val < Yc a c k := (bef_ca hg i ⟨k, hk⟩).1 h2'
      exact ⟨i.val, i.2, h1, h3⟩
    · rintro ⟨i, hi, h1, h2⟩
      have h2' : Xc a c k ≤ i ∧ i < Yc a c k := h2
      refine ⟨⟨i, hi⟩, h1, ?_⟩
      have : Bef (c ⟨k, hk⟩) (a ⟨i, hi⟩) := (bef_ca hg ⟨i, hi⟩ ⟨k, hk⟩).2 h2'
      simpa [Bsig] using this
  · constructor
    · rintro ⟨i, h1, h2⟩
      have h2' : Bef (a i) (c ⟨k, hk⟩) := by simpa [Bsig] using h2
      have h3 : Yc a c k ≤ i.val ∧ i.val < Xc a c k := (bef_ac hg i ⟨k, hk⟩).1 h2'
      exact ⟨i.val, i.2, h1, h3⟩
    · rintro ⟨i, hi, h1, h2⟩
      have h2' : Yc a c k ≤ i ∧ i < Xc a c k := h2
      refine ⟨⟨i, hi⟩, h1, ?_⟩
      have : Bef (a ⟨i, hi⟩) (c ⟨k, hk⟩) := (bef_ac hg ⟨i, hi⟩ ⟨k, hk⟩).2 h2'
      simpa [Bsig] using this

theorem upper {m n s l : ℕ} {fits : (Fin s × Fin s → ℤ) → Prop} (hf : FitsChar l fits)
    (hl : 2 ≤ l) (hn : 0 < n) (d : ℕ) :
    ∃ (ask : List Bool → (Fin m → Set ℤ) × (Fin n → Set ℤ))
      (bits : {g : (Fin m → Fin s × Fin s) × (Fin n → Fin s × Fin s) // Good g.1 g.2} →
        Fin (2*n*(d+2)+2*((m-1)/2^d)) → Bool),
      (∀ h, StarP (ask h)) ∧
      (∀ g h, bits g = bits h →
        ∀ u v, fits (wt g.val.1 g.val.2 u v) ↔ fits (wt h.val.1 h.val.2 u v)) ∧
      ∀ g t, bits g t = true ↔
        YesG fits g.val.1 g.val.2 (ask ((List.ofFn (bits g)).take t.val)) := by
  obtain ⟨ask, bits, h1, h2, h3⟩ := Tr.solve_tree
    (P := {g : (Fin m → Fin s × Fin s) × (Fin n → Fin s × Fin s) // Good g.1 g.2})
    StarP (fun g Q => YesG fits g.val.1 g.val.2 Q) (enc hn) (enc_star hn)
    (Tr.loop m d ((m-1)/2^d) n 0 0 0) ((0, true, true, 0) : Tr.Qy) (2*n*(d+2)+2*((m-1)/2^d))
    (fun g => (Tr.search_main m n d _ _ _ (model hf hl hn g.2)).2)
  refine ⟨ask, bits, h1, fun g h hb u v => ?_, h3⟩
  have e := h2 g h hb
  rw [(Tr.search_main m n d _ _ _ (model hf hl hn g.2)).1,
    (Tr.search_main m n d _ _ _ (model hf hl hn h.2)).1] at e
  apply same_of hf g.2 h.2
  intro i j
  have ej := congrFun e j.val
  simp only [if_pos j.2] at ej
  have := Tr.info_dec _ _ _ _ j.val ej i.val
  rw [bef_ac g.2, bef_ac h.2, bef_ca g.2, bef_ca h.2]
  exact this

end PEqualNP.Outside.L_lib_2494

namespace PEqualNP.Outside.L_lib_2494
open Finset

theorem good_of {m n s : ℕ} (p : Fin m → Fin s) (p' : Fin n → Fin s) (r : Fin m → Fin s)
    (r' : Fin n → Fin s) (hp : StrictMono p) (hp' : StrictMono p') (hne : ∀ i j, p i ≠ p' j)
    (hr : StrictMono r) (hr' : StrictMono r') (hne' : ∀ i j, r i ≠ r' j) :
    Good (fun i => (p i, r i)) (fun j => (p' j, r' j)) := by
  refine ⟨?_, ?_, hp, hr, hp', hr'⟩
  · rintro (i | j) (i' | j') h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg Sum.inl (hp.injective h)
    · exact absurd h (hne i j')
    · exact absurd h.symm (hne i' j)
    · exact congrArg Sum.inr (hp'.injective h)
  · rintro (i | j) (i' | j') h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg Sum.inl (hr.injective h)
    · exact absurd h (hne' i j')
    · exact absurd h.symm (hne' i' j)
    · exact congrArg Sum.inr (hr'.injective h)

abbrev Sub (m n : ℕ) := {S : Finset (Fin (m+n)) // S.card = n}

theorem compl_card {m n : ℕ} (S : Sub m n) : (S.1)ᶜ.card = m := by
  rw [Finset.card_compl, S.2, Fintype.card_fin]; omega

def eS {m n : ℕ} (S : Sub m n) : Fin n ↪o Fin (m+n) := S.1.orderEmbOfFin S.2
def eC {m n : ℕ} (S : Sub m n) : Fin m ↪o Fin (m+n) := (S.1)ᶜ.orderEmbOfFin (compl_card S)

theorem eS_mem {m n : ℕ} (S : Sub m n) (j : Fin n) : eS S j ∈ S.1 :=
  Finset.orderEmbOfFin_mem _ _ _

theorem eC_notmem {m n : ℕ} (S : Sub m n) (i : Fin m) : eC S i ∉ S.1 :=
  Finset.mem_compl.1 (Finset.orderEmbOfFin_mem _ _ _)

theorem eC_ne {m n : ℕ} (S : Sub m n) (i : Fin m) (j : Fin n) : eC S i ≠ eS S j :=
  fun e => eC_notmem S i (e ▸ eS_mem S j)

theorem eS_surj {m n : ℕ} (S : Sub m n) {y : Fin (m+n)} (hy : y ∈ S.1) : ∃ j, eS S j = y := by
  have : y ∈ Set.range (eS S) := by
    unfold eS; rw [Finset.range_orderEmbOfFin]; exact hy
  exact this

theorem eC_surj {m n : ℕ} (S : Sub m n) {y : Fin (m+n)} (hy : y ∉ S.1) : ∃ i, eC S i = y := by
  have : y ∈ Set.range (eC S) := by
    unfold eC; rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.2 (Finset.mem_compl.2 hy)
  exact this

theorem eS_count {m n : ℕ} (S : Sub m n) (j : Fin n) :
    (eS S j).val = j.val + (univ.filter (fun i : Fin m => eC S i ≤ eS S j)).card := by
  classical
  have h1 := Finset.card_filter_add_card_filter_not (s := Finset.Iio (eS S j)) (fun y => y ∈ S.1)
  have h2 : (Finset.Iio (eS S j)).filter (fun y => y ∈ S.1) = (Finset.Iio j).image (eS S) := by
    ext y
    simp only [mem_filter, mem_Iio, mem_image]
    constructor
    · rintro ⟨hy, hyS⟩
      obtain ⟨j', rfl⟩ := eS_surj S hyS
      exact ⟨j', (eS S).lt_iff_lt.1 hy, rfl⟩
    · rintro ⟨j', hj', rfl⟩
      exact ⟨(eS S).lt_iff_lt.2 hj', eS_mem S j'⟩
  have h3 : (Finset.Iio (eS S j)).filter (fun y => ¬ y ∈ S.1)
      = (univ.filter (fun i : Fin m => eC S i ≤ eS S j)).image (eC S) := by
    ext y
    simp only [mem_filter, mem_Iio, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hy, hyS⟩
      obtain ⟨i, rfl⟩ := eC_surj S hyS
      exact ⟨i, le_of_lt hy, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨lt_of_le_of_ne hi (eC_ne S i j), eC_notmem S i⟩
  rw [h2, h3, Finset.card_image_of_injective _ (eS S).injective,
    Finset.card_image_of_injective _ (eC S).injective, Fin.card_Iio, Fin.card_Iio] at h1
  omega

theorem R_inj {m n : ℕ} (S S' : Sub m n)
    (h : ∀ i j, eC S i ≤ eS S j ↔ eC S' i ≤ eS S' j) : S = S' := by
  have he : ∀ j, eS S j = eS S' j := by
    intro j
    apply Fin.ext
    have hfil : univ.filter (fun i : Fin m => eC S i ≤ eS S j)
        = univ.filter (fun i : Fin m => eC S' i ≤ eS S' j) := by
      ext i; simp only [mem_filter, mem_univ, true_and]; exact h i j
    rw [eS_count S j, eS_count S' j, hfil]
  apply Subtype.ext
  have e1 := Finset.image_orderEmbOfFin_univ S.1 S.2
  have e2 := Finset.image_orderEmbOfFin_univ S'.1 S'.2
  calc S.1 = image (eS S) univ := e1.symm
    _ = image (eS S') univ := Finset.image_congr (fun j _ => he j)
    _ = S'.1 := e2

def aF {m n : ℕ} (S : Sub m n) (b : Bool) (i : Fin m) : Fin (m+n) × Fin (m+n) :=
  cond b (⟨n + i.val, by omega⟩, eC S i) (eC S i, ⟨n + i.val, by omega⟩)

def cF {m n : ℕ} (S : Sub m n) (b : Bool) (j : Fin n) : Fin (m+n) × Fin (m+n) :=
  cond b (⟨j.val, by omega⟩, eS S j) (eS S j, ⟨j.val, by omega⟩)

theorem goodF {m n : ℕ} (S : Sub m n) (b : Bool) : Good (aF S b) (cF S b) := by
  cases b
  · exact good_of (fun i => eC S i) (fun j => eS S j) (fun i => ⟨n + i.val, by omega⟩)
      (fun j => ⟨j.val, by omega⟩) (eC S).strictMono (eS S).strictMono (eC_ne S)
      (fun i i' h => by
        show n + i.val < n + i'.val
        have : i.val < i'.val := h
        omega)
      (fun j j' h => h)
      (fun i j e => by
        have := congrArg Fin.val e
        have := j.2
        simp only at *
        omega)
  · exact good_of (fun i => ⟨n + i.val, by omega⟩) (fun j => ⟨j.val, by omega⟩)
      (fun i => eC S i) (fun j => eS S j)
      (fun i i' h => by
        show n + i.val < n + i'.val
        have : i.val < i'.val := h
        omega)
      (fun j j' h => h)
      (fun i j e => by
        have := congrArg Fin.val e
        have := j.2
        simp only at *
        omega)
      (eC S).strictMono (eS S).strictMono (eC_ne S)

theorem relF {m n : ℕ} (S : Sub m n) (b : Bool) (i : Fin m) (j : Fin n) :
    (Bef (aF S b i) (cF S b j) ↔ (b = false ∧ eC S i ≤ eS S j)) ∧
    (Bef (cF S b j) (aF S b i) ↔ (b = true ∧ eC S i ≤ eS S j)) := by
  have hj := j.2
  cases b
  · refine ⟨⟨fun h => ⟨rfl, h.1⟩, fun h => ⟨h.2, ?_⟩⟩, ⟨fun h => ?_, fun h => absurd h.1 (by simp)⟩⟩
    · show j.val ≤ n + i.val
      omega
    · have h2 : n + i.val ≤ j.val := h.2
      omega
  · refine ⟨⟨fun h => ?_, fun h => absurd h.1 (by simp)⟩, ⟨fun h => ⟨rfl, h.2⟩, fun h => ⟨?_, h.2⟩⟩⟩
    · have h2 : n + i.val ≤ j.val := h.1
      omega
    · show j.val ≤ n + i.val
      omega

theorem bsig_one {m n s : ℕ} (a : Fin m → Fin s × Fin s) (c : Fin n → Fin s × Fin s)
    (i : Fin m) (j : Fin n) : Bsig 1 a c i j ↔ Bef (a i) (c j) := by simp [Bsig]

theorem bsig_neg {m n s : ℕ} (a : Fin m → Fin s × Fin s) (c : Fin n → Fin s × Fin s)
    (i : Fin m) (j : Fin n) : Bsig (-1) a c i j ↔ Bef (c j) (a i) := by simp [Bsig]

theorem count_aux {α β : Type} [Fintype α] [Fintype β] (p : α → Prop) (f : α → β)
    (hone : ∀ x x', p x → p x' → x = x')
    (hinj : ∀ x x', ¬ p x → ¬ p x' → f x = f x' → x = x') :
    Fintype.card α ≤ Fintype.card β + 1 := by
  classical
  have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset α)) p
  have h2 : (univ.filter p).card ≤ 1 := Finset.card_le_one.2
    (fun a ha b hb => hone a b (mem_filter.1 ha).2 (mem_filter.1 hb).2)
  have h3 : (univ.filter (fun a => ¬ p a)).card ≤ (univ : Finset β).card :=
    Finset.card_le_card_of_injOn f (fun _ _ => mem_univ _)
      (fun a ha b hb h => hinj a b (mem_filter.1 (mem_coe.1 ha)).2 (mem_filter.1 (mem_coe.1 hb)).2 h)
  rw [Finset.card_univ] at h1 h3
  omega

def GF {m n : ℕ} (x : Sub m n × Bool) :
    {g : (Fin m → Fin (m+n) × Fin (m+n)) × (Fin n → Fin (m+n) × Fin (m+n)) // Good g.1 g.2} :=
  ⟨(aF x.1 x.2, cF x.1 x.2), goodF x.1 x.2⟩

theorem lower {m n l : ℕ} {fits : (Fin (m+n) × Fin (m+n) → ℤ) → Prop} (hf : FitsChar l fits)
    (hl : 2 ≤ l) (q : ℕ)
    (bits : {g : (Fin m → Fin (m+n) × Fin (m+n)) × (Fin n → Fin (m+n) × Fin (m+n)) //
      Good g.1 g.2} → Fin q → Bool)
    (hsame : ∀ g h, bits g = bits h →
      ∀ u v, fits (wt g.val.1 g.val.2 u v) ↔ fits (wt h.val.1 h.val.2 u v)) :
    2 * Nat.choose (m+n) n ≤ 2^q + 1 := by
  have hrel : ∀ x x' : Sub m n × Bool, bits (GF x) = bits (GF x') → ∀ i j,
      ((x.2 = false ∧ eC x.1 i ≤ eS x.1 j) ↔ (x'.2 = false ∧ eC x'.1 i ≤ eS x'.1 j)) ∧
      ((x.2 = true ∧ eC x.1 i ≤ eS x.1 j) ↔ (x'.2 = true ∧ eC x'.1 i ≤ eS x'.1 j)) := by
    intro x x' hb i j
    have hs := hsame _ _ hb
    have p1 := pair_iff hf hl (goodF x.1 x.2) i j 1 (Or.inl rfl)
    have p1' := pair_iff hf hl (goodF x'.1 x'.2) i j 1 (Or.inl rfl)
    have p2 := pair_iff hf hl (goodF x.1 x.2) i j (-1) (Or.inr rfl)
    have p2' := pair_iff hf hl (goodF x'.1 x'.2) i j (-1) (Or.inr rfl)
    have r := relF x.1 x.2 i j
    have r' := relF x'.1 x'.2 i j
    have t1 : Bsig 1 (aF x.1 x.2) (cF x.1 x.2) i j ↔ Bsig 1 (aF x'.1 x'.2) (cF x'.1 x'.2) i j :=
      p1.symm.trans ((hs _ _).trans p1')
    have t2 : Bsig (-1) (aF x.1 x.2) (cF x.1 x.2) i j ↔
        Bsig (-1) (aF x'.1 x'.2) (cF x'.1 x'.2) i j :=
      p2.symm.trans ((hs _ _).trans p2')
    exact ⟨r.1.symm.trans ((bsig_one _ _ i j).symm.trans (t1.trans ((bsig_one _ _ i j).trans r'.1))),
      r.2.symm.trans ((bsig_neg _ _ i j).symm.trans (t2.trans ((bsig_neg _ _ i j).trans r'.2)))⟩
  have key := count_aux (α := Sub m n × Bool) (β := Fin q → Bool)
    (fun x => x.2 = true ∧ ∀ i j, ¬ eC x.1 i ≤ eS x.1 j) (fun x => bits (GF x))
    (by
      rintro ⟨S, b⟩ ⟨S', b'⟩ ⟨hb, h1⟩ ⟨hb', h2⟩
      have hb0 : b = true := hb
      have hb0' : b' = true := hb'
      have : S = S' := R_inj S S'
        (fun i j => ⟨fun h => absurd h (h1 i j), fun h => absurd h (h2 i j)⟩)
      rw [this, hb0, hb0'])
    (by
      rintro ⟨S, b⟩ ⟨S', b'⟩ hx hx' hb
      have hr := hrel _ _ hb
      cases b <;> cases b'
      · have : S = S' := R_inj S S' (fun i j => by
          have := (hr i j).1
          exact ⟨fun h => (this.1 ⟨rfl, h⟩).2, fun h => (this.2 ⟨rfl, h⟩).2⟩)
        rw [this]
      · exact absurd ⟨rfl, fun i j h =>
          absurd (((hr i j).2).2 ⟨rfl, h⟩).1 Bool.false_ne_true⟩ hx'
      · exact absurd ⟨rfl, fun i j h =>
          absurd (((hr i j).2).1 ⟨rfl, h⟩).1 Bool.false_ne_true⟩ hx
      · have : S = S' := R_inj S S' (fun i j => by
          have := (hr i j).2
          exact ⟨fun h => (this.1 ⟨rfl, h⟩).2, fun h => (this.2 ⟨rfl, h⟩).2⟩)
        rw [this])
  have hU : Fintype.card (Sub m n × Bool) = Nat.choose (m+n) n * 2 := by
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_finset_len, Fintype.card_fin]
  have hu : Fintype.card (Fin q → Bool) = 2^q := by simp
  omega

end PEqualNP.Outside.L_lib_2494

theorem PEqualNP.Outside.L_lib_2494 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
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
  let star := fun (Q : Menu) => ∃ (anchor : J) (sign : ℤ) (pre : Bool) (cut : ℕ),
    (sign = 1 ∨ sign = -1) ∧
    (∀ j, Q.2 j = {if j = anchor then sign else 0}) ∧
    ∀ i, Q.1 i = if (if pre then i.val < cut else cut ≤ i.val) then {0, -sign} else {0}
  let solve := fun (allow : Menu → Prop) (q : ℕ) =>
    ∃ (ask : List Bool → Menu) (bits : P → Fin q → Bool),
      (∀ h, allow (ask h)) ∧ (∀ g h, bits g = bits h → same g h) ∧
      ∀ g t, bits g t = true ↔ yes g (ask ((List.ofFn (bits g)).take t.val))
  (∀ d : ℕ, solve star (2*n*(d+2)+2*((m-1)/2^d))) ∧
  ∀ q : ℕ, solve (fun _ => True) q → 2*Nat.choose (m+n) n ≤ 2^q+1) := by
  intro m n b l hn hnm hb hl s p D mesh C legal rim step hx vy around F V fits I J good realizes P Menu same yes star solve
  have hf : PEqualNP.Outside.L_lib_2494.FitsChar l fits :=
    PEqualNP.Outside.L_lib_2494.fits_char (m+n) b l (by omega) hb hl
  refine ⟨fun d => PEqualNP.Outside.L_lib_2494.upper hf hl hn d, fun q hq => ?_⟩
  obtain ⟨ask, bits, -, h2, -⟩ := hq
  exact PEqualNP.Outside.L_lib_2494.lower hf hl q bits h2
