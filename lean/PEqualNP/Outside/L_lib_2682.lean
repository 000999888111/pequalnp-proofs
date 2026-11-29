import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2682.Geo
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

end PEqualNP.Outside.L_lib_2682.Geo

namespace PEqualNP.Outside.L_lib_2682.Geo.General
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

end PEqualNP.Outside.L_lib_2682.Geo.General

namespace PEqualNP.Outside.L_lib_2682.Geo.Several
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

end PEqualNP.Outside.L_lib_2682.Geo.Several

namespace PEqualNP.Outside.L_lib_2682
open PEqualNP.Outside.L_lib_2682.Geo PEqualNP.Outside.L_lib_2682.Geo.General PEqualNP.Outside.L_lib_2682.Geo.Several in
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

end PEqualNP.Outside.L_lib_2682

namespace PEqualNP.Outside.L_lib_2682
open Finset

def Bef {s : ℕ} (a h : Fin s × Fin s) : Prop := a.1 ≤ h.1 ∧ h.2 ≤ a.2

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
end PEqualNP.Outside.L_lib_2682

namespace PEqualNP.Outside.L_lib_2682
open Finset

def Adm (l : ℕ) {n : ℕ} (c : Fin n) (u : Fin n → ℤ) : Prop :=
  (∑ j, u j = 0) ∧ (∀ j, 3 * (u j).natAbs ≤ 2*l) ∧
    ∀ r ≤ n, ∑ j : Fin n, (if (j.val + n - c.val) % n < r then u j else 0) ≤ 0

def Hs {n : ℕ} (u : Fin n → ℤ) (x : ℕ) : ℤ := ∑ j : Fin n, if j.val < x then u j else 0

def Adm2 (l : ℕ) {n : ℕ} (c : Fin n) (u : Fin n → ℤ) : Prop :=
  Hs u n = 0 ∧ (∀ j, 3 * (u j).natAbs ≤ 2*l) ∧ ∀ x ≤ n, Hs u x ≤ Hs u c.val

theorem kk_eq {n c j : ℕ} (hc : c < n) (hj : j < n) :
    (j + n - c) % n = if c ≤ j then j - c else j + n - c := by
  split_ifs with h
  · have : j + n - c = (j - c) + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

theorem Hs_zero {n : ℕ} (u : Fin n → ℤ) : Hs u 0 = 0 := by
  unfold Hs; apply Finset.sum_eq_zero; intro j _; rw [if_neg (by omega)]

theorem Hs_full {n : ℕ} (u : Fin n → ℤ) : Hs u n = ∑ j, u j := by
  unfold Hs; apply Finset.sum_congr rfl; intro j _; rw [if_pos j.isLt]

theorem Hs_succ {n : ℕ} (u : Fin n → ℤ) (i : ℕ) (h : i < n) :
    Hs u (i+1) = Hs u i + u ⟨i, h⟩ := by
  unfold Hs
  have e : u ⟨i, h⟩ = ∑ j : Fin n, if j = ⟨i,h⟩ then u j else 0 := by simp
  rw [e, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _
  by_cases hj : j = ⟨i, h⟩
  · subst hj; simp
  · have : j.val ≠ i := fun e => hj (Fin.ext e)
    rw [if_neg hj]
    by_cases h2 : j.val < i
    · rw [if_pos h2, if_pos (by omega)]; simp
    · rw [if_neg h2, if_neg (by omega)]; simp

theorem pre_eq {n : ℕ} (u : Fin n → ℤ) (c : Fin n) (r : ℕ) (hr : r ≤ n) :
    ∑ j : Fin n, (if (j.val + n - c.val) % n < r then u j else 0) =
      if c.val + r ≤ n then Hs u (c.val + r) - Hs u c.val
      else Hs u n - Hs u c.val + Hs u (c.val + r - n) := by
  have hc := c.isLt
  split_ifs with h
  · unfold Hs; rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _
    have hj := j.isLt
    rw [kk_eq hc hj]
    split_ifs <;> first | (exfalso; omega) | simp
  · unfold Hs; rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    have hj := j.isLt
    rw [kk_eq hc hj]
    split_ifs <;> first | (exfalso; omega) | simp

theorem adm_iff {l n : ℕ} (c : Fin n) (u : Fin n → ℤ) : Adm l c u ↔ Adm2 l c u := by
  have hc := c.isLt
  unfold Adm Adm2
  rw [← Hs_full]
  constructor
  · rintro ⟨h0, hcap, hp⟩
    refine ⟨h0, hcap, fun x hx => ?_⟩
    by_cases hxc : c.val ≤ x
    · have := hp (x - c.val) (by omega)
      rw [pre_eq u c _ (by omega), if_pos (by omega)] at this
      have e : c.val + (x - c.val) = x := by omega
      rw [e] at this; linarith
    · by_cases hx0 : x = 0
      · subst hx0
        have := hp (n - c.val) (by omega)
        rw [pre_eq u c _ (by omega), if_pos (by omega)] at this
        have e : c.val + (n - c.val) = n := by omega
        rw [e, h0] at this; rw [Hs_zero]; linarith
      · have := hp (x + n - c.val) (by omega)
        rw [pre_eq u c _ (by omega), if_neg (by omega)] at this
        have e : c.val + (x + n - c.val) - n = x := by omega
        rw [e, h0] at this; linarith
  · rintro ⟨h0, hcap, hp⟩
    refine ⟨h0, hcap, fun r hr => ?_⟩
    rw [pre_eq u c r hr]
    split_ifs with h
    · have := hp (c.val + r) h; linarith
    · have := hp (c.val + r - n) (by omega); rw [h0]; linarith

theorem same_height {l n : ℕ} (u : Fin n → ℤ) (c c' : Fin n) (h : Hs u c'.val = Hs u c.val) :
    Adm2 l c u → Adm2 l c' u :=
  fun ⟨a, b, d⟩ => ⟨a, b, fun x hx => by rw [h]; exact d x hx⟩

theorem change_ne {l n : ℕ} (u : Fin n → ℤ) (B : Finset (Fin n))
    (hB : ∀ c, Adm2 l c u ↔ c ∈ B) (j : Fin n)
    (hj : ¬ (j ∈ B ↔ ∃ x ∈ B, x.val = (j.val + 1) % n)) : u j ≠ 0 := by
  intro h0
  apply hj
  have hn := j.isLt
  have hs := Hs_succ u j.val hn
  have hs' : Hs u (j.val+1) = Hs u j.val := by
    rw [hs]; show Hs u j.val + u j = _; rw [h0, add_zero]
  have hlt : (j.val+1) % n < n := Nat.mod_lt _ (by omega)
  have key : Hs u n = 0 → Hs u ((j.val+1) % n) = Hs u j.val := by
    intro bal
    by_cases e : j.val + 1 = n
    · rw [e, Nat.mod_self, Hs_zero, ← hs', e, bal]
    · rw [Nat.mod_eq_of_lt (by omega), hs']
  have iff1 : j ∈ B ↔ (⟨(j.val+1) % n, hlt⟩ : Fin n) ∈ B := by
    rw [← hB, ← hB]
    exact ⟨fun h => same_height u j ⟨_, hlt⟩ (key h.1) h,
      fun h => same_height u ⟨_, hlt⟩ j (key h.1).symm h⟩
  rw [iff1]
  constructor
  · intro h; exact ⟨⟨_, hlt⟩, h, rfl⟩
  · rintro ⟨x, hx, hxe⟩
    have : x = ⟨(j.val+1) % n, hlt⟩ := Fin.ext hxe
    rw [← this]; exact hx

noncomputable def gB {n : ℕ} (B : Finset (Fin n)) (i : ℕ) : ℤ :=
  @ite ℤ (∃ x ∈ B, x.val = i % n) (Classical.propDecidable _) 0 (-1)

noncomputable def uB {n : ℕ} (B : Finset (Fin n)) (j : Fin n) : ℤ :=
  gB B (j.val+1) - gB B j.val

theorem gB_cases {n : ℕ} (B : Finset (Fin n)) (i : ℕ) :
    (gB B i = 0 ∧ ∃ x ∈ B, x.val = i % n) ∨ (gB B i = -1 ∧ ¬ ∃ x ∈ B, x.val = i % n) := by
  unfold gB
  by_cases h : ∃ x ∈ B, x.val = i % n
  · left; exact ⟨if_pos h, h⟩
  · right; exact ⟨if_neg h, h⟩

theorem gB_mem {n : ℕ} (B : Finset (Fin n)) (c : Fin n) :
    (∃ x ∈ B, x.val = c.val % n) ↔ c ∈ B := by
  rw [Nat.mod_eq_of_lt c.isLt]
  constructor
  · rintro ⟨x, hx, e⟩
    have := Fin.ext e; subst this; exact hx
  · exact fun h => ⟨c, h, rfl⟩

theorem Hs_uB {n : ℕ} (B : Finset (Fin n)) :
    ∀ x ≤ n, Hs (uB B) x = gB B x - gB B 0 := by
  intro x
  induction x with
  | zero => intro _; rw [Hs_zero]; ring
  | succ x ih =>
    intro hx
    rw [Hs_succ _ x (by omega), ih (by omega)]
    show _ + (gB B (x+1) - gB B x) = _
    ring

theorem gB_n {n : ℕ} (B : Finset (Fin n)) : gB B n = gB B 0 := by
  unfold gB; rw [Nat.mod_self, Nat.zero_mod]

theorem uB_abs {n : ℕ} (B : Finset (Fin n)) (j : Fin n) : (uB B j).natAbs ≤ 1 := by
  unfold uB
  rcases gB_cases B (j.val+1) with ⟨h, _⟩ | ⟨h, _⟩ <;>
    rcases gB_cases B j.val with ⟨h', _⟩ | ⟨h', _⟩ <;> omega

theorem uB_adm {l n : ℕ} (hl : 2 ≤ l) (B : Finset (Fin n)) (hB : B.Nonempty) (c : Fin n) :
    Adm2 l c (uB B) ↔ c ∈ B := by
  unfold Adm2
  constructor
  · rintro ⟨_, _, hp⟩
    obtain ⟨x, hx⟩ := hB
    have := hp x.val (le_of_lt x.isLt)
    rw [Hs_uB B _ (le_of_lt x.isLt), Hs_uB B _ (le_of_lt c.isLt)] at this
    rcases gB_cases B c.val with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact (gB_mem B c).1 h2
    · rcases gB_cases B x.val with ⟨h3, _⟩ | ⟨_, h4⟩
      · exfalso; omega
      · exact absurd ((gB_mem B x).2 hx) h4
  · intro hc
    refine ⟨by rw [Hs_uB B n le_rfl, gB_n]; ring,
      fun j => by have := uB_abs B j; omega, fun x hx => ?_⟩
    rw [Hs_uB B x hx, Hs_uB B _ (le_of_lt c.isLt)]
    rcases gB_cases B c.val with ⟨h1, _⟩ | ⟨_, h2⟩
    · rcases gB_cases B x with ⟨h3, _⟩ | ⟨h3, _⟩ <;> omega
    · exact absurd ((gB_mem B c).2 hc) h2

theorem uB_pins {n : ℕ} (B : Finset (Fin n)) (j : Fin n) :
    uB B j ≠ 0 ↔ ¬ (j ∈ B ↔ ∃ x ∈ B, x.val = (j.val+1) % n) := by
  rw [← gB_mem B j]; unfold uB
  rcases gB_cases B (j.val+1) with ⟨h, h2⟩ | ⟨h, h2⟩ <;>
    rcases gB_cases B j.val with ⟨h', h2'⟩ | ⟨h', h2'⟩
  · constructor
    · intro hh hiff; omega
    · intro hh; exact absurd (Iff.intro (fun _ => h2) (fun _ => h2')) hh
  · constructor
    · intro hh hiff; exact h2' (hiff.2 h2)
    · intro hh; omega
  · constructor
    · intro hh hiff; exact h2 (hiff.1 h2')
    · intro hh; omega
  · constructor
    · intro hh hiff; omega
    · intro hh; exact absurd (Iff.intro (fun p => absurd p h2') (fun q => absurd q h2)) hh

theorem adm_zero {l n : ℕ} (c : Fin n) : Adm2 l c (fun _ => 0) :=
  ⟨by unfold Hs; simp, fun j => by simp, fun x _ => by unfold Hs; simp⟩

end PEqualNP.Outside.L_lib_2682

namespace PEqualNP.Outside.L_lib_2682
open Finset

theorem blocks {m l : ℕ} (n : Fin m → ℕ)
    (w : (a : Fin m) → Fin (n a) → ℤ) (B : (a : Fin m) → Finset (Fin (n a)))
    (hne : ∀ a, (B a).Nonempty)
    (hw : ∀ c : (a : Fin m) → Fin (n a), (∀ a, Adm2 l (c a) (w a)) ↔ ∀ a, c a ∈ B a) :
    ∀ a x, Adm2 l x (w a) ↔ x ∈ B a := by
  classical
  choose c0 hc0 using hne
  have h0 : ∀ a, Adm2 l (c0 a) (w a) := (hw c0).2 hc0
  intro a x
  constructor
  · intro hx
    have : ∀ a', Adm2 l (Function.update c0 a x a') (w a') := by
      intro a'
      by_cases e : a' = a
      · subst e; rw [Function.update_self]; exact hx
      · rw [Function.update_of_ne e]; exact h0 a'
    have := (hw _).1 this a
    rwa [Function.update_self] at this
  · intro hx
    have : ∀ a', Function.update c0 a x a' ∈ B a' := by
      intro a'
      by_cases e : a' = a
      · subst e; rw [Function.update_self]; exact hx
      · rw [Function.update_of_ne e]; exact hc0 a'
    have := (hw _).2 this a
    rwa [Function.update_self] at this

theorem mem_filter_g {α : Type} {p : α → Prop} {d : DecidablePred p} {s : Finset α} {a : α} :
    a ∈ @Finset.filter α p d s ↔ a ∈ s ∧ p a := Finset.mem_filter

theorem mem_image_g {α β : Type} {d : DecidableEq β} {f : α → β} {s : Finset α} {b : β} :
    b ∈ @Finset.image α β d f s ↔ ∃ a ∈ s, f a = b := Finset.mem_image

theorem single_sum {n : ℕ} (hn : 0 < n) :
    ∑ j : Fin n, (if j.val = 0 then (1:ℤ) else 0) = 1 := by
  rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
  · simp
  · intro j _ hj; rw [if_neg]; intro h0; exact hj (Fin.ext h0)
  · intro h; exact absurd (mem_univ _) h

end PEqualNP.Outside.L_lib_2682

namespace PEqualNP.Outside.L_lib_2682
open Finset

theorem off_props {m : ℕ} (n : Fin m → ℕ) (S : Fin m → Finset (Fin m))
    (hS : ∀ a t, t ∈ S a ↔ t < a) :
    (∀ a a', a < a' → (∑ i ∈ S a, n i) + n a ≤ ∑ i ∈ S a', n i) ∧
      ∀ a, (∑ i ∈ S a, n i) + n a ≤ ∑ i, n i := by
  classical
  have hins : ∀ a, (∑ i ∈ S a, n i) + n a = ∑ i ∈ insert a (S a), n i := by
    intro a; rw [Finset.sum_insert (by rw [hS]; exact lt_irrefl a), add_comm]
  refine ⟨fun a a' h => ?_, fun a => ?_⟩
  · rw [hins]; apply Finset.sum_le_sum_of_subset
    intro t ht
    rw [Finset.mem_insert, hS] at ht; rw [hS]
    rcases ht with rfl | ht
    · exact h
    · exact lt_trans ht h
  · rw [hins]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem sum_pos' {m : ℕ} (hm : 0 < m) (n : Fin m → ℕ) (hn : ∀ a, 2 ≤ n a) :
    0 < ∑ a, n a :=
  lt_of_lt_of_le (by have := hn ⟨0, hm⟩; omega)
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ (⟨0, hm⟩ : Fin m)))

theorem answers_gen {m l s : ℕ} (n : Fin m → ℕ) (hn : ∀ a, 2 ≤ n a)
    (fits : (Fin s × Fin s → ℤ) → Prop) (hf : FitsChar l fits)
    (off : Fin m → ℕ) (hoff : ∀ a a', a < a' → off a + n a ≤ off a')
    (hs : ∀ a, off a + n a ≤ s)
    (c : (a : Fin m) → Fin (n a)) (w : (a : Fin m) → Fin (n a) → ℤ) :
    ∃ pos : (Σ a : Fin m, Fin (n a)) → Fin s × Fin s,
      (∀ a j, (pos ⟨a, j⟩).1.val = off a + (j.val + n a - (c a).val) % n a) ∧
      (∀ a j, (pos ⟨a, j⟩).2.val = off a + (n a - 1 - (j.val + n a - (c a).val) % n a)) ∧
      ∀ Wf : Fin s × Fin s → ℤ,
        (∀ h, Wf h = ∑ t, @ite ℤ (pos t = h) (Classical.propDecidable _) (w t.1 t.2) 0) →
        (fits Wf ↔ ∀ a, Adm2 l (c a) (w a)) := by
  have hpos : ∀ a, 0 < n a := fun a => by have := hn a; omega
  obtain ⟨kk, hkk⟩ : ∃ kk : (Σ a : Fin m, Fin (n a)) → ℕ,
      ∀ t, kk t = (t.2.val + n t.1 - (c t.1).val) % n t.1 := ⟨_, fun _ => rfl⟩
  have hk : ∀ t, kk t < n t.1 := fun t => by rw [hkk]; exact Nat.mod_lt _ (hpos _)
  obtain ⟨pos, hp1, hp2⟩ : ∃ pos : (Σ a : Fin m, Fin (n a)) → Fin s × Fin s,
      (∀ t, (pos t).1.val = off t.1 + kk t) ∧
      (∀ t, (pos t).2.val = off t.1 + (n t.1 - 1 - kk t)) :=
    ⟨fun t => (⟨off t.1 + kk t, by have := hk t; have := hs t.1; omega⟩,
      ⟨off t.1 + (n t.1 - 1 - kk t), by have := hk t; have := hs t.1; omega⟩),
      fun _ => rfl, fun _ => rfl⟩
  refine ⟨pos, fun a j => by rw [hp1, hkk], fun a j => by rw [hp2, hkk], ?_⟩
  have kinj : ∀ a (j j' : Fin (n a)), kk ⟨a, j⟩ = kk ⟨a, j'⟩ → j = j' := by
    intro a j j' h
    rw [hkk, hkk] at h
    dsimp only at h
    rw [kk_eq (c a).isLt j.isLt, kk_eq (c a).isLt j'.isLt] at h
    apply Fin.ext
    have := (c a).isLt; have := j.isLt; have := j'.isLt
    split_ifs at h <;> omega
  have sig : ∀ t t' : (Σ a : Fin m, Fin (n a)), t.1 = t'.1 → kk t = kk t' → t = t' := by
    rintro ⟨a, j⟩ ⟨a', j'⟩ h1 h2
    dsimp only at h1
    subst h1
    rw [kinj a j j' h2]
  have i1 : Function.Injective (fun t => (pos t).1) := by
    intro t t' h
    have hv : (pos t).1.val = (pos t').1.val := congrArg Fin.val h
    rw [hp1, hp1] at hv
    have h1 := hk t
    have h2 := hk t'
    rcases lt_trichotomy t.1 t'.1 with hlt | heq | hgt
    · have := hoff _ _ hlt; omega
    · apply sig t t' heq; rw [heq] at hv; omega
    · have := hoff _ _ hgt; omega
  have i2 : Function.Injective (fun t => (pos t).2) := by
    intro t t' h
    have hv : (pos t).2.val = (pos t').2.val := congrArg Fin.val h
    rw [hp2, hp2] at hv
    have h1 := hk t
    have h2 := hk t'
    rcases lt_trichotomy t.1 t'.1 with hlt | heq | hgt
    · have := hoff _ _ hlt; omega
    · apply sig t t' heq; rw [heq] at hv h1; omega
    · have := hoff _ _ hgt; omega
  have bef : ∀ t t', Bef (pos t') (pos t) ↔ t'.1 = t.1 ∧ kk t' ≤ kk t := by
    intro t t'
    unfold Bef
    rw [Fin.le_def, Fin.le_def, hp1, hp1, hp2, hp2]
    have h1 := hk t
    have h2 := hk t'
    constructor
    · rintro ⟨ha, hb⟩
      rcases lt_trichotomy t'.1 t.1 with hlt | heq | hgt
      · have := hoff _ _ hlt; omega
      · refine ⟨heq, ?_⟩; rw [heq] at ha; omega
      · have := hoff _ _ hgt; omega
    · rintro ⟨heq, hle⟩
      rw [heq]; rw [heq] at h2
      constructor <;> omega
  intro Wf hw0
  have R : fits Wf ↔ (∑ t : (Σ a : Fin m, Fin (n a)), w t.1 t.2) = 0 ∧
      (∀ t : (Σ a : Fin m, Fin (n a)), 3 * (w t.1 t.2).natAbs ≤ 2*l) ∧
      ∀ T : Finset (Σ a : Fin m, Fin (n a)),
        (∀ t ∈ T, ∀ t', Bef (pos t') (pos t) → t' ∈ T) → ∑ t ∈ T, w t.1 t.2 ≤ 0 :=
    real_gen hf pos (fun t => w t.1 t.2) i1 i2 Wf hw0
  rw [R]
  refine Iff.trans ?_ (forall_congr' (fun a => adm_iff (l := l) (c a) (w a)))
  constructor
  · rintro ⟨h1, h2, h3⟩
    have pre : ∀ a, ∀ r ≤ n a, ∑ j : Fin (n a),
        (if (j.val + n a - (c a).val) % n a < r then w a j else 0) ≤ 0 := by
      intro a r _
      have := h3 ((univ.filter (fun j : Fin (n a) => kk ⟨a, j⟩ < r)).map
        (Function.Embedding.sigmaMk a)) (by
          intro t ht t' hb
          rw [Finset.mem_map] at ht ⊢
          obtain ⟨j, hj, rfl⟩ := ht
          rw [Finset.mem_filter] at hj
          rw [bef] at hb
          simp only [Function.Embedding.sigmaMk_apply] at hb
          obtain ⟨a', j'⟩ := t'
          obtain ⟨hb1, hb2⟩ := hb
          dsimp only at hb1
          subst hb1
          exact ⟨j', Finset.mem_filter.2 ⟨mem_univ _, lt_of_le_of_lt hb2 hj.2⟩, rfl⟩)
      rw [Finset.sum_map, Finset.sum_filter] at this
      simp only [hkk, Function.Embedding.sigmaMk_apply] at this
      exact this
    have tot : ∀ a, ∑ j, w a j ≤ 0 := by
      intro a
      have := pre a (n a) le_rfl
      have e : ∑ j : Fin (n a), (if (j.val + n a - (c a).val) % n a < n a then w a j else 0)
          = ∑ j, w a j :=
        Finset.sum_congr rfl (fun j _ => if_pos (Nat.mod_lt _ (hpos a)))
      rw [e] at this; exact this
    rw [Fintype.sum_sigma] at h1
    have bal : ∀ a, ∑ j, w a j = 0 := by
      intro a
      exact (Finset.sum_eq_zero_iff_of_nonpos (fun a _ => tot a)).1 h1 a (mem_univ a)
    intro a
    exact ⟨bal a, fun j => h2 ⟨a, j⟩, pre a⟩
  · intro h
    refine ⟨?_, fun t => (h t.1).2.1 t.2, fun T hT => ?_⟩
    · rw [Fintype.sum_sigma]; exact Finset.sum_eq_zero (fun a _ => (h a).1)
    · classical
      have e : ∑ t ∈ T, w t.1 t.2 = ∑ t, if t ∈ T then w t.1 t.2 else 0 := by
        rw [← Finset.sum_filter]
        exact Finset.sum_congr (by ext t; simp) (fun _ _ => rfl)
      rw [e, Fintype.sum_sigma]
      apply Finset.sum_nonpos; intro a _
      dsimp only
      obtain ⟨hbal, hcap, hpre⟩ := h a
      by_cases hemp : ∃ j : Fin (n a), (⟨a, j⟩ : Σ a : Fin m, Fin (n a)) ∈ T
      · obtain ⟨j0, hj0, hmax⟩ := Finset.exists_max_image
          (univ.filter (fun j : Fin (n a) => (⟨a, j⟩ : Σ a : Fin m, Fin (n a)) ∈ T))
          (fun j => kk ⟨a, j⟩)
          (by obtain ⟨j, hj⟩ := hemp; exact ⟨j, Finset.mem_filter.2 ⟨mem_univ _, hj⟩⟩)
        have := hpre (kk ⟨a, j0⟩ + 1) (hk ⟨a, j0⟩)
        refine le_of_eq_of_le (Finset.sum_congr rfl (fun j _ => ?_)) this
        have hkj : kk ⟨a, j⟩ = (j.val + n a - (c a).val) % n a := hkk ⟨a, j⟩
        rw [← hkj]
        by_cases hjT : (⟨a, j⟩ : Σ a : Fin m, Fin (n a)) ∈ T
        · rw [if_pos hjT, if_pos]
          have := hmax j (Finset.mem_filter.2 ⟨mem_univ _, hjT⟩)
          omega
        · rw [if_neg hjT, if_neg]
          intro hlt; apply hjT
          exact hT ⟨a, j0⟩ (Finset.mem_filter.1 hj0).2 ⟨a, j⟩ ((bef _ _).2 ⟨rfl, by omega⟩)
      · apply le_of_eq; apply Finset.sum_eq_zero; intro j _
        rw [if_neg]; intro hj; exact hemp ⟨j, hj⟩

theorem answers_iff : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ (m l s : ℕ) (n : Fin m → ℕ), (∀ a, 2 ≤ n a) →
  ∀ (fits : (Fin s × Fin s → ℤ) → Prop), FitsChar l fits →
  ∀ (offset : Fin m → ℕ), (∀ a a', a < a' → offset a + n a ≤ offset a') →
  (∀ a, offset a + n a ≤ s) →
  ∀ (c : (a : Fin m) → Fin (n a)) (w : (a : Fin m) → Fin (n a) → ℤ),
  (fits (fun h =>
    ∑ a : Fin m, ∑ j : Fin (n a),
      let k := (j.val + n a - (c a).val) % n a
      if h.1.val = offset a + k ∧ h.2.val = offset a + (n a - 1 - k) then w a j else 0) ↔
    ∀ a, Adm2 l (c a) (w a))) := by
  intro m l s n hn fits hf off hoff hs c w
  obtain ⟨pos, e1, e2, gen⟩ := answers_gen n hn fits hf off hoff hs c w
  apply gen
  intro h
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro j _
  have g1 := e1 a j
  have g2 := e2 a j
  dsimp only
  by_cases e : pos ⟨a, j⟩ = h
  · rw [if_pos e, if_pos ⟨by rw [← e, g1], by rw [← e, g2]⟩]
  · rw [if_neg e, if_neg]
    rintro ⟨q1, q2⟩
    exact e (Prod.ext (Fin.ext (by rw [g1, q1])) (Fin.ext (by rw [g2, q2])))

end PEqualNP.Outside.L_lib_2682

namespace PEqualNP.Outside.L_lib_2682

open Finset

abbrev arc (s start len : ℕ) (c : Fin s) : Prop :=
  (c.val + s - start % s) % s < len

def ArcFeasible (s q t R : ℕ) : Prop :=
  ∃ (st ln : Fin q → ℕ), (∀ j, ln j ≤ R ∧ ln j < s) ∧
    ∀ x : Fin q → Bool,
      (Finset.univ.filter (fun c : Fin s =>
        ∀ j, (x j = true ↔ arc s (st j) (ln j) c))).card ≤ t

lemma cyc_sub_lt {s a b : ℕ} (ha : a < s) (hb : b < s) :
    (a + s - b) % s = if b ≤ a then a - b else a + s - b := by
  split_ifs with h
  · have : a + s - b = (a - b) + s := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

lemma cyc_add_lt {s a b : ℕ} (ha : a < s) (hb : b < s) :
    (a + b) % s = if a + b < s then a + b else a + b - s := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : a + b = (a + b - s) + s := by omega
    conv_lhs => rw [this]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

lemma cyc_add_sub {s a b : ℕ} (ha : a < s) (hb : b < s) :
    ((a + b) % s + s - b) % s = a := by
  rw [cyc_add_lt ha hb]
  split_ifs with h
  · have : a + b + s - b = a + s := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  · have : a + b - s + s - b = a := by omega
    rw [this, Nat.mod_eq_of_lt ha]

lemma cyc_sub_add {s a b : ℕ} (ha : a < s) (hb : b < s) :
    ((a + s - b) % s + b) % s = a := by
  rw [cyc_sub_lt ha hb]
  split_ifs with h
  · have : a - b + b = a := by omega
    rw [this, Nat.mod_eq_of_lt ha]
  · have : a + s - b + b = a + s := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

lemma cyc_shift_sub {s u a b : ℕ} (hu : u < s) (ha : a < s) (hb : b < s) :
    ((u + a) % s + s - (u + b) % s) % s = (a + s - b) % s := by
  have hs : 0 < s := by omega
  rw [cyc_sub_lt (Nat.mod_lt _ hs) (Nat.mod_lt _ hs), cyc_sub_lt ha hb,
      cyc_add_lt hu ha, cyc_add_lt hu hb]
  split_ifs <;> omega

lemma cyc_mul_sub {n t a b : ℕ} (ht : 0 < t) (ha : a < n) (hb : b < n) :
    (a * t + n * t - b * t) % (n * t) = ((a + n - b) % n) * t := by
  have hat : a * t < n * t := Nat.mul_lt_mul_of_pos_right ha ht
  have hbt : b * t < n * t := Nat.mul_lt_mul_of_pos_right hb ht
  rw [cyc_sub_lt hat hbt, cyc_sub_lt ha hb]
  by_cases hab : b ≤ a
  · have hbt_le : b * t ≤ a * t := Nat.mul_le_mul_right t hab
    rw [if_pos hbt_le, if_pos hab, Nat.sub_mul]
  · have hbt_gt : ¬ b * t ≤ a * t := fun h => hab (Nat.le_of_mul_le_mul_right h ht)
    rw [if_neg hbt_gt, if_neg hab, Nat.sub_mul, Nat.add_mul]

lemma cyc_pred_lt {s a : ℕ} (hs : 0 < s) (ha : a < s) :
    (a + s - 1) % s = if a = 0 then s - 1 else a - 1 := by
  split_ifs with h
  · rw [h, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  · have : a + s - 1 = (a - 1) + s := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

lemma cyc_succ_lt {s a : ℕ} (ha : a < s) :
    (a + 1) % s = if a + 1 < s then a + 1 else 0 := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : a + 1 = s := by omega
    rw [this, Nat.mod_self]

lemma cyc_sub_succ {s c b : ℕ} (hs : 0 < s) (hc : c < s) (hb : b < s) :
    (c + s - (b + 1) % s) % s = ((c + s - b) % s + s - 1) % s := by
  rw [cyc_succ_lt hb, cyc_sub_lt hc hb]
  split_ifs with h1 h2
  · rw [cyc_sub_lt hc h1]; split_ifs with h3
    · have : c - b + s - 1 = (c - (b + 1)) + s := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have hcb : c = b := by omega
      rw [hcb]; simp [Nat.mod_eq_of_lt (show s - 1 < s by omega)]
      have : b + s - (b + 1) = s - 1 := by omega
      exact this
  · rw [cyc_sub_lt hc h1]; split_ifs with h3
    · omega
    · have : c + s - b + s - 1 = (c + s - (b + 1)) + s := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hc]
    have hcb : c = b := by omega
    have hbe : b = s - 1 := by omega
    rw [hcb, Nat.sub_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega), hbe]
  · rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hc]
    have hbe : b = s - 1 := by omega
    have : c + s - b + s - 1 = c + s := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hc]

lemma cyc_sub_pred_step {s c a : ℕ} (hs : 0 < s) (hc : c < s) (ha : a < s) :
    ((c + s - (a + s - 1) % s) % s + s - 1) % s = (c + s - a) % s := by
  let b := (a + s - 1) % s
  have hb : b < s := Nat.mod_lt _ hs
  have hb_succ : (b + 1) % s = a := by
    dsimp only [b]; rw [cyc_pred_lt hs ha]
    split_ifs with h
    · rw [h, Nat.sub_add_cancel hs, Nat.mod_self]
    · rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt ha]
  have := cyc_sub_succ hs hc hb
  rw [hb_succ] at this
  exact this.symm

lemma cyc_dist_symm {s a b : ℕ} (ha : a < s) (hb : b < s) (hne : a ≠ b) :
    (a + s - b) % s + (b + s - a) % s = s := by
  rw [cyc_sub_lt ha hb, cyc_sub_lt hb ha]
  split_ifs <;> omega

lemma cyc_dist_pos {s a b : ℕ} (ha : a < s) (hb : b < s) (hne : a ≠ b) :
    0 < (a + s - b) % s := by
  rw [cyc_sub_lt ha hb]
  split_ifs <;> omega

lemma adm2_pair_iff {s l : ℕ} (hl : 2 ≤ l) (a b c : Fin s) (hab : a ≠ b) :
    PEqualNP.Outside.L_lib_2682.Adm2 l c
      (fun j : Fin s => if j = a then (-1 : ℤ) else if j = b then 1 else 0) ↔
    0 < (c.val + s - b.val) % s ∧ (c.val + s - b.val) % s ≤ (a.val + s - b.val) % s := by
  let u : Fin s → ℤ := fun j => if j = a then (-1 : ℤ) else if j = b then 1 else 0
  have hHs : ∀ x : ℕ, PEqualNP.Outside.L_lib_2682.Hs u x =
      (if b.val < x then (1 : ℤ) else 0) - (if a.val < x then (1 : ℤ) else 0) := by
    intro x
    unfold PEqualNP.Outside.L_lib_2682.Hs
    have hsum : ∑ j : Fin s, (if j.val < x then u j else 0) =
        (if a.val < x then u a else 0) + (if b.val < x then u b else 0) := by
      have hsub : ({a, b} : Finset (Fin s)) ⊆ Finset.univ := subset_univ _
      rw [← sum_subset hsub]
      · rw [sum_pair hab]
      · intro j _ hj
        simp only [mem_insert, mem_singleton, not_or] at hj
        simp [u, hj.1, hj.2]
    rw [hsum]
    simp only [u, ↓reduceIte, hab.symm]
    split_ifs <;> ring
  have hfull : PEqualNP.Outside.L_lib_2682.Hs u s = 0 := by
    rw [hHs s, if_pos b.isLt, if_pos a.isLt]; ring
  have hbound : ∀ j : Fin s, 3 * (u j).natAbs ≤ 2 * l := by
    intro j; dsimp only [u]; split_ifs <;> omega
  change PEqualNP.Outside.L_lib_2682.Adm2 l c u ↔ _
  unfold PEqualNP.Outside.L_lib_2682.Adm2
  simp only [hfull, hbound, implies_true, true_and]
  have hne_val : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  rw [cyc_sub_lt hc hb, cyc_sub_lt ha hb]
  rcases lt_or_gt_of_ne hne_val with hlt | hgt
  · have hmax : (∀ x ≤ s, PEqualNP.Outside.L_lib_2682.Hs u x ≤ PEqualNP.Outside.L_lib_2682.Hs u c.val) ↔
        c.val ≤ a.val ∨ b.val < c.val := by
      constructor
      · intro hall
        have h0 := hall 0 (Nat.zero_le s)
        rw [hHs 0, hHs c.val] at h0
        simp only [Nat.not_lt_zero, ↓reduceIte, sub_self] at h0
        split_ifs at h0 <;> omega
      · intro hcv x _
        rw [hHs x, hHs c.val]
        rcases hcv with hca | hbc <;> split_ifs <;> omega
    rw [hmax]; split_ifs <;> constructor
    · intro h; rcases h with h | h <;> exact ⟨by omega, by omega⟩
    · rintro ⟨h1, h2⟩; by_cases hca : c.val ≤ a.val; exact Or.inl hca; exact Or.inr (by omega)
    · intro h; rcases h with h | h <;> exact ⟨by omega, by omega⟩
    · rintro ⟨h1, h2⟩; by_cases hca : c.val ≤ a.val; exact Or.inl hca; exact Or.inr (by omega)
    · intro h; rcases h with h | h <;> exact ⟨by omega, by omega⟩
    · rintro ⟨h1, h2⟩; by_cases hca : c.val ≤ a.val; exact Or.inl hca; exact Or.inr (by omega)
    · intro h; rcases h with h | h <;> exact ⟨by omega, by omega⟩
    · rintro ⟨h1, h2⟩; by_cases hca : c.val ≤ a.val; exact Or.inl hca; exact Or.inr (by omega)
  · have hmax : (∀ x ≤ s, PEqualNP.Outside.L_lib_2682.Hs u x ≤ PEqualNP.Outside.L_lib_2682.Hs u c.val) ↔
        b.val < c.val ∧ c.val ≤ a.val := by
      constructor
      · intro hall
        have ha' := hall a.val (le_of_lt a.isLt)
        rw [hHs a.val, hHs c.val, if_pos hgt, if_neg (lt_irrefl a.val)] at ha'
        split_ifs at ha' <;> omega
      · rintro ⟨hbc, hca⟩ x _
        rw [hHs x, hHs c.val]
        split_ifs <;> omega
    rw [hmax]; split_ifs <;> constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩

lemma hit_iff_arc_pos {s : ℕ} (hs : 0 < s) (a b c : Fin s) (hab : a ≠ b) :
    (0 < (c.val + s - b.val) % s ∧ (c.val + s - b.val) % s ≤ (a.val + s - b.val) % s) ↔
    arc s ((b.val + 1) % s) ((a.val + s - b.val) % s) c := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  unfold arc
  rw [Nat.mod_mod, cyc_sub_succ hs hc hb]
  have hlt1 : (c.val + s - b.val) % s < s := Nat.mod_lt _ hs
  have hlt2 : (a.val + s - b.val) % s < s := Nat.mod_lt _ hs
  rw [cyc_pred_lt hs hlt1]
  split_ifs <;> omega

lemma hit_complement {s : ℕ} (hs : 0 < s) (a b c : Fin s) (hab : a ≠ b) :
    (0 < (c.val + s - b.val) % s ∧ (c.val + s - b.val) % s ≤ (a.val + s - b.val) % s) ↔
    ¬ (0 < (c.val + s - a.val) % s ∧ (c.val + s - a.val) % s ≤ (b.val + s - a.val) % s) := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
  rw [cyc_sub_lt hc hb, cyc_sub_lt ha hb, cyc_sub_lt hc ha, cyc_sub_lt hb ha]
  split_ifs <;> omega

lemma arc_card {s st ln : ℕ} (hs : 0 < s) (hln : ln ≤ s) :
    (Finset.univ.filter (fun c : Fin s => arc s st ln c)).card = ln := by
  let st0 := st % s
  have hst0 : st0 < s := Nat.mod_lt _ hs
  let f : Fin ln ↪ Fin s :=
    ⟨fun m => ⟨(st0 + m.val) % s, Nat.mod_lt _ hs⟩,
     fun m₁ m₂ heq => by
       have hv : (st0 + m₁.val) % s = (st0 + m₂.val) % s := congrArg Fin.val heq
       have h1 := cyc_add_sub (lt_of_lt_of_le m₁.isLt hln) hst0
       have h2 := cyc_add_sub (lt_of_lt_of_le m₂.isLt hln) hst0
       rw [Nat.add_comm st0 m₁.val, Nat.add_comm st0 m₂.val] at hv
       rw [hv] at h1
       exact Fin.ext (by omega)⟩
  have himg : Finset.univ.map f = Finset.univ.filter (fun c : Fin s => arc s st ln c) := by
    ext c
    simp only [mem_map, mem_univ, true_and, mem_filter, arc]
    constructor
    · rintro ⟨m, rfl⟩
      change ((st0 + m.val) % s + s - st0) % s < ln
      rw [Nat.add_comm st0 m.val, cyc_add_sub (lt_of_lt_of_le m.isLt hln) hst0]
      exact m.isLt
    · intro hc
      refine ⟨⟨(c.val + s - st0) % s, hc⟩, ?_⟩
      ext
      change (st0 + (c.val + s - st0) % s) % s = c.val
      rw [Nat.add_comm, cyc_sub_add c.isLt hst0]
  rw [← himg, card_map, card_univ, Fintype.card_fin]

theorem arc_short_ub {s q t R : ℕ} (hs : 2 ≤ s) (hq : 0 < q) (ht : 0 < t) (hR : R ≤ 2 * t)
    (hfeas : ArcFeasible s q t R) :
    s ≤ t + q * min R t + (q / 2) * (R - t) := by
  classical
  rcases hfeas with ⟨st, ln, hln, hfib⟩
  let A : Fin q → Finset (Fin s) := fun j => Finset.univ.filter (fun c => arc s (st j) (ln j) c)
  have hA_card : ∀ j, (A j).card ≤ R := by
    intro j
    rw [arc_card (by omega) (le_of_lt (hln j).2)]
    exact (hln j).1
  let word : Fin s → Fin q → Bool := fun c j => decide (arc s (st j) (ln j) c)
  have hword_card : ∀ x : Fin q → Bool, (Finset.univ.filter (fun c : Fin s => word c = x)).card ≤ t := by
    intro x
    have heq : Finset.univ.filter (fun c : Fin s => word c = x) =
        Finset.univ.filter (fun c : Fin s => ∀ j, x j = true ↔ arc s (st j) (ln j) c) := by
      ext c; simp only [mem_filter, mem_univ, true_and, word, funext_iff]
      constructor
      · intro h j; rw [← h j]; simp
      · intro h j
        have hj := h j
        cases hx : x j <;> rw [hx] at hj <;> simp_all
    rw [heq]; exact hfib x
  let S0 : Finset (Fin s) := Finset.univ.filter (fun c => ∀ j, c ∉ A j)
  let priv : Fin q → Finset (Fin s) := fun j => Finset.univ.filter (fun c => c ∈ A j ∧ ∀ i ≠ j, c ∉ A i)
  let S1 : Finset (Fin s) := Finset.univ.biUnion priv
  let S2 : Finset (Fin s) := Finset.univ.filter (fun c => 2 ≤ (Finset.univ.filter (fun j => c ∈ A j)).card)
  have hS0_le : S0.card ≤ t := by
    have hsub : S0 ⊆ Finset.univ.filter (fun c => word c = fun _ => false) := by
      intro c hc; simp only [S0, A, mem_filter, mem_univ, true_and] at hc ⊢
      ext j; simp [word, hc j]
    exact le_trans (card_le_card hsub) (hword_card _)
  have hpriv_le : ∀ j, (priv j).card ≤ t := by
    intro j
    have hsub : priv j ⊆ Finset.univ.filter (fun c => word c = fun i => decide (i = j)) := by
      intro c hc; simp only [priv, A, mem_filter, mem_univ, true_and] at hc ⊢
      ext i
      by_cases hij : i = j
      · subst hij; simp [word, hc.1]
      · simp [word, hij, hc.2 i hij]
    exact le_trans (card_le_card hsub) (hword_card _)
  have hpriv_disj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin q)) : Set (Fin q)) priv := by
    intro j₁ _ j₂ _ hne
    change Disjoint (priv j₁) (priv j₂)
    rw [disjoint_left]; intro c h1 h2
    simp only [priv, mem_filter, mem_univ, true_and] at h1 h2
    exact h1.2 j₂ hne.symm h2.1
  have hS1_card : S1.card = ∑ j : Fin q, (priv j).card := card_biUnion hpriv_disj
  have hpart : S0.card + S1.card + S2.card = s := by
    have hu : Finset.univ = S0 ∪ S1 ∪ S2 := by
      ext c; simp only [mem_univ, true_iff, mem_union]
      let k := (Finset.univ.filter (fun j => c ∈ A j)).card
      have hk : k = 0 ∨ k = 1 ∨ 2 ≤ k := by omega
      rcases hk with h0 | h1 | h2
      · left; left
        rw [card_eq_zero, filter_eq_empty_iff] at h0
        exact mem_filter.mpr ⟨mem_univ c, fun j => h0 (mem_univ j)⟩
      · left; right
        rcases card_eq_one.mp h1 with ⟨j, hj⟩
        refine mem_biUnion.mpr ⟨j, mem_univ j, mem_filter.mpr ⟨mem_univ c, ?_, ?_⟩⟩
        · have : j ∈ Finset.univ.filter (fun i => c ∈ A i) := hj ▸ mem_singleton_self j
          exact (mem_filter.mp this).2
        · intro i hij hiA
          have : i ∈ Finset.univ.filter (fun i => c ∈ A i) := mem_filter.mpr ⟨mem_univ i, hiA⟩
          rw [hj, mem_singleton] at this
          exact hij this
      · right; exact mem_filter.mpr ⟨mem_univ c, h2⟩
    have hd01 : Disjoint S0 S1 := by
      rw [disjoint_left]; intro c h0 h1
      simp only [S0, S1, priv, mem_filter, mem_biUnion, mem_univ, true_and] at h0 h1
      rcases h1 with ⟨j, hj, _⟩; exact h0 j hj
    have hd012 : Disjoint (S0 ∪ S1) S2 := by
      rw [disjoint_left]; intro c h01 h2
      simp only [S2, mem_filter, mem_univ, true_and] at h2
      rcases mem_union.mp h01 with h0 | h1
      · simp only [S0, mem_filter, mem_univ, true_and] at h0
        have : (Finset.univ.filter (fun j => c ∈ A j)) = ∅ :=
          filter_eq_empty_iff.mpr (fun j _ => h0 j)
        rw [this, card_empty] at h2; omega
      · simp only [S1, priv, mem_biUnion, mem_filter, mem_univ, true_and] at h1
        rcases h1 with ⟨j, hj, hnot⟩
        have : Finset.univ.filter (fun i => c ∈ A i) = {j} := by
          ext i; simp only [mem_filter, mem_univ, true_and, mem_singleton]
          constructor
          · intro hi; by_contra hne; exact hnot i hne hi
          · rintro rfl; exact hj
        rw [this, card_singleton] at h2; omega
    have := congrArg Finset.card hu
    rw [card_univ, Fintype.card_fin, card_union_of_disjoint hd012, card_union_of_disjoint hd01] at this
    omega
  have hdouble : S1.card + 2 * S2.card ≤ q * R := by
    have hsum_deg : ∑ c : Fin s, (Finset.univ.filter (fun j => c ∈ A j)).card = ∑ j : Fin q, (A j).card := by
      simp_rw [card_filter]
      rw [sum_comm]
      apply sum_congr rfl; intro j _
      rw [← card_filter]; congr 1; ext c; simp
    have hdeg_ge : S1.card + 2 * S2.card ≤ ∑ c : Fin s, (Finset.univ.filter (fun j => c ∈ A j)).card := by
      have hd12 : Disjoint S1 S2 := by
        rw [disjoint_left]; intro c h1 h2
        simp only [S1, priv, mem_biUnion, mem_filter, mem_univ, true_and] at h1
        simp only [S2, mem_filter, mem_univ, true_and] at h2
        rcases h1 with ⟨j, hj, hnot⟩
        have : Finset.univ.filter (fun i => c ∈ A i) = {j} := by
          ext i; simp only [mem_filter, mem_univ, true_and, mem_singleton]
          exact ⟨fun hi => by by_contra hne; exact hnot i hne hi, fun h => h ▸ hj⟩
        rw [this, card_singleton] at h2; omega
      have h1 : S1.card ≤ ∑ c ∈ S1, (Finset.univ.filter (fun j => c ∈ A j)).card := by
        calc S1.card = ∑ _c ∈ S1, 1 := by simp
          _ ≤ ∑ c ∈ S1, (Finset.univ.filter (fun j => c ∈ A j)).card := by
              apply sum_le_sum; intro c hc
              simp only [S1, priv, mem_biUnion, mem_filter, mem_univ, true_and] at hc
              rcases hc with ⟨j, hj, _⟩
              exact card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩
      have h2 : 2 * S2.card ≤ ∑ c ∈ S2, (Finset.univ.filter (fun j => c ∈ A j)).card := by
        calc 2 * S2.card = ∑ _c ∈ S2, 2 := by simp [Nat.mul_comm]
          _ ≤ ∑ c ∈ S2, (Finset.univ.filter (fun j => c ∈ A j)).card := by
              apply sum_le_sum; intro c hc
              exact (mem_filter.mp hc).2
      calc S1.card + 2 * S2.card
          ≤ ∑ c ∈ S1, (Finset.univ.filter (fun j => c ∈ A j)).card +
            ∑ c ∈ S2, (Finset.univ.filter (fun j => c ∈ A j)).card := Nat.add_le_add h1 h2
        _ = ∑ c ∈ S1 ∪ S2, (Finset.univ.filter (fun j => c ∈ A j)).card := (sum_union hd12).symm
        _ ≤ ∑ c : Fin s, (Finset.univ.filter (fun j => c ∈ A j)).card := sum_le_sum_of_subset (subset_univ _)
    have hRsum : ∑ j : Fin q, (A j).card ≤ q * R := by
      calc ∑ j : Fin q, (A j).card ≤ ∑ _j : Fin q, R := sum_le_sum (fun j _ => hA_card j)
        _ = q * R := by simp
    omega
  by_cases hRt : R ≤ t
  · have hmin : min R t = R := min_eq_left hRt
    have hsub0 : R - t = 0 := Nat.sub_eq_zero_of_le hRt
    rw [hmin, hsub0, Nat.mul_zero, Nat.add_zero]
    omega
  · have htR : t < R := Nat.lt_of_not_ge hRt
    have hmin : min R t = t := min_eq_right (le_of_lt htR)
    rw [hmin]
    have hS1_le : S1.card ≤ q * t := by
      rw [hS1_card]
      calc ∑ j : Fin q, (priv j).card ≤ ∑ _j : Fin q, t := sum_le_sum (fun j _ => hpriv_le j)
        _ = q * t := by simp
    by_cases hS0_empty : S0 = ∅
    · have h0 : S0.card = 0 := by rw [hS0_empty, card_empty]
      have hqdiv : q ≤ 2 * (q / 2) + 1 := by omega
      have h1 : 2 * (S1.card + S2.card) ≤ q * t + q * R := by omega
      have h2 : q * R = q * t + q * (R - t) := by
        rw [← Nat.mul_add, Nat.add_sub_of_le (le_of_lt htR)]
      have h3 : q * (R - t) ≤ (2 * (q / 2) + 1) * (R - t) := Nat.mul_le_mul_right _ hqdiv
      have h4 : (2 * (q / 2) + 1) * (R - t) = 2 * ((q / 2) * (R - t)) + (R - t) := by ring
      omega
    · by_cases hex_empty : ∃ j : Fin q, priv j = ∅
      · rcases hex_empty with ⟨j0, hj0⟩
        have hS1_le' : S1.card ≤ (q - 1) * t := by
          rw [hS1_card, ← add_sum_erase _ _ (mem_univ j0), hj0, card_empty, zero_add]
          calc ∑ j ∈ Finset.univ.erase j0, (priv j).card
              ≤ ∑ _j ∈ Finset.univ.erase j0, t := sum_le_sum (fun j _ => hpriv_le j)
            _ = (q - 1) * t := by simp [card_erase_of_mem]
        have hqdiv : q ≤ 2 * (q / 2) + 1 := by omega
        have h1 : 2 * (S1.card + S2.card) ≤ (q - 1) * t + q * R := by omega
        have h2 : q * R = q * t + q * (R - t) := by
          rw [← Nat.mul_add, Nat.add_sub_of_le (le_of_lt htR)]
        have h3 : q * (R - t) ≤ (2 * (q / 2) + 1) * (R - t) := Nat.mul_le_mul_right _ hqdiv
        have h4 : (2 * (q / 2) + 1) * (R - t) = 2 * ((q / 2) * (R - t)) + (R - t) := by ring
        have hqt : (q - 1) * t + t = q * t := by
          rw [← Nat.add_one_mul, show q - 1 + 1 = q by omega]
        omega
      · have hex_p : ∀ j : Fin q, (priv j).Nonempty := by
          intro j; exact nonempty_iff_ne_empty.mpr (fun h => hex_empty ⟨j, h⟩)
        rcases nonempty_iff_ne_empty.mpr hS0_empty with ⟨u, huS0⟩
        have hu_out : ∀ j, ¬ arc s (st j) (ln j) u := by
          intro j; have := (mem_filter.mp huS0).2 j
          simp only [A, mem_filter, mem_univ, true_and] at this; exact this
        let pos : Fin s → ℕ := fun c => (c.val + s - u.val) % s
        have hpos_inj : Function.Injective pos := by
          intro c₁ c₂ heq
          have h1 := cyc_sub_add c₁.isLt u.isLt
          have h2 := cyc_sub_add c₂.isLt u.isLt
          dsimp only [pos] at heq; rw [heq] at h1
          exact Fin.ext (by omega)
        have hA_convex : ∀ (j : Fin q) (x y z : Fin s),
            x ∈ A j → z ∈ A j → pos x ≤ pos y → pos y ≤ pos z → y ∈ A j := by
          intro j x y z hxA hzA hxy hyz
          simp only [A, mem_filter, mem_univ, true_and, arc] at hxA hzA ⊢
          have hu_not : ¬ (u.val + s - st j % s) % s < ln j := hu_out j
          let st0 := st j % s
          have hst0 : st0 < s := Nat.mod_lt _ (by omega)
          let d0 := (st0 + s - u.val) % s
          have hd0 : d0 < s := Nat.mod_lt _ (by omega)
          have hshift : ∀ c : Fin s, (c.val + s - st0) % s = (pos c + s - d0) % s := by
            intro c
            have hc_eq : c.val = (u.val + pos c) % s := by
              rw [Nat.add_comm]; exact (cyc_sub_add c.isLt u.isLt).symm
            have hst_eq : st0 = (u.val + d0) % s := by
              rw [Nat.add_comm]; exact (cyc_sub_add hst0 u.isLt).symm
            conv_lhs => rw [hc_eq, hst_eq]
            exact cyc_shift_sub u.isLt (Nat.mod_lt _ (by omega)) hd0
          have hu_pos : pos u = 0 := by simp [pos]
          have hln_lt : ln j < s := (hln j).2
          have hpx : pos x < s := Nat.mod_lt _ (by omega)
          have hpy : pos y < s := Nat.mod_lt _ (by omega)
          have hpz : pos z < s := Nat.mod_lt _ (by omega)
          change (x.val + s - st0) % s < ln j at hxA
          change (z.val + s - st0) % s < ln j at hzA
          change (y.val + s - st0) % s < ln j
          change ¬ (u.val + s - st0) % s < ln j at hu_not
          rw [hshift u, hu_pos, cyc_sub_lt (by omega) hd0] at hu_not
          rw [hshift x, cyc_sub_lt hpx hd0] at hxA
          rw [hshift z, cyc_sub_lt hpz hd0] at hzA
          rw [hshift y, cyc_sub_lt hpy hd0]
          split_ifs at hu_not hxA hzA ⊢ <;> omega
        let p : Fin q → Fin s := fun j => Classical.choose (hex_p j)
        have hp_mem : ∀ j, p j ∈ priv j := fun j => Classical.choose_spec (hex_p j)
        have hp_pos_inj : Function.Injective (fun j => pos (p j)) := by
          intro j₁ j₂ heq
          have hp_eq : p j₁ = p j₂ := hpos_inj heq
          by_contra hne
          have h1 := (mem_filter.mp (hp_mem j₁)).2
          have h2 := (mem_filter.mp (hp_mem j₂)).2
          rw [← hp_eq] at h2
          exact h1.2 j₂ (Ne.symm hne) h2.1
        let vals : Finset ℕ := Finset.univ.image (fun j => pos (p j))
        have hvals_card : vals.card = q := by
          rw [card_image_of_injective _ hp_pos_inj, card_univ, Fintype.card_fin]
        let emb : Fin q ↪o ℕ := vals.orderEmbOfFin hvals_card
        have hemb_mem : ∀ k : Fin q, ∃ j : Fin q, pos (p j) = emb k := by
          intro k
          have hm : emb k ∈ vals := orderEmbOfFin_mem vals hvals_card k
          exact mem_image.mp hm |>.imp (fun j hj => hj.2)
        let perm : Fin q → Fin q := fun k => Classical.choose (hemb_mem k)
        have hperm_pos : ∀ k : Fin q, pos (p (perm k)) = emb k := fun k => Classical.choose_spec (hemb_mem k)
        have hperm_inj : Function.Injective perm := by
          intro k₁ k₂ heq
          have : emb k₁ = emb k₂ := by rw [← hperm_pos k₁, ← hperm_pos k₂, heq]
          exact emb.injective this
        have hperm_bij : Function.Bijective perm := Finite.injective_iff_bijective.mp hperm_inj
        have hnonadj : ∀ (a b : Fin q), a.val + 2 ≤ b.val → Disjoint (A (perm a)) (A (perm b)) := by
          intro a b hab
          have hb_lt := b.isLt
          rw [disjoint_left]
          intro c hca hcb
          let mid : Fin q := ⟨a.val + 1, by omega⟩
          have hlt1 : emb a < emb mid := emb.strictMono (show a < mid from Nat.lt_succ_self a.val)
          have hlt2 : emb mid < emb b := emb.strictMono (show mid < b by change a.val + 1 < b.val; omega)
          rw [← hperm_pos a, ← hperm_pos mid] at hlt1
          rw [← hperm_pos mid, ← hperm_pos b] at hlt2
          have hpa : p (perm a) ∈ A (perm a) := (mem_filter.mp (hp_mem (perm a))).2.1
          have hpb : p (perm b) ∈ A (perm b) := (mem_filter.mp (hp_mem (perm b))).2.1
          have hpmid_priv := (mem_filter.mp (hp_mem (perm mid))).2.2
          by_cases hle : pos (p (perm mid)) ≤ pos c
          · have hmem : p (perm mid) ∈ A (perm a) := hA_convex (perm a) (p (perm a)) (p (perm mid)) c hpa hca (le_of_lt hlt1) hle
            have hne : perm a ≠ perm mid := fun h => by
              have := congrArg Fin.val (hperm_inj h)
              change a.val = a.val + 1 at this; omega
            exact hpmid_priv (perm a) hne hmem
          · have hmem : p (perm mid) ∈ A (perm b) := hA_convex (perm b) c (p (perm mid)) (p (perm b)) hcb hpb (by omega) (le_of_lt hlt2)
            have hne : perm b ≠ perm mid := fun h => by
              have := congrArg Fin.val (hperm_inj h)
              change b.val = a.val + 1 at this; omega
            exact hpmid_priv (perm b) hne hmem
        let oddIdx : Finset (Fin q) := Finset.univ.filter (fun k : Fin q => k.val % 2 = 1)
        let evenIdx : Finset (Fin q) := Finset.univ.filter (fun k : Fin q => k.val % 2 = 0)
        have hodd_card : oddIdx.card = q / 2 := by
          let f : Fin (q / 2) ↪ Fin q :=
            ⟨fun m => ⟨2 * m.val + 1, by omega⟩,
             fun m₁ m₂ h => Fin.ext (by simp [Fin.mk.injEq] at h; omega)⟩
          have himg : Finset.univ.map f = oddIdx := by
            ext k; simp only [mem_map, mem_univ, true_and, oddIdx, mem_filter]
            constructor
            · rintro ⟨m, rfl⟩; change (2 * m.val + 1) % 2 = 1; omega
            · intro hk; refine ⟨⟨k.val / 2, by omega⟩, ?_⟩
              ext; change 2 * (k.val / 2) + 1 = k.val; omega
          rw [← himg, card_map, card_univ, Fintype.card_fin]
        have heven_card : evenIdx.card = q - q / 2 := by
          have hdisj : Disjoint oddIdx evenIdx := by
            rw [disjoint_left]; intro k h1 h2
            simp only [oddIdx, evenIdx, mem_filter, mem_univ, true_and] at h1 h2; omega
          have hunion : oddIdx ∪ evenIdx = Finset.univ := by
            ext k; simp only [oddIdx, evenIdx, mem_union, mem_filter, mem_univ, true_and, iff_true]; omega
          have := congrArg Finset.card hunion
          rw [card_union_of_disjoint hdisj, card_univ, Fintype.card_fin, hodd_card] at this
          omega
        have hS2_sub : S2 ⊆ oddIdx.biUnion (fun k => A (perm k) \ priv (perm k)) := by
          intro c hc
          have hcard2 := (mem_filter.mp hc).2
          have h1 : 1 < (Finset.univ.filter (fun j => c ∈ A j)).card := by omega
          rcases one_lt_card.mp h1 with ⟨j₁, hj₁, j₂, hj₂, hjne⟩
          have hA1 : c ∈ A j₁ := (mem_filter.mp hj₁).2
          have hA2 : c ∈ A j₂ := (mem_filter.mp hj₂).2
          rcases hperm_bij.2 j₁ with ⟨k₁, rfl⟩
          rcases hperm_bij.2 j₂ with ⟨k₂, rfl⟩
          have hkne : k₁.val ≠ k₂.val := fun h => hjne (congrArg perm (Fin.ext h))
          have hadj : k₁.val + 1 = k₂.val ∨ k₂.val + 1 = k₁.val := by
            rcases lt_or_gt_of_ne hkne with hlt | hgt
            · by_contra hnot
              exact disjoint_left.mp (hnonadj k₁ k₂ (by omega)) hA1 hA2
            · by_contra hnot
              exact disjoint_left.mp (hnonadj k₂ k₁ (by omega)) hA2 hA1
          have hc_not_priv : ∀ k, c ∉ priv (perm k) := by
            intro k hcp
            have hp := (mem_filter.mp hcp).2
            by_cases h1 : perm k = perm k₁
            · exact hp.2 (perm k₂) (h1 ▸ hjne.symm) hA2
            · exact hp.2 (perm k₁) (Ne.symm h1) hA1
          by_cases hk1_odd : k₁.val % 2 = 1
          · exact mem_biUnion.mpr ⟨k₁, mem_filter.mpr ⟨mem_univ _, hk1_odd⟩, mem_sdiff.mpr ⟨hA1, hc_not_priv k₁⟩⟩
          · have hk2_odd : k₂.val % 2 = 1 := by omega
            exact mem_biUnion.mpr ⟨k₂, mem_filter.mpr ⟨mem_univ _, hk2_odd⟩, mem_sdiff.mpr ⟨hA2, hc_not_priv k₂⟩⟩
        have hS2_le : S2.card ≤ ∑ k ∈ oddIdx, ((A (perm k)).card - (priv (perm k)).card) := by
          calc S2.card
              ≤ (oddIdx.biUnion (fun k => A (perm k) \ priv (perm k))).card := card_le_card hS2_sub
            _ ≤ ∑ k ∈ oddIdx, (A (perm k) \ priv (perm k)).card := card_biUnion_le
            _ = ∑ k ∈ oddIdx, ((A (perm k)).card - (priv (perm k)).card) := by
                apply sum_congr rfl; intro k _
                apply card_sdiff_of_subset
                intro c hc; exact (mem_filter.mp hc).2.1
        have hS1_perm : S1.card = ∑ k ∈ evenIdx, (priv (perm k)).card + ∑ k ∈ oddIdx, (priv (perm k)).card := by
          rw [hS1_card]
          have hbij_sum : ∑ j : Fin q, (priv j).card = ∑ k : Fin q, (priv (perm k)).card :=
            (Fintype.sum_bijective perm hperm_bij _ _ (fun _ => rfl)).symm
          rw [hbij_sum]
          have hdisj : Disjoint evenIdx oddIdx := by
            rw [disjoint_left]; intro k h1 h2
            simp only [oddIdx, evenIdx, mem_filter, mem_univ, true_and] at h1 h2; omega
          have hunion : evenIdx ∪ oddIdx = Finset.univ := by
            ext k; simp only [oddIdx, evenIdx, mem_union, mem_filter, mem_univ, true_and, iff_true]; omega
          rw [← hunion, sum_union hdisj]
        have hcomb : S1.card + S2.card ≤ ∑ k ∈ evenIdx, (priv (perm k)).card + ∑ k ∈ oddIdx, (A (perm k)).card := by
          have hadd : ∑ k ∈ oddIdx, (priv (perm k)).card + ∑ k ∈ oddIdx, ((A (perm k)).card - (priv (perm k)).card) =
              ∑ k ∈ oddIdx, (A (perm k)).card := by
            rw [← sum_add_distrib]
            apply sum_congr rfl; intro k _
            have hsub : priv (perm k) ⊆ A (perm k) := fun c hc => (mem_filter.mp hc).2.1
            exact Nat.add_sub_of_le (card_le_card hsub)
          omega
        have heven_le : ∑ k ∈ evenIdx, (priv (perm k)).card ≤ (q - q / 2) * t := by
          calc ∑ k ∈ evenIdx, (priv (perm k)).card
              ≤ ∑ _k ∈ evenIdx, t := sum_le_sum (fun k _ => hpriv_le (perm k))
            _ = (q - q / 2) * t := by simp [heven_card]
        have hodd_le : ∑ k ∈ oddIdx, (A (perm k)).card ≤ (q / 2) * R := by
          calc ∑ k ∈ oddIdx, (A (perm k)).card
              ≤ ∑ _k ∈ oddIdx, R := sum_le_sum (fun k _ => hA_card (perm k))
            _ = (q / 2) * R := by simp [hodd_card]
        have harith : (q - q / 2) * t + (q / 2) * R = q * t + (q / 2) * (R - t) := by
          have h1 : (q / 2) * R = (q / 2) * t + (q / 2) * (R - t) := by
            rw [← Nat.mul_add, Nat.add_sub_of_le (le_of_lt htR)]
          have h2 : (q - q / 2) * t + (q / 2) * t = q * t := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.div_le_self q 2)]
          omega
        omega

theorem arc_general_ub_and_tight {s q t R : ℕ} (hs : 2 ≤ s) (hq : 0 < q) (ht : 0 < t)
    (hfeas : ArcFeasible s q t R) :
    s ≤ 2 * q * t ∧ (s = 2 * q * t → (min 3 q) * t ≤ R) := by
  classical
  rcases hfeas with ⟨st, ln, hln, hfib⟩
  let word : Fin s → Fin q → Bool := fun c j => decide (arc s (st j) (ln j) c)
  have hword_card : ∀ x : Fin q → Bool, (Finset.univ.filter (fun c : Fin s => word c = x)).card ≤ t := by
    intro x
    have heq : Finset.univ.filter (fun c : Fin s => word c = x) =
        Finset.univ.filter (fun c : Fin s => ∀ j, x j = true ↔ arc s (st j) (ln j) c) := by
      ext c; simp only [mem_filter, mem_univ, true_and, word, funext_iff]
      constructor
      · intro h j; rw [← h j]; simp
      · intro h j
        have hj := h j
        cases hx : x j <;> rw [hx] at hj <;> simp_all
    rw [heq]; exact hfib x
  let nxt : Fin s → Fin s := fun c => ⟨(c.val + 1) % s, Nat.mod_lt _ (by omega)⟩
  let jumps : Finset (Fin s) := Finset.univ.filter (fun c => word c ≠ word (nxt c))
  let jset : Fin q → Finset (Fin s) := fun j =>
    if ln j = 0 then ∅ else
      {⟨(st j % s + ln j - 1) % s, Nat.mod_lt _ (by omega)⟩,
       ⟨(st j % s + s - 1) % s, Nat.mod_lt _ (by omega)⟩}
  have hjumps_sub : jumps ⊆ Finset.univ.biUnion jset := by
    intro c hc
    have hne := (mem_filter.mp hc).2
    have hex : ∃ j, word c j ≠ word (nxt c) j := by
      by_contra h; push Not at h; exact hne (funext h)
    rcases hex with ⟨j, hj⟩
    refine mem_biUnion.mpr ⟨j, mem_univ j, ?_⟩
    by_cases h0 : ln j = 0
    · exfalso; apply hj; simp [word, arc, h0]
    · simp only [jset, if_neg h0, mem_insert, mem_singleton]
      have hj_iff : ¬ (arc s (st j) (ln j) c ↔ arc s (st j) (ln j) (nxt c)) := by
        intro hiff; apply hj; dsimp only [word]; simp [hiff]
      let st0 := st j % s
      have hst0 : st0 < s := Nat.mod_lt _ (by omega)
      let pos := (c.val + s - st0) % s
      have hpos_lt : pos < s := Nat.mod_lt _ (by omega)
      have hnxt_pos : ((c.val + 1) % s + s - st0) % s = (pos + 1) % s := by
        have hc_eq : c.val = (pos + st0) % s := (cyc_sub_add c.isLt hst0).symm
        have h1 : (c.val + 1) % s = ((pos + 1) % s + st0) % s := by
          conv_lhs => rw [hc_eq]
          rw [Nat.mod_add_mod, show pos + st0 + 1 = (pos + 1) + st0 by omega, Nat.mod_add_mod]
        rw [h1, cyc_add_sub (Nat.mod_lt _ (by omega)) hst0]
      have hln_lt : ln j < s := (hln j).2
      have hcases : pos = ln j - 1 ∨ pos = s - 1 := by
        by_cases hlast : pos + 1 = s
        · right; omega
        · have hmod1 : (pos + 1) % s = pos + 1 := Nat.mod_eq_of_lt (by omega)
          have h1 : arc s (st j) (ln j) c ↔ pos < ln j := Iff.rfl
          have h2 : arc s (st j) (ln j) (nxt c) ↔ pos + 1 < ln j := by
            change ((c.val + 1) % s + s - st0) % s < ln j ↔ pos + 1 < ln j
            rw [hnxt_pos, hmod1]
          rw [h1, h2] at hj_iff
          by_cases hp : pos < ln j
          · by_cases hp1 : pos + 1 < ln j
            · exfalso; exact hj_iff ⟨fun _ => hp1, fun _ => hp⟩
            · left; omega
          · exfalso; exact hj_iff ⟨fun h => absurd h hp, fun h => by omega⟩
      rcases hcases with h1 | h2
      · left; ext
        have := cyc_sub_add c.isLt hst0
        change c.val = (st0 + ln j - 1) % s
        rw [← this]; change (pos + st0) % s = (st0 + ln j - 1) % s
        rw [h1]; congr 1; omega
      · right; ext
        have := cyc_sub_add c.isLt hst0
        change c.val = (st0 + s - 1) % s
        rw [← this]; change (pos + st0) % s = (st0 + s - 1) % s
        rw [h2]; congr 1; omega
  have hcard_jset : ∀ j, (jset j).card ≤ 2 := by
    intro j; dsimp only [jset]; split_ifs
    · simp
    · exact le_trans (card_insert_le _ _) (by simp)
  have hjumps_le : jumps.card ≤ 2 * q := by
    calc jumps.card
        ≤ (Finset.univ.biUnion jset).card := card_le_card hjumps_sub
      _ ≤ ∑ j : Fin q, (jset j).card := card_biUnion_le
      _ ≤ ∑ _j : Fin q, 2 := sum_le_sum (fun j _ => hcard_jset j)
      _ = 2 * q := by simp [Nat.mul_comm]
  let adv : Fin s → ℕ → Fin s := fun c m => ⟨(c.val + m) % s, Nat.mod_lt _ (by omega)⟩
  have hadv_zero : ∀ c, adv c 0 = c := fun c => Fin.ext (by simp [adv, Nat.mod_eq_of_lt c.isLt])
  have hadv_add : ∀ c m n, adv (adv c m) n = adv c (m + n) := fun c m n => by
    ext; change ((c.val + m) % s + n) % s = (c.val + (m + n)) % s
    rw [Nat.mod_add_mod, Nat.add_assoc]
  have hadv_succ : ∀ c m, adv c (m + 1) = nxt (adv c m) := fun c m => (hadv_add c m 1).symm
  by_cases hemp : jumps = ∅
  · have hconst : ∀ c : Fin s, word c = word ⟨0, by omega⟩ := by
      have hall : ∀ m : ℕ, word (adv ⟨0, by omega⟩ m) = word ⟨0, by omega⟩ := by
        intro m
        induction m with
        | zero => simp [hadv_zero]
        | succ m ih =>
          rw [hadv_succ, ← ih]
          by_contra hne
          have : adv ⟨0, by omega⟩ m ∈ jumps := mem_filter.mpr ⟨mem_univ _, Ne.symm hne⟩
          rw [hemp] at this; exact notMem_empty _ this
      intro c
      have := hall c.val
      have hc : adv ⟨0, by omega⟩ c.val = c := Fin.ext (by simp [adv, Nat.mod_eq_of_lt c.isLt])
      rwa [hc] at this
    have hs_le_t : s ≤ t := by
      have : Finset.univ = Finset.univ.filter (fun c : Fin s => word c = word ⟨0, by omega⟩) := by
        ext c; simp [hconst c]
      have := congrArg Finset.card this
      rw [card_univ, Fintype.card_fin] at this
      rw [this]; exact hword_card _
    exact ⟨by nlinarith, fun heq => by nlinarith⟩
  · have hne_jumps : jumps.Nonempty := nonempty_iff_ne_empty.mpr hemp
    have hex_d : ∀ c : Fin s, ∃ d < s, adv c d ∈ jumps := by
      intro c
      rcases hne_jumps with ⟨u, hu⟩
      refine ⟨(u.val + s - c.val) % s, Nat.mod_lt _ (by omega), ?_⟩
      have : adv c ((u.val + s - c.val) % s) = u := by
        ext; change (c.val + (u.val + s - c.val) % s) % s = u.val
        rw [Nat.add_comm, cyc_sub_add u.isLt c.isLt]
      rwa [this]
    let dmin : Fin s → ℕ := fun c => Nat.find (hex_d c)
    have hdmin_lt : ∀ c, dmin c < s := fun c => (Nat.find_spec (hex_d c)).1
    have hdmin_mem : ∀ c, adv c (dmin c) ∈ jumps := fun c => (Nat.find_spec (hex_d c)).2
    have hdmin_min : ∀ c m, m < dmin c → adv c m ∉ jumps := fun c m hm hmem =>
      Nat.find_min (hex_d c) hm ⟨lt_trans hm (hdmin_lt c), hmem⟩
    let nextJ : Fin s → Fin s := fun c => adv c (dmin c)
    have hword_nextJ : ∀ c, word c = word (nextJ c) := by
      intro c
      have hstep : ∀ m ≤ dmin c, word c = word (adv c m) := by
        intro m
        induction m with
        | zero => intro _; rw [hadv_zero]
        | succ m ih =>
          intro hm
          have hm1 : m < dmin c := by omega
          have hnot : adv c m ∉ jumps := hdmin_min c m hm1
          simp only [jumps, mem_filter, mem_univ, true_and, not_not] at hnot
          rw [hadv_succ, ← hnot]
          exact ih (by omega)
      exact hstep (dmin c) (le_refl _)
    let run : Fin s → Finset (Fin s) := fun u => Finset.univ.filter (fun c => nextJ c = u)
    have hrun_le : ∀ u, (run u).card ≤ t := by
      intro u
      have hsub : run u ⊆ Finset.univ.filter (fun c => word c = word u) := by
        intro c hc
        have heq : nextJ c = u := (mem_filter.mp hc).2
        exact mem_filter.mpr ⟨mem_univ c, by rw [hword_nextJ c, heq]⟩
      exact le_trans (card_le_card hsub) (hword_card (word u))
    have hrun_sum : ∑ u ∈ jumps, (run u).card = s := by
      have hu : Finset.univ = jumps.biUnion run := by
        ext c; simp only [mem_univ, true_iff, mem_biUnion, run, mem_filter, true_and]
        exact ⟨nextJ c, hdmin_mem c, rfl⟩
      have hdisj : Set.PairwiseDisjoint (jumps : Set (Fin s)) run := by
        intro u₁ _ u₂ _ hne
        change Disjoint (run u₁) (run u₂)
        rw [disjoint_left]; intro c h1 h2
        simp only [run, mem_filter, mem_univ, true_and] at h1 h2
        exact hne (h1.symm.trans h2)
      rw [← card_biUnion hdisj, ← hu, card_univ, Fintype.card_fin]
    have hub : s ≤ 2 * q * t := by
      calc s = ∑ u ∈ jumps, (run u).card := hrun_sum.symm
        _ ≤ ∑ _u ∈ jumps, t := sum_le_sum (fun u _ => hrun_le u)
        _ = jumps.card * t := by simp
        _ ≤ 2 * q * t := Nat.mul_le_mul_right t hjumps_le
    refine ⟨hub, ?_⟩
    intro hs_eq
    have ht_lt_s : t < s := by nlinarith
    have hjumps_eq : jumps.card = 2 * q := by
      have h1 : s ≤ jumps.card * t := by
        calc s = ∑ u ∈ jumps, (run u).card := hrun_sum.symm
          _ ≤ ∑ _u ∈ jumps, t := sum_le_sum (fun u _ => hrun_le u)
          _ = jumps.card * t := by simp
      nlinarith
    have hrun_eq : ∀ u ∈ jumps, (run u).card = t := by
      intro u hu
      by_contra hne
      have hlt : (run u).card < t := lt_of_le_of_ne (hrun_le u) hne
      have hsum_lt : ∑ v ∈ jumps, (run v).card < ∑ _v ∈ jumps, t :=
        sum_lt_sum (fun v _ => hrun_le v) ⟨u, hu, hlt⟩
      simp only [sum_const, smul_eq_mul, hjumps_eq] at hsum_lt
      omega
    have hrun_char : ∀ u ∈ jumps, ∀ k < t, adv u (s - k) ∈ run u := by
      intro u hu
      have hseg : ∀ c ∈ run u, ∀ m ≤ dmin c, adv c m ∈ run u := by
        intro c hc m hm
        have hnc : adv c (dmin c) = u := (mem_filter.mp hc).2
        have hd_eq : dmin (adv c m) = dmin c - m := by
          have hex : dmin c - m < s ∧ adv (adv c m) (dmin c - m) ∈ jumps := by
            rw [hadv_add, Nat.add_sub_of_le hm, hnc]
            have := hdmin_lt c; exact ⟨by omega, hu⟩
          apply le_antisymm (Nat.find_min' _ hex)
          change dmin c - m ≤ dmin (adv c m)
          by_contra hlt; push Not at hlt
          have hlt' : m + dmin (adv c m) < dmin c := by omega
          have hmem : adv c (m + dmin (adv c m)) ∈ jumps := by
            rw [← hadv_add]; exact hdmin_mem _
          exact hdmin_min c (m + dmin (adv c m)) hlt' hmem
        apply mem_filter.mpr; refine ⟨mem_univ _, ?_⟩
        change adv (adv c m) (dmin (adv c m)) = u
        rw [hd_eq, hadv_add, Nat.add_sub_of_le hm, hnc]
      have hdmin_inj : Set.InjOn dmin (run u) := by
        intro c₁ hc₁ c₂ hc₂ heq
        have h1 : adv c₁ (dmin c₁) = u := (mem_filter.mp hc₁).2
        have h2 : adv c₂ (dmin c₂) = u := (mem_filter.mp hc₂).2
        rw [heq] at h1
        have hv : (c₁.val + dmin c₂) % s = (c₂.val + dmin c₂) % s := congrArg Fin.val (h1.trans h2.symm)
        have hlt := hdmin_lt c₂
        have hc1 := cyc_add_sub c₁.isLt hlt
        have hc2 := cyc_add_sub c₂.isLt hlt
        rw [hv] at hc1
        exact Fin.ext (by omega)
      have hdmin_lt_t : ∀ c ∈ run u, dmin c < t := by
        intro c hc
        let f : Fin (dmin c + 1) ↪ Fin s :=
          ⟨fun m => adv c m.val,
           fun m₁ m₂ heq => by
             have hv : (c.val + m₁.val) % s = (c.val + m₂.val) % s := congrArg Fin.val heq
             have hm1 : m₁.val < s := lt_of_lt_of_le m₁.isLt (hdmin_lt c)
             have hm2 : m₂.val < s := lt_of_lt_of_le m₂.isLt (hdmin_lt c)
             have h1 := cyc_add_sub hm1 c.isLt
             have h2 := cyc_add_sub hm2 c.isLt
             rw [Nat.add_comm c.val m₁.val, Nat.add_comm c.val m₂.val] at hv
             rw [hv] at h1
             exact Fin.ext (by omega)⟩
        have hsub : Finset.univ.map f ⊆ run u := by
          intro x hx; rcases mem_map.mp hx with ⟨m, _, rfl⟩
          exact hseg c hc m.val (Nat.le_of_lt_succ m.isLt)
        have hcard := card_le_card hsub
        rw [card_map, card_univ, Fintype.card_fin, hrun_eq u hu] at hcard
        omega
      have hsurj : (run u).image dmin = Finset.range t := by
        apply eq_of_subset_of_card_le
        · intro d hd; rcases mem_image.mp hd with ⟨c, hc, rfl⟩
          exact mem_range.mpr (hdmin_lt_t c hc)
        · rw [card_image_of_injOn hdmin_inj, hrun_eq u hu, card_range]
      intro k hk
      have hk_img : k ∈ (run u).image dmin := by rw [hsurj]; exact mem_range.mpr hk
      rcases mem_image.mp hk_img with ⟨c, hc, hdc⟩
      have hnc : adv c k = u := by rw [← hdc]; exact (mem_filter.mp hc).2
      have hc_eq : c = adv u (s - k) := by
        ext
        have hv : (c.val + k) % s = u.val := congrArg Fin.val hnc
        have hk_lt : k < s := lt_trans hk ht_lt_s
        have h1 := cyc_add_sub c.isLt hk_lt
        rw [hv] at h1
        change c.val = (u.val + (s - k)) % s
        rw [← h1]; congr 1; omega
      rwa [← hc_eq]
    have hstep_back : ∀ u ∈ jumps, adv u (s - t) ∈ jumps := by
      intro u hu
      have hu_lt := u.isLt
      by_contra hnot
      have h1 : nxt (adv u (s - t)) = adv u (s - (t - 1)) := by
        rw [← hadv_succ]; congr 1; omega
      have hmem1 : nxt (adv u (s - t)) ∈ run u := by
        rw [h1]; exact hrun_char u hu (t - 1) (by omega)
      have hnextJ_eq : nextJ (adv u (s - t)) = nextJ (nxt (adv u (s - t))) := by
        have hpos : 0 < dmin (adv u (s - t)) := by
          by_contra h0
          have h0' : dmin (adv u (s - t)) = 0 := by omega
          have := hdmin_mem (adv u (s - t))
          rw [h0', hadv_zero] at this; exact hnot this
        have hjump_t1 : adv (nxt (adv u (s - t))) (t - 1) ∈ jumps := by
          rw [h1, hadv_add]
          have : adv u (s - (t - 1) + (t - 1)) = u := by
            ext; change (u.val + (s - (t - 1) + (t - 1))) % s = u.val
            rw [Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt hu_lt]
          rwa [this]
        have hd_le_t1 : dmin (nxt (adv u (s - t))) ≤ t - 1 :=
          Nat.find_min' _ ⟨by omega, hjump_t1⟩
        have hd_eq : dmin (adv u (s - t)) = dmin (nxt (adv u (s - t))) + 1 := by
          have hex : dmin (nxt (adv u (s - t))) + 1 < s ∧
              adv (adv u (s - t)) (dmin (nxt (adv u (s - t))) + 1) ∈ jumps := by
            have hadv1 : adv (adv u (s - t)) (dmin (nxt (adv u (s - t))) + 1) =
                adv (nxt (adv u (s - t))) (dmin (nxt (adv u (s - t)))) := by
              rw [Nat.add_comm _ 1, ← hadv_add]
            rw [hadv1]; exact ⟨by omega, hdmin_mem _⟩
          apply le_antisymm (Nat.find_min' _ hex)
          have hlt_orig := hdmin_lt (adv u (s - t))
          have hsub1 : dmin (adv u (s - t)) - 1 < s ∧
              adv (nxt (adv u (s - t))) (dmin (adv u (s - t)) - 1) ∈ jumps := by
            have : adv (nxt (adv u (s - t))) (dmin (adv u (s - t)) - 1) =
                adv (adv u (s - t)) (dmin (adv u (s - t))) := by
              change adv (adv (adv u (s - t)) 1) (dmin (adv u (s - t)) - 1) = _
              rw [hadv_add, Nat.add_sub_of_le (by omega)]
            rw [this]; exact ⟨by omega, hdmin_mem _⟩
          have hle_f : dmin (nxt (adv u (s - t))) ≤ dmin (adv u (s - t)) - 1 := Nat.find_min' (hex_d (nxt (adv u (s - t)))) hsub1
          change dmin (nxt (adv u (s - t))) + 1 ≤ dmin (adv u (s - t))
          omega
        change adv (adv u (s - t)) (dmin (adv u (s - t))) = adv (nxt (adv u (s - t))) (dmin (nxt (adv u (s - t))))
        rw [hd_eq, Nat.add_comm _ 1, ← hadv_add]
      have hmem_st : adv u (s - t) ∈ run u := by
        apply mem_filter.mpr; refine ⟨mem_univ _, ?_⟩
        rw [hnextJ_eq]; exact (mem_filter.mp hmem1).2
      have hnot_in : adv u (s - t) ∉ (Finset.range t).image (fun k => adv u (s - k)) := by
        intro hmem
        rcases mem_image.mp hmem with ⟨k, hk, heq⟩
        rw [mem_range] at hk
        have hv : (u.val + (s - k)) % s = (u.val + (s - t)) % s := congrArg Fin.val heq
        have hk_lt : k < s := lt_trans hk ht_lt_s
        have ha1 : (u.val + (s - k)) % s = (u.val + s - k) % s := by congr 1; omega
        have ha2 : (u.val + (s - t)) % s = (u.val + s - t) % s := by congr 1; omega
        rw [ha1, ha2, cyc_sub_lt hu_lt hk_lt, cyc_sub_lt hu_lt ht_lt_s] at hv
        split_ifs at hv <;> omega
      have hsub_ins : insert (adv u (s - t)) ((Finset.range t).image (fun k => adv u (s - k))) ⊆ run u := by
        intro x hx; rcases mem_insert.mp hx with rfl | hx'
        · exact hmem_st
        · rcases mem_image.mp hx' with ⟨k, hk, rfl⟩; exact hrun_char u hu k (mem_range.mp hk)
      have hcard_ins := card_le_card hsub_ins
      rw [card_insert_of_notMem hnot_in, card_image_of_injOn, card_range, hrun_eq u hu] at hcard_ins
      · omega
      · intro k₁ hk₁ k₂ hk₂ heq
        rw [mem_coe, mem_range] at hk₁ hk₂
        have hv : (u.val + (s - k₁)) % s = (u.val + (s - k₂)) % s := congrArg Fin.val heq
        have hk1 : k₁ < s := lt_trans hk₁ ht_lt_s
        have hk2 : k₂ < s := lt_trans hk₂ ht_lt_s
        have ha1 : (u.val + (s - k₁)) % s = (u.val + s - k₁) % s := by congr 1; omega
        have ha2 : (u.val + (s - k₂)) % s = (u.val + s - k₂) % s := by congr 1; omega
        rw [ha1, ha2, cyc_sub_lt hu_lt hk1, cyc_sub_lt hu_lt hk2] at hv
        split_ifs at hv <;> omega
    rcases hne_jumps with ⟨u0, hu0⟩
    have hu_grid : ∀ m : ℕ, adv u0 (m * t) ∈ jumps := by
      have hback : ∀ k : ℕ, adv u0 (k * (s - t)) ∈ jumps := by
        intro k
        induction k with
        | zero => simpa [hadv_zero] using hu0
        | succ k ih =>
          rw [Nat.add_one_mul, ← hadv_add]
          exact hstep_back _ ih
      intro m
      let r0 := m % (2 * q)
      let k := 2 * q - r0
      have hk_eq : adv u0 (m * t) = adv u0 (k * (s - t)) := by
        ext
        change (u0.val + m * t) % s = (u0.val + k * (s - t)) % s
        have h1 : (m * t) % s = (r0 * t) % s := by
          have hm : m = (m / (2 * q)) * (2 * q) + r0 := by
            rw [Nat.mul_comm]; exact (Nat.div_add_mod m (2 * q)).symm
          conv_lhs => rw [hm, Nat.add_mul, Nat.mul_assoc, ← hs_eq, Nat.mul_comm (m / (2 * q)) s, Nat.mul_add_mod]
        have hr0_lt : r0 < 2 * q := Nat.mod_lt m (by omega)
        have hk_pos : 1 ≤ k := by omega
        have hrel : k * (s - t) = (k - 1) * s + r0 * t := by
          have hst : t ≤ s := le_of_lt ht_lt_s
          have hmul : k * (s - t) + k * t = k * s := by rw [← Nat.mul_add, Nat.sub_add_cancel hst]
          have hks : k * s = (k - 1) * s + s := by
            rw [← Nat.add_one_mul, Nat.sub_add_cancel hk_pos]
          have hkr : k * t + r0 * t = s := by
            rw [← Nat.add_mul, show k + r0 = 2 * q by omega, hs_eq]
          omega
        rw [Nat.add_mod u0.val (m * t), h1, ← Nat.add_mod,
            hrel, ← Nat.add_assoc, Nat.add_comm u0.val ((k - 1) * s), Nat.add_assoc,
            Nat.mul_comm (k - 1) s, Nat.mul_add_mod]
      rw [hk_eq]; exact hback k
    let grid : Fin (2 * q) → Fin s := fun m => adv u0 (m.val * t)
    have hgrid_inj : Function.Injective grid := by
      intro m₁ m₂ heq
      have hv : (u0.val + m₁.val * t) % s = (u0.val + m₂.val * t) % s := congrArg Fin.val heq
      have h1 : m₁.val * t < s := by rw [hs_eq]; exact Nat.mul_lt_mul_of_pos_right m₁.isLt ht
      have h2 : m₂.val * t < s := by rw [hs_eq]; exact Nat.mul_lt_mul_of_pos_right m₂.isLt ht
      have ha1 := cyc_add_sub h1 u0.isLt
      have ha2 := cyc_add_sub h2 u0.isLt
      rw [Nat.add_comm u0.val (m₁.val * t), Nat.add_comm u0.val (m₂.val * t)] at hv
      rw [hv] at ha1
      have : m₁.val * t = m₂.val * t := by omega
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right ht this)
    have hjumps_eq_img : Finset.univ.image grid = jumps := by
      apply eq_of_subset_of_card_le
      · intro u hu; rcases mem_image.mp hu with ⟨m, _, rfl⟩; exact hu_grid m.val
      · rw [card_image_of_injective _ hgrid_inj, card_univ, Fintype.card_fin, hjumps_eq]
    have hcard_eq_2q : ∀ j : Fin q,
        0 < ln j ∧
        (⟨(st j % s + s - 1) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) ∈ jumps ∧
        (⟨(st j % s + ln j - 1) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) ∈ jumps := by
      have hbi_eq : Finset.univ.biUnion jset = jumps := by
        have hle : (Finset.univ.biUnion jset).card ≤ 2 * q :=
          le_trans card_biUnion_le (le_trans (sum_le_sum (fun j _ => hcard_jset j)) (by simp [Nat.mul_comm]))
        exact (eq_of_subset_of_card_le hjumps_sub (by omega)).symm
      have hsum_eq : ∑ j : Fin q, (jset j).card = 2 * q := by
        have h1 : 2 * q ≤ (Finset.univ.biUnion jset).card := by rw [hbi_eq, hjumps_eq]
        have h2 : (Finset.univ.biUnion jset).card ≤ ∑ j : Fin q, (jset j).card := card_biUnion_le
        have h3 : ∑ j : Fin q, (jset j).card ≤ 2 * q :=
          le_trans (sum_le_sum (fun j _ => hcard_jset j)) (by simp [Nat.mul_comm])
        omega
      intro j
      have hj2 : (jset j).card = 2 := by
        by_contra hne
        have hlt : (jset j).card < 2 := lt_of_le_of_ne (hcard_jset j) hne
        have := sum_lt_sum (fun i _ => hcard_jset i) ⟨j, mem_univ j, hlt⟩
        simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
        omega
      have hpos : 0 < ln j := by
        by_contra h0
        have h0' : ln j = 0 := by omega
        simp [jset, h0'] at hj2
      have hj_sub : jset j ⊆ jumps := by
        rw [← hbi_eq]; exact subset_biUnion_of_mem jset (mem_univ j)
      refine ⟨hpos, ?_, ?_⟩
      · apply hj_sub; simp [jset, Nat.ne_of_gt hpos]
      · apply hj_sub; simp [jset, Nat.ne_of_gt hpos]
    have hex_m1 : ∀ j : Fin q, ∃ m : Fin (2 * q), grid m = ⟨(st j % s + s - 1) % s, Nat.mod_lt _ (by omega)⟩ := by
      intro j
      have hmem : (⟨(st j % s + s - 1) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) ∈ Finset.univ.image grid := by
        rw [hjumps_eq_img]; exact (hcard_eq_2q j).2.1
      rcases mem_image.mp hmem with ⟨m, _, hm⟩; exact ⟨m, hm⟩
    have hex_m2 : ∀ j : Fin q, ∃ m : Fin (2 * q), grid m = ⟨(st j % s + ln j - 1) % s, Nat.mod_lt _ (by omega)⟩ := by
      intro j
      have hmem : (⟨(st j % s + ln j - 1) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) ∈ Finset.univ.image grid := by
        rw [hjumps_eq_img]; exact (hcard_eq_2q j).2.2
      rcases mem_image.mp hmem with ⟨m, _, hm⟩; exact ⟨m, hm⟩
    let m1 : Fin q → Fin (2 * q) := fun j => Classical.choose (hex_m1 j)
    let m2 : Fin q → Fin (2 * q) := fun j => Classical.choose (hex_m2 j)
    have hm1_eq : ∀ j, (u0.val + (m1 j).val * t) % s = (st j % s + s - 1) % s :=
      fun j => congrArg Fin.val (Classical.choose_spec (hex_m1 j))
    have hm2_eq : ∀ j, (u0.val + (m2 j).val * t) % s = (st j % s + ln j - 1) % s :=
      fun j => congrArg Fin.val (Classical.choose_spec (hex_m2 j))
    let ln' : Fin q → ℕ := fun j => ((m2 j).val + 2 * q - (m1 j).val) % (2 * q)
    let st' : Fin q → ℕ := fun j => ((m1 j).val + 1) % (2 * q)
    have hgrid_dist : ∀ (a b : Fin (2 * q)),
        ((grid a).val + s - (grid b).val) % s = ((a.val + 2 * q - b.val) % (2 * q)) * t := by
      intro a b
      have hat : a.val * t < s := by rw [hs_eq]; exact Nat.mul_lt_mul_of_pos_right a.isLt ht
      have hbt : b.val * t < s := by rw [hs_eq]; exact Nat.mul_lt_mul_of_pos_right b.isLt ht
      change ((u0.val + a.val * t) % s + s - (u0.val + b.val * t) % s) % s = _
      rw [cyc_shift_sub u0.isLt hat hbt, hs_eq]
      exact cyc_mul_sub ht a.isLt b.isLt
    have hln_mul : ∀ j, ln j = ln' j * t := by
      intro j
      have hpos := (hcard_eq_2q j).1
      have hlt := (hln j).2
      have hgd := hgrid_dist (m2 j) (m1 j)
      change ((u0.val + (m2 j).val * t) % s + s - (u0.val + (m1 j).val * t) % s) % s = ln' j * t at hgd
      rw [hm1_eq j, hm2_eq j] at hgd
      let st0 := st j % s
      have hst0 : st0 < s := Nat.mod_lt _ (by omega)
      have hpred : (st0 + s - 1) % s = if st0 = 0 then s - 1 else st0 - 1 := cyc_pred_lt (by omega) hst0
      have hadd : (st0 + ln j - 1) % s = if st0 + ln j - 1 < s then st0 + ln j - 1 else st0 + ln j - 1 - s := by
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · have : st0 + ln j - 1 = (st0 + ln j - 1 - s) + s := by omega
          conv_lhs => rw [this]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hrhs : ((st0 + ln j - 1) % s + s - (st0 + s - 1) % s) % s = ln j := by
        rw [cyc_sub_lt (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)), hadd, hpred]
        split_ifs <;> omega
      exact hrhs.symm.trans hgd
    have harc_iff : ∀ (j : Fin q) (m : Fin (2 * q)),
        arc s (st j) (ln j) (grid m) ↔ arc (2 * q) (st' j) (ln' j) m := by
      intro j m
      have hmul := hln_mul j
      let st0 := st j % s
      have hst0 : st0 < s := Nat.mod_lt _ (by omega)
      let dm := (m.val + 2 * q - (m1 j).val) % (2 * q)
      have hdm_lt : dm < 2 * q := Nat.mod_lt _ (by omega)
      have hdist_m : ((grid m).val + s - (grid (m1 j)).val) % s = dm * t := hgrid_dist m (m1 j)
      have hrel_st : ((grid m).val + s - st0) % s = (dm * t + s - 1) % s := by
        have hgm1 : (grid (m1 j)).val = (st0 + s - 1) % s := hm1_eq j
        rw [← hdist_m, hgm1]
        exact (cyc_sub_pred_step (by omega) (grid m).isLt hst0).symm
      have hrel_dm : (m.val + 2 * q - st' j % (2 * q)) % (2 * q) = (dm + 2 * q - 1) % (2 * q) := by
        dsimp only [st', dm]
        rw [Nat.mod_mod]
        exact cyc_sub_succ (by omega) m.isLt (m1 j).isLt
      unfold arc
      rw [hrel_st, hrel_dm, hmul]
      have hdm_t_lt : dm * t < s := by rw [hs_eq]; exact Nat.mul_lt_mul_of_pos_right hdm_lt ht
      have hln'_lt : ln' j < 2 * q := Nat.mod_lt _ (by omega)
      by_cases hdm0 : dm = 0
      · rw [hdm0, Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt (by omega),
            Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        have h1 : ¬ s - 1 < ln' j * t := by
          have : ln' j * t ≤ (2 * q - 1) * t := Nat.mul_le_mul_right t (by omega)
          have : (2 * q - 1) * t + t = s := by
            rw [← Nat.add_one_mul, show 2 * q - 1 + 1 = 2 * q by omega, hs_eq]
          omega
        have h2 : ¬ 2 * q - 1 < ln' j := by omega
        exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
      · have hdm_t_pos : 1 ≤ dm * t := by
          have : 1 * 1 ≤ dm * t := Nat.mul_le_mul (by omega) ht; omega
        have h1' : (dm * t + s - 1) % s = dm * t - 1 := by
          have : dm * t + s - 1 = (dm * t - 1) + s := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h2' : (dm + 2 * q - 1) % (2 * q) = dm - 1 := by
          have : dm + 2 * q - 1 = (dm - 1) + 2 * q := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1', h2']
        constructor
        · intro h
          by_contra hge
          have hge' : ln' j + 1 ≤ dm := by omega
          have : (ln' j + 1) * t ≤ dm * t := Nat.mul_le_mul_right t hge'
          rw [Nat.add_one_mul] at this; omega
        · intro h
          have : dm * t ≤ ln' j * t := Nat.mul_le_mul_right t (by omega)
          omega
    have hgrid_word_inj : Function.Injective (fun m : Fin (2 * q) => word (grid m)) := by
      intro m₁ m₂ heq
      dsimp only at heq
      by_contra hne
      have hu1 : grid m₁ ∈ jumps := hu_grid m₁.val
      have hu2 : grid m₂ ∈ jumps := hu_grid m₂.val
      have hne_u : grid m₁ ≠ grid m₂ := fun h => hne (hgrid_inj h)
      have hdisj : Disjoint (run (grid m₁)) (run (grid m₂)) := by
        rw [disjoint_left]; intro c h1 h2
        simp only [run, mem_filter, mem_univ, true_and] at h1 h2
        exact hne_u (h1.symm.trans h2)
      have hsub : run (grid m₁) ∪ run (grid m₂) ⊆ Finset.univ.filter (fun c => word c = word (grid m₁)) := by
        intro c hc
        rcases mem_union.mp hc with h1 | h2
        · have hnc : nextJ c = grid m₁ := (mem_filter.mp h1).2
          exact mem_filter.mpr ⟨mem_univ c, by rw [hword_nextJ c, hnc]⟩
        · have hnc : nextJ c = grid m₂ := (mem_filter.mp h2).2
          exact mem_filter.mpr ⟨mem_univ c, by rw [hword_nextJ c, hnc, ← heq]⟩
      have hcard := card_le_card hsub
      rw [card_union_of_disjoint hdisj, hrun_eq _ hu1, hrun_eq _ hu2] at hcard
      have := hword_card (word (grid m₁))
      omega
    by_contra hR_lt
    push Not at hR_lt
    let R' := R / t
    have hR'_lt : R' < min 3 q := by
      have : R' * t ≤ R := Nat.div_mul_le_self R t
      by_contra hge
      have : min 3 q * t ≤ R' * t := Nat.mul_le_mul_right t (by omega)
      omega
    have hfeas' : ArcFeasible (2 * q) q 1 R' := by
      refine ⟨st', ln', ?_, ?_⟩
      · intro j
        have hln'_lt : ln' j < 2 * q := Nat.mod_lt _ (by omega)
        have hmul := hln_mul j
        have hle_R : ln' j * t ≤ R := by rw [← hmul]; exact (hln j).1
        exact ⟨Nat.le_div_iff_mul_le ht |>.mpr hle_R, hln'_lt⟩
      · intro x
        by_cases hex : ∃ m : Fin (2 * q), ∀ j, x j = true ↔ arc (2 * q) (st' j) (ln' j) m
        · rcases hex with ⟨m0, hm0⟩
          have hsub : Finset.univ.filter (fun m : Fin (2 * q) => ∀ j, x j = true ↔ arc (2 * q) (st' j) (ln' j) m) ⊆ {m0} := by
            intro m hm
            rw [mem_singleton]
            apply hgrid_word_inj
            ext j
            have h1 := (mem_filter.mp hm).2 j
            have h2 := hm0 j
            have hi1 := harc_iff j m
            have hi2 := harc_iff j m0
            dsimp only [word]
            by_cases hx : x j = true
            · simp [hi1.mpr (h1.mp hx), hi2.mpr (h2.mp hx)]
            · simp [mt hi1.mp (mt h1.mpr hx), mt hi2.mp (mt h2.mpr hx)]
          exact le_trans (card_le_card hsub) (by simp)
        · have hemp' : Finset.univ.filter (fun m : Fin (2 * q) => ∀ j, x j = true ↔ arc (2 * q) (st' j) (ln' j) m) = ∅ :=
            filter_eq_empty_iff.mpr (fun m _ hm => hex ⟨m, hm⟩)
          rw [hemp', card_empty]; omega
    have hub' := arc_short_ub (s := 2 * q) (q := q) (t := 1) (R := R') (by omega) hq (by omega) (by omega) hfeas'
    have hmin3 : min 3 q ≤ 3 := min_le_left 3 q
    have hR'_lt_q : R' < q := lt_of_lt_of_le hR'_lt (min_le_right 3 q)
    generalize hR'eq : R' = r0 at hR'_lt hR'_lt_q hub'
    have hR'_cases : r0 = 0 ∨ r0 = 1 ∨ r0 = 2 := by omega
    rcases hR'_cases with rfl | rfl | rfl
    · simp at hub'; omega
    · simp at hub'; omega
    · simp at hub'; omega

theorem arc_short_constr {s q t R : ℕ} (hs : 3 ≤ s) (hq : 0 < q) (ht : 0 < t) (hR : R ≤ 2 * t)
    (hcap : s ≤ t + q * min R t + (q / 2) * (R - t)) :
    ArcFeasible s q t R := by
  classical
  by_cases hst : s ≤ t
  · refine ⟨fun _ => 0, fun _ => 0, fun _ => ⟨Nat.zero_le R, Nat.lt_of_lt_of_le (by decide : 0 < 3) hs⟩, ?_⟩
    intro x
    exact le_trans (card_le_card (subset_univ _)) (by simpa using hst)
  have hts : t < s := by omega
  let m := s - t
  have hm_pos : 0 < m := by omega
  have hm_lt : m < s := by omega
  let mkSt : ℕ → ℕ → ℕ := fun a _ => if a < m then a else 0
  let mkLn : ℕ → ℕ → ℕ := fun a b => if a < m then min b m - a else 0
  have hmk_arc : ∀ a b (c : Fin s), a ≤ b →
      (arc s (mkSt a b) (mkLn a b) c ↔ a ≤ c.val ∧ c.val < min b m) := by
    intro a b c hab
    have hc := c.isLt
    unfold arc mkSt mkLn
    split_ifs with ham
    · have ha_lt : a < s := lt_trans ham hm_lt
      rw [Nat.mod_eq_of_lt ha_lt, cyc_sub_lt hc ha_lt]
      split_ifs <;> omega
    · simp only [Nat.not_lt_zero, false_iff]; omega
  by_cases hRt : R ≤ t
  · have hmin : min R t = R := min_eq_left hRt
    have hsub0 : R - t = 0 := Nat.sub_eq_zero_of_le hRt
    rw [hmin, hsub0, Nat.mul_zero, Nat.add_zero] at hcap
    refine ⟨fun j => mkSt (j.val * R) ((j.val + 1) * R),
            fun j => mkLn (j.val * R) ((j.val + 1) * R), ?_, ?_⟩
    · intro j; dsimp only [mkLn]; split_ifs with h
      · have h1 : (j.val + 1) * R = j.val * R + R := Nat.add_one_mul j.val R
        exact ⟨by omega, by omega⟩
      · exact ⟨Nat.zero_le R, by omega⟩
    · intro x
      by_cases hall_false : ∀ j, x j = false
      · have hsub : Finset.univ.filter (fun c : Fin s => ∀ j, x j = true ↔ arc s (mkSt (j.val * R) ((j.val + 1) * R)) (mkLn (j.val * R) ((j.val + 1) * R)) c) ⊆
            Finset.univ.filter (fun c : Fin s => m ≤ c.val) := by
          intro c hc
          simp only [mem_filter, mem_univ, true_and] at hc ⊢
          by_contra hlt; push Not at hlt
          have hR_pos : 0 < R := by
            by_contra h0; have : R = 0 := by omega
            rw [this, Nat.mul_zero] at hcap; omega
          let j : Fin q := ⟨c.val / R, by
            have h1 : c.val < q * R := by omega
            exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
          have hj_in : j.val * R ≤ c.val ∧ c.val < min ((j.val + 1) * R) m := by
            have h1 : (c.val / R) * R ≤ c.val := Nat.div_mul_le_self c.val R
            have h2 : c.val < (c.val / R + 1) * R := by
              rw [Nat.add_one_mul]
              have := Nat.div_add_mod c.val R
              have := Nat.mod_lt c.val hR_pos
              nlinarith
            exact ⟨h1, lt_min h2 hlt⟩
          have harc := (hmk_arc (j.val * R) ((j.val + 1) * R) c (Nat.mul_le_mul_right R (Nat.le_succ _))).mpr hj_in
          have htrue := (hc j).mpr harc
          rw [hall_false j] at htrue; exact Bool.false_ne_true htrue
        have htail_card : (Finset.univ.filter (fun c : Fin s => m ≤ c.val)).card = t := by
          let f : Fin t ↪ Fin s :=
            ⟨fun i => ⟨m + i.val, by omega⟩, fun i₁ i₂ h => Fin.ext (by simp [Fin.mk.injEq] at h; omega)⟩
          have himg : Finset.univ.map f = Finset.univ.filter (fun c : Fin s => m ≤ c.val) := by
            ext c; simp only [mem_map, mem_univ, true_and, mem_filter]
            constructor
            · rintro ⟨i, rfl⟩; change m ≤ m + i.val; omega
            · intro hc; refine ⟨⟨c.val - m, by omega⟩, ?_⟩; ext; change m + (c.val - m) = c.val; omega
          rw [← himg, card_map, card_univ, Fintype.card_fin]
        exact le_trans (card_le_card hsub) (le_of_eq htail_card)
      · push Not at hall_false
        rcases hall_false with ⟨j, hj⟩
        have hjtrue : x j = true := by cases h : x j <;> simp_all
        have hsub : Finset.univ.filter (fun c : Fin s => ∀ i, x i = true ↔ arc s (mkSt (i.val * R) ((i.val + 1) * R)) (mkLn (i.val * R) ((i.val + 1) * R)) c) ⊆
            Finset.univ.filter (fun c : Fin s => arc s (mkSt (j.val * R) ((j.val + 1) * R)) (mkLn (j.val * R) ((j.val + 1) * R)) c) := by
          intro c hc; exact mem_filter.mpr ⟨mem_univ c, ((mem_filter.mp hc).2 j).mp hjtrue⟩
        have hcard := card_le_card hsub
        rw [arc_card (by omega)] at hcard
        · have hle : mkLn (j.val * R) ((j.val + 1) * R) ≤ R := by
            dsimp only [mkLn]; split_ifs
            · have : (j.val + 1) * R = j.val * R + R := Nat.add_one_mul j.val R; omega
            · omega
          exact le_trans hcard (le_trans hle hRt)
        · dsimp only [mkLn]; split_ifs <;> omega
  · have htR : t < R := by omega
    have hmin : min R t = t := min_eq_right (le_of_lt htR)
    rw [hmin] at hcap
    let aFun : Fin q → ℕ := fun j =>
      if j.val / 2 < q / 2 then
        (j.val / 2) * (R + t) + (j.val % 2) * t
      else
        (q / 2) * (R + t)
    let bFun : Fin q → ℕ := fun j =>
      if j.val / 2 < q / 2 then
        (j.val / 2) * (R + t) + (j.val % 2) * t + R
      else
        (q / 2) * (R + t) + t
    have hab : ∀ j, aFun j ≤ bFun j := fun j => by dsimp only [aFun, bFun]; split_ifs <;> omega
    have hdiff : ∀ j, bFun j - aFun j ≤ R := fun j => by dsimp only [aFun, bFun]; split_ifs <;> omega
    refine ⟨fun j => mkSt (aFun j) (bFun j), fun j => mkLn (aFun j) (bFun j), ?_, ?_⟩
    · intro j; dsimp only [mkLn]; split_ifs with h
      · have := hdiff j; exact ⟨by omega, by omega⟩
      · exact ⟨Nat.zero_le R, by omega⟩
    · intro x
      have htot : m ≤ (q / 2) * (R + t) + (q % 2) * t := by
        have h1 : (q / 2) * (R + t) = (q / 2) * (2 * t) + (q / 2) * (R - t) := by
          rw [← Nat.mul_add]; congr 1; omega
        have h2 : (q / 2) * (2 * t) + (q % 2) * t = q * t := by
          rw [show (q / 2) * (2 * t) = (2 * (q / 2)) * t by ring, ← Nat.add_mul, Nat.div_add_mod q 2]
        omega
      have hinterval_le : ∀ (lo hi : ℕ), hi - lo ≤ t →
          (Finset.univ.filter (fun c : Fin s => lo ≤ c.val ∧ c.val < hi)).card ≤ t := by
        intro lo hi hle
        let f : Fin (hi - lo) ↪ ℕ :=
          ⟨fun i => lo + i.val, fun i₁ i₂ h => Fin.ext (by dsimp only at h; omega)⟩
        have hsub : (Finset.univ.filter (fun c : Fin s => lo ≤ c.val ∧ c.val < hi)).image Fin.val ⊆
            Finset.univ.map f := by
          intro n hn
          rcases mem_image.mp hn with ⟨c, hc, rfl⟩
          have hc' := (mem_filter.mp hc).2
          exact mem_map.mpr ⟨⟨c.val - lo, by omega⟩, mem_univ _, by change lo + (c.val - lo) = c.val; omega⟩
        have hcard := card_le_card hsub
        rw [card_image_of_injective _ Fin.val_injective, card_map, card_univ, Fintype.card_fin] at hcard
        omega
      by_cases hall_false : ∀ j, x j = false
      · have hsub : Finset.univ.filter (fun c : Fin s => ∀ j, x j = true ↔ arc s (mkSt (aFun j) (bFun j)) (mkLn (aFun j) (bFun j)) c) ⊆
            Finset.univ.filter (fun c : Fin s => m ≤ c.val) := by
          intro c hc
          simp only [mem_filter, mem_univ, true_and] at hc ⊢
          by_contra hlt; push Not at hlt
          have hcov : ∃ j : Fin q, aFun j ≤ c.val ∧ c.val < min (bFun j) m := by
            by_cases hin_pairs : c.val < (q / 2) * (R + t)
            · let k := c.val / (R + t)
              have hk_lt : k < q / 2 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
              have hk_le : k * (R + t) ≤ c.val := Nat.div_mul_le_self c.val (R + t)
              have hk_hi : c.val < k * (R + t) + (R + t) := by
                have hdm := Nat.div_add_mod c.val (R + t)
                have hml := Nat.mod_lt c.val (show 0 < R + t by omega)
                rw [Nat.mul_comm] at hdm
                change k * (R + t) + c.val % (R + t) = c.val at hdm
                omega
              by_cases hfirst : c.val < k * (R + t) + R
              · refine ⟨⟨2 * k, by omega⟩, ?_⟩
                have hdiv : (2 * k) / 2 = k := by omega
                have hmod : (2 * k) % 2 = 0 := by omega
                simp only [aFun, bFun, hdiv, hmod, if_pos hk_lt, Nat.zero_mul, Nat.add_zero]
                exact ⟨hk_le, lt_min hfirst hlt⟩
              · refine ⟨⟨2 * k + 1, by omega⟩, ?_⟩
                have hdiv : (2 * k + 1) / 2 = k := by omega
                have hmod : (2 * k + 1) % 2 = 1 := by omega
                simp only [aFun, bFun, hdiv, hmod, if_pos hk_lt, Nat.one_mul]
                exact ⟨by omega, lt_min (by omega) hlt⟩
            · have hqodd : q % 2 = 1 := by
                by_contra h0; have : q % 2 = 0 := by omega
                rw [this, Nat.zero_mul, Nat.add_zero] at htot; omega
              refine ⟨⟨q - 1, by omega⟩, ?_⟩
              have hdiv : ¬ (q - 1) / 2 < q / 2 := by omega
              simp only [aFun, bFun, if_neg hdiv]
              rw [hqodd, Nat.one_mul] at htot
              exact ⟨by omega, lt_min (by omega) hlt⟩
          rcases hcov with ⟨j, hj⟩
          have harc := (hmk_arc (aFun j) (bFun j) c (hab j)).mpr hj
          have htrue := (hc j).mpr harc
          rw [hall_false j] at htrue; exact Bool.false_ne_true htrue
        have hsub2 : Finset.univ.filter (fun c : Fin s => m ≤ c.val) ⊆
            Finset.univ.filter (fun c : Fin s => m ≤ c.val ∧ c.val < s) :=
          fun c hc => mem_filter.mpr ⟨mem_univ c, (mem_filter.mp hc).2, c.isLt⟩
        exact le_trans (card_le_card (Subset.trans hsub hsub2)) (hinterval_le m s (by omega))
      · push Not at hall_false
        rcases hall_false with ⟨j, hj⟩
        have hjtrue : x j = true := by cases h : x j <;> simp_all
        by_cases hjpair : j.val / 2 < q / 2
        · let k := j.val / 2
          let j0 : Fin q := ⟨2 * k, by omega⟩
          let j1 : Fin q := ⟨2 * k + 1, by omega⟩
          have hj0_a : aFun j0 = k * (R + t) := by
            dsimp only [aFun, j0]; rw [show (2 * k) / 2 = k by omega, show (2 * k) % 2 = 0 by omega, if_pos hjpair]
            simp
          have hj0_b : bFun j0 = k * (R + t) + R := by
            dsimp only [bFun, j0]; rw [show (2 * k) / 2 = k by omega, show (2 * k) % 2 = 0 by omega, if_pos hjpair]
            simp
          have hj1_a : aFun j1 = k * (R + t) + t := by
            dsimp only [aFun, j1]; rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega, if_pos hjpair]
            simp
          have hj1_b : bFun j1 = k * (R + t) + t + R := by
            dsimp only [bFun, j1]; rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega, if_pos hjpair]
            simp
          have hj_eq : j = j0 ∨ j = j1 := by
            by_cases hmod : j.val % 2 = 0
            · left; exact Fin.ext (by change j.val = 2 * (j.val / 2); omega)
            · right; exact Fin.ext (by change j.val = 2 * (j.val / 2) + 1; omega)
          by_cases hx0 : x j0 = true
          · by_cases hx1 : x j1 = true
            ·
              have hsub : Finset.univ.filter (fun c : Fin s => ∀ i, x i = true ↔ arc s (mkSt (aFun i) (bFun i)) (mkLn (aFun i) (bFun i)) c) ⊆
                  Finset.univ.filter (fun c : Fin s => k * (R + t) + t ≤ c.val ∧ c.val < k * (R + t) + R) := by
                intro c hc
                have hc' := (mem_filter.mp hc).2
                have h0 := (hmk_arc (aFun j0) (bFun j0) c (hab j0)).mp ((hc' j0).mp hx0)
                have h1 := (hmk_arc (aFun j1) (bFun j1) c (hab j1)).mp ((hc' j1).mp hx1)
                rw [hj0_a, hj0_b] at h0; rw [hj1_a, hj1_b] at h1
                exact mem_filter.mpr ⟨mem_univ c, h1.1, lt_of_lt_of_le h0.2 (min_le_left _ _)⟩
              exact le_trans (card_le_card hsub) (hinterval_le _ _ (by omega))
            ·
              have hsub : Finset.univ.filter (fun c : Fin s => ∀ i, x i = true ↔ arc s (mkSt (aFun i) (bFun i)) (mkLn (aFun i) (bFun i)) c) ⊆
                  Finset.univ.filter (fun c : Fin s => k * (R + t) ≤ c.val ∧ c.val < k * (R + t) + t) := by
                intro c hc
                have hc' := (mem_filter.mp hc).2
                have h0 := (hmk_arc (aFun j0) (bFun j0) c (hab j0)).mp ((hc' j0).mp hx0)
                have h1 : ¬ (aFun j1 ≤ c.val ∧ c.val < min (bFun j1) m) := fun h1' =>
                  hx1 ((hc' j1).mpr ((hmk_arc _ _ c (hab j1)).mpr h1'))
                rw [hj0_a, hj0_b] at h0; rw [hj1_a, hj1_b] at h1
                have hcm : c.val < m := lt_of_lt_of_le h0.2 (min_le_right _ _)
                have hcb0 : c.val < k * (R + t) + R := lt_of_lt_of_le h0.2 (min_le_left _ _)
                have hlt1 : c.val < k * (R + t) + t := by
                  by_contra hge1; exact h1 ⟨by omega, lt_min (by omega) hcm⟩
                exact mem_filter.mpr ⟨mem_univ c, h0.1, hlt1⟩
              exact le_trans (card_le_card hsub) (hinterval_le _ _ (by omega))
          · by_cases hx1 : x j1 = true
            ·
              have hsub : Finset.univ.filter (fun c : Fin s => ∀ i, x i = true ↔ arc s (mkSt (aFun i) (bFun i)) (mkLn (aFun i) (bFun i)) c) ⊆
                  Finset.univ.filter (fun c : Fin s => k * (R + t) + R ≤ c.val ∧ c.val < k * (R + t) + t + R) := by
                intro c hc
                have hc' := (mem_filter.mp hc).2
                have h1 := (hmk_arc (aFun j1) (bFun j1) c (hab j1)).mp ((hc' j1).mp hx1)
                have h0 : ¬ (aFun j0 ≤ c.val ∧ c.val < min (bFun j0) m) := fun h0' =>
                  hx0 ((hc' j0).mpr ((hmk_arc _ _ c (hab j0)).mpr h0'))
                rw [hj0_a, hj0_b] at h0; rw [hj1_a, hj1_b] at h1
                have hcm : c.val < m := lt_of_lt_of_le h1.2 (min_le_right _ _)
                have hcb1 : c.val < k * (R + t) + t + R := lt_of_lt_of_le h1.2 (min_le_left _ _)
                have hge0 : k * (R + t) ≤ c.val := by omega
                have hgeR : k * (R + t) + R ≤ c.val := by
                  by_contra hltR; exact h0 ⟨hge0, lt_min (by omega) hcm⟩
                exact mem_filter.mpr ⟨mem_univ c, hgeR, hcb1⟩
              exact le_trans (card_le_card hsub) (hinterval_le _ _ (by omega))
            ·
              exfalso
              rcases hj_eq with h0 | h1
              · rw [← h0] at hx0; exact hx0 hjtrue
              · rw [← h1] at hx1; exact hx1 hjtrue
        · have hsub : Finset.univ.filter (fun c : Fin s => ∀ i, x i = true ↔ arc s (mkSt (aFun i) (bFun i)) (mkLn (aFun i) (bFun i)) c) ⊆
              Finset.univ.filter (fun c : Fin s => (q / 2) * (R + t) ≤ c.val ∧ c.val < (q / 2) * (R + t) + t) := by
            intro c hc
            have h1 := (hmk_arc (aFun j) (bFun j) c (hab j)).mp (((mem_filter.mp hc).2 j).mp hjtrue)
            simp only [aFun, bFun, if_neg hjpair] at h1
            exact mem_filter.mpr ⟨mem_univ c, h1.1, lt_of_lt_of_le h1.2 (min_le_left _ _)⟩
          exact le_trans (card_le_card hsub) (hinterval_le _ _ (by omega))

theorem arc_long_constr {s q t R : ℕ} (hs : 3 ≤ s) (hq : 0 < q) (ht : 0 < t)
    (hR : (min 3 q) * t ≤ R) (hcap : s ≤ 2 * q * t) :
    ArcFeasible s q t R := by
  classical
  have hmono : ∀ R₁, R₁ ≤ R → ArcFeasible s q t R₁ → ArcFeasible s q t R := by
    intro R₁ hR1 ⟨st, ln, hln, hfib⟩
    exact ⟨st, ln, fun j => ⟨le_trans (hln j).1 hR1, (hln j).2⟩, hfib⟩
  by_cases hq2 : q ≤ 2
  · have hcases : q = 1 ∨ q = 2 := by omega
    rcases hcases with rfl | rfl
    · apply hmono t (by simpa using hR)
      exact arc_short_constr hs (by omega) ht (by omega) (by simp; omega)
    · apply hmono (2 * t) (by simpa using hR)
      exact arc_short_constr hs (by omega) ht (le_refl _) (by simp; omega)
  · have hq3 : 3 ≤ q := by omega
    have h3t : 3 * t ≤ R := by simpa [min_eq_left hq3] using hR
    by_cases hs3t : s ≤ 3 * t
    · apply hmono t (by omega)
      apply arc_short_constr hs hq ht (by omega)
      simp only [min_self, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
      nlinarith
    · have h3t_lt_s : 3 * t < s := by omega
      let st : Fin q → ℕ := fun j =>
        if j.val = 0 then
          if (2 * q - 1) * t < s then (2 * q - 1) * t else 0
        else
          if (2 * j.val - 1) * t < s then (2 * j.val - 1) * t else 0
      let ln : Fin q → ℕ := fun j =>
        if j.val = 0 then
          if (2 * q - 1) * t < s then (s - (2 * q - 1) * t) + 2 * t else 2 * t
        else
          if (2 * j.val - 1) * t < s then min ((2 * j.val + 2) * t) s - (2 * j.val - 1) * t else 0
      have hln_ok : ∀ j, ln j ≤ R ∧ ln j < s := by
        intro j; dsimp only [ln]
        split_ifs with h0 h1 h2
        · have hdiff : s - (2 * q - 1) * t ≤ t := by
            have : (2 * q - 1) * t + t = 2 * q * t := by
              rw [← Nat.add_one_mul, show 2 * q - 1 + 1 = 2 * q by omega]
            omega
          exact ⟨by omega, by omega⟩
        · exact ⟨by omega, by omega⟩
        · have h3 : (2 * j.val + 2) * t = (2 * j.val - 1) * t + 3 * t := by
            rw [← Nat.add_mul]; congr 1; omega
          exact ⟨by omega, by omega⟩
        · exact ⟨Nat.zero_le R, by omega⟩
      have harc_blk : ∀ (j : Fin q) (c : Fin s),
          arc s (st j) (ln j) c ↔
            c.val / t = (2 * j.val + 2 * q - 1) % (2 * q) ∨
            c.val / t = 2 * j.val ∨
            c.val / t = 2 * j.val + 1 := by
        intro j c
        have hc := c.isLt
        have hblk_lt : c.val / t < 2 * q := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact lt_of_lt_of_le hc hcap)
        have hdiv_ge : (c.val / t) * t ≤ c.val := Nat.div_mul_le_self c.val t
        have hdiv_lt : c.val < (c.val / t + 1) * t := by
          rw [Nat.add_one_mul]
          have := Nat.div_add_mod c.val t
          have := Nat.mod_lt c.val ht
          nlinarith
        unfold arc; dsimp only [st, ln]
        by_cases hj0 : j.val = 0
        · rw [if_pos hj0, if_pos hj0, hj0]
          have hmod0 : (2 * 0 + 2 * q - 1) % (2 * q) = 2 * q - 1 := by
            rw [Nat.mul_zero, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [hmod0, Nat.mul_zero, Nat.zero_add]
          split_ifs with hwrap
          · rw [Nat.mod_eq_of_lt hwrap, cyc_sub_lt hc hwrap]
            split_ifs with hge
            · have hblk : c.val / t = 2 * q - 1 := by
                have hge1 : 2 * q - 1 ≤ c.val / t := (Nat.le_div_iff_mul_le ht).mpr hge
                omega
              have hlt1 : c.val - (2 * q - 1) * t < s - (2 * q - 1) * t + 2 * t := by omega
              simp [hlt1, hblk]
            · have hblk_ne : c.val / t ≠ 2 * q - 1 := by
                intro heq; rw [heq] at hdiv_ge; omega
              constructor
              · intro hlt1
                have hc2t : c.val < 2 * t := by omega
                have hlt2 : c.val / t < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hc2t)
                generalize hqdiv : c.val / t = d0 at hlt2 ⊢
                have h01 : d0 = 0 ∨ d0 = 1 := by omega
                rcases h01 with h0 | h1
                · exact Or.inr (Or.inl h0)
                · exact Or.inr (Or.inr h1)
              · rintro (h | h | h)
                · exact absurd h hblk_ne
                · rw [h] at hdiv_lt; simp at hdiv_lt; omega
                · rw [h] at hdiv_lt; simp only [Nat.reduceAdd] at hdiv_lt; omega
          · rw [Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hc]
            have hblk_ne : c.val / t ≠ 2 * q - 1 := by
              intro heq; rw [heq] at hdiv_ge; omega
            constructor
            · intro hlt1
              have hlt2 : c.val / t < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt1)
              generalize hqdiv : c.val / t = d0 at hlt2 ⊢
              have h01 : d0 = 0 ∨ d0 = 1 := by omega
              rcases h01 with h0 | h1
              · exact Or.inr (Or.inl h0)
              · exact Or.inr (Or.inr h1)
            · rintro (h | h | h)
              · exact absurd h hblk_ne
              · rw [h] at hdiv_lt; simp at hdiv_lt; omega
              · rw [h] at hdiv_lt; simp only [Nat.reduceAdd] at hdiv_lt; omega
        · rw [if_neg hj0, if_neg hj0]
          have hmodj : (2 * j.val + 2 * q - 1) % (2 * q) = 2 * j.val - 1 := by
            have : 2 * j.val + 2 * q - 1 = (2 * j.val - 1) + 2 * q := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmodj]
          split_ifs with hlt_s
          · rw [Nat.mod_eq_of_lt hlt_s, cyc_sub_lt hc hlt_s]
            have hcond : (if (2 * j.val - 1) * t ≤ c.val then c.val - (2 * j.val - 1) * t
                else c.val + s - (2 * j.val - 1) * t) < min ((2 * j.val + 2) * t) s - (2 * j.val - 1) * t ↔
                (2 * j.val - 1) * t ≤ c.val ∧ c.val < (2 * j.val + 2) * t := by
              split_ifs <;> omega
            rw [hcond]
            constructor
            · rintro ⟨hlo, hhi⟩
              have h1 : 2 * j.val - 1 ≤ c.val / t := (Nat.le_div_iff_mul_le ht).mpr hlo
              have h2 : c.val / t < 2 * j.val + 2 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
              omega
            · rintro (h | h | h) <;> rw [h] at hdiv_ge hdiv_lt
              · exact ⟨hdiv_ge, lt_of_lt_of_le hdiv_lt (Nat.mul_le_mul_right t (by omega))⟩
              · exact ⟨le_trans (Nat.mul_le_mul_right t (by omega)) hdiv_ge,
                       lt_of_lt_of_le hdiv_lt (Nat.mul_le_mul_right t (by omega))⟩
              · exact ⟨le_trans (Nat.mul_le_mul_right t (by omega)) hdiv_ge,
                       lt_of_lt_of_le hdiv_lt (Nat.mul_le_mul_right t (by omega))⟩
          · simp only [Nat.not_lt_zero, false_iff]
            rintro (h | h | h) <;> rw [h] at hdiv_ge
            · omega
            · have : (2 * j.val - 1) * t ≤ (2 * j.val) * t := Nat.mul_le_mul_right t (by omega); omega
            · have : (2 * j.val - 1) * t ≤ (2 * j.val + 1) * t := Nat.mul_le_mul_right t (by omega); omega
      refine ⟨st, ln, hln_ok, ?_⟩
      intro x
      by_cases hex : ∃ c0 : Fin s, ∀ j, x j = true ↔ arc s (st j) (ln j) c0
      · rcases hex with ⟨c0, hc0⟩
        have hsame_blk : ∀ c : Fin s, (∀ j, x j = true ↔ arc s (st j) (ln j) c) → c.val / t = c0.val / t := by
          intro c hc
          have hiff : ∀ j : Fin q, arc s (st j) (ln j) c ↔ arc s (st j) (ln j) c0 :=
            fun j => (hc j).symm.trans (hc0 j)
          let b1 := c.val / t
          let b2 := c0.val / t
          have hb1 : b1 < 2 * q := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact lt_of_lt_of_le c.isLt hcap)
          have hb2 : b2 < 2 * q := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact lt_of_lt_of_le c0.isLt hcap)
          have hmem_iff : ∀ j : Fin q,
              (b1 = (2 * j.val + 2 * q - 1) % (2 * q) ∨ b1 = 2 * j.val ∨ b1 = 2 * j.val + 1) ↔
              (b2 = (2 * j.val + 2 * q - 1) % (2 * q) ∨ b2 = 2 * j.val ∨ b2 = 2 * j.val + 1) := by
            intro j; exact (harc_blk j c).symm.trans ((hiff j).trans (harc_blk j c0))
          by_cases hpar1 : b1 % 2 = 0
          · let k : Fin q := ⟨b1 / 2, by omega⟩
            have hk_lt := k.isLt
            have hk_hit : b2 = (2 * k.val + 2 * q - 1) % (2 * q) ∨ b2 = 2 * k.val ∨ b2 = 2 * k.val + 1 :=
              (hmem_iff k).mp (Or.inr (Or.inl (by change b1 = 2 * (b1 / 2); omega)))
            have hnot_other : ∀ j : Fin q, j ≠ k →
                ¬ (b2 = (2 * j.val + 2 * q - 1) % (2 * q) ∨ b2 = 2 * j.val ∨ b2 = 2 * j.val + 1) := by
              intro j hne
              rw [← hmem_iff j]
              have hne_val : j.val ≠ k.val := fun h => hne (Fin.ext h)
              have hj_lt := j.isLt
              have hmod_odd : ((2 * j.val + 2 * q - 1) % (2 * q)) % 2 = 1 := by
                by_cases hj0 : j.val = 0
                · rw [hj0, Nat.mul_zero, Nat.zero_add, Nat.mod_eq_of_lt (show 2 * q - 1 < 2 * q by omega)]; omega
                · have hrew : 2 * j.val + 2 * q - 1 = (2 * j.val - 1) + 2 * q := by omega
                  rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (show 2 * j.val - 1 < 2 * q by omega)]; omega
              have hb1k : b1 = 2 * k.val := by change b1 = 2 * (b1 / 2); omega
              rintro (h | h | h) <;> omega
            rcases hk_hit with h | h | h
            · let jprev : Fin q := ⟨(k.val + q - 1) % q, Nat.mod_lt _ hq⟩
              have hne : jprev ≠ k := by
                intro heq; have := congrArg Fin.val heq
                dsimp only [jprev] at this
                rw [cyc_pred_lt hq hk_lt] at this
                split_ifs at this <;> omega
              exfalso; apply hnot_other jprev hne; right; right
              rw [h]; dsimp only [jprev]; rw [cyc_pred_lt hq hk_lt]
              split_ifs with hk0
              · rw [hk0, Nat.mul_zero, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
              · have : 2 * k.val + 2 * q - 1 = (2 * k.val - 1) + 2 * q := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
            · change b1 = b2; change b2 = 2 * (b1 / 2) at h; omega
            · let jnxt : Fin q := ⟨(k.val + 1) % q, Nat.mod_lt _ hq⟩
              have hne : jnxt ≠ k := by
                intro heq; have := congrArg Fin.val heq; dsimp only [jnxt] at this
                by_cases hlt : k.val + 1 < q
                · rw [Nat.mod_eq_of_lt hlt] at this; omega
                · have hql : k.val + 1 = q := by omega
                  rw [hql, Nat.mod_self] at this; omega
              exfalso; apply hnot_other jnxt hne; left
              rw [h]; dsimp only [jnxt]
              by_cases hlt : k.val + 1 < q
              · rw [Nat.mod_eq_of_lt hlt]
                have : 2 * (k.val + 1) + 2 * q - 1 = (2 * k.val + 1) + 2 * q := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              · have hk_last : k.val + 1 = q := by omega
                rw [hk_last, Nat.mod_self, Nat.mul_zero, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
          · let k : Fin q := ⟨b1 / 2, by omega⟩
            have hk_lt := k.isLt
            let jnxt : Fin q := ⟨(k.val + 1) % q, Nat.mod_lt _ hq⟩
            have h1 : b2 = (2 * k.val + 2 * q - 1) % (2 * q) ∨ b2 = 2 * k.val ∨ b2 = 2 * k.val + 1 :=
              (hmem_iff k).mp (Or.inr (Or.inr (by change b1 = 2 * (b1 / 2) + 1; omega)))
            have h2 : b2 = (2 * jnxt.val + 2 * q - 1) % (2 * q) ∨ b2 = 2 * jnxt.val ∨ b2 = 2 * jnxt.val + 1 := by
              apply (hmem_iff jnxt).mp; left
              dsimp only [jnxt]
              by_cases hlt : k.val + 1 < q
              · rw [Nat.mod_eq_of_lt hlt]
                have : 2 * (k.val + 1) + 2 * q - 1 = (2 * k.val + 1) + 2 * q := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                change b1 = 2 * (b1 / 2) + 1; omega
              · have hk_last : k.val + 1 = q := by omega
                rw [hk_last, Nat.mod_self, Nat.mul_zero, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
                change b1 = 2 * q - 1; change b1 / 2 + 1 = q at hk_last; omega
            have hmod_k : (2 * k.val + 2 * q - 1) % (2 * q) = if k.val = 0 then 2 * q - 1 else 2 * k.val - 1 := by
              split_ifs with hz
              · rw [hz, Nat.mul_zero, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
              · have : 2 * k.val + 2 * q - 1 = (2 * k.val - 1) + 2 * q := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hmod_jnxt : (2 * jnxt.val + 2 * q - 1) % (2 * q) = 2 * k.val + 1 := by
              dsimp only [jnxt]
              by_cases hlt : k.val + 1 < q
              · rw [Nat.mod_eq_of_lt hlt]
                have : 2 * (k.val + 1) + 2 * q - 1 = (2 * k.val + 1) + 2 * q := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              · have hk_last : k.val + 1 = q := by omega
                rw [hk_last, Nat.mod_self, Nat.mul_zero, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
            rw [hmod_k] at h1; rw [hmod_jnxt] at h2
            have hjnxt_val : jnxt.val = if k.val + 1 < q then k.val + 1 else 0 := by
              dsimp only [jnxt]; split_ifs with hlt
              · exact Nat.mod_eq_of_lt hlt
              · have : k.val + 1 = q := by omega
                rw [this, Nat.mod_self]
            rw [hjnxt_val] at h2
            change b1 = b2
            have hb1_eq : b1 = 2 * k.val + 1 := by change b1 = 2 * (b1 / 2) + 1; omega
            split_ifs at h1 h2 <;> omega
        let b0 := c0.val / t
        have hsub : Finset.univ.filter (fun c : Fin s => ∀ j, x j = true ↔ arc s (st j) (ln j) c) ⊆
            Finset.univ.filter (fun c : Fin s => b0 * t ≤ c.val ∧ c.val < b0 * t + t) := by
          intro c hc
          have heq := hsame_blk c (mem_filter.mp hc).2
          refine mem_filter.mpr ⟨mem_univ c, ?_, ?_⟩
          · dsimp only [b0]; rw [← heq]; exact Nat.div_mul_le_self c.val t
          · dsimp only [b0]; rw [← heq]
            have := Nat.div_add_mod c.val t
            have := Nat.mod_lt c.val ht
            nlinarith
        let f : Fin t ↪ ℕ := ⟨fun i => b0 * t + i.val, fun i₁ i₂ h => Fin.ext (by dsimp only at h; omega)⟩
        have himg_sub : (Finset.univ.filter (fun c : Fin s => b0 * t ≤ c.val ∧ c.val < b0 * t + t)).image Fin.val ⊆
            Finset.univ.map f := by
          intro n hn; rcases mem_image.mp hn with ⟨c, hc, rfl⟩
          have hc' := (mem_filter.mp hc).2
          exact mem_map.mpr ⟨⟨c.val - b0 * t, by omega⟩, mem_univ _, by change b0 * t + (c.val - b0 * t) = c.val; omega⟩
        have hcard := card_le_card himg_sub
        rw [card_image_of_injective _ Fin.val_injective, card_map, card_univ, Fintype.card_fin] at hcard
        exact le_trans (card_le_card hsub) hcard
      · have hemp' : Finset.univ.filter (fun c : Fin s => ∀ j, x j = true ↔ arc s (st j) (ln j) c) = ∅ :=
          filter_eq_empty_iff.mpr (fun c _ hc => hex ⟨c, hc⟩)
        rw [hemp', card_empty]; omega

end PEqualNP.Outside.L_lib_2682

theorem PEqualNP.Outside.L_lib_2682 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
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
  let Pair := J × J
  let hit := fun (c : J) (e : Pair) => e.1 ≠ e.2 ∧
    answers (false,c) (fun j => if j = e.1 then -1 else if j = e.2 then 1 else 0)
  let reach := fun (e : Pair) => min ((e.1.val+s-e.2.val)%s) ((e.2.val+s-e.1.val)%s)
  ∀ q t R : ℕ, 0 < q → 0 < t →
    let feasible := ∃ E : Fin q → Pair, (∀ j, reach (E j) ≤ R) ∧
      ∀ x : Fin q → Bool, (Finset.univ.filter (fun c : J =>
        ∀ j, (x j = true ↔ hit c (E j)))).card ≤ t
    let shortCap := t + q*(min R t) + (q/2)*(R-t)
    (R ≤ 2*t → (feasible ↔ s ≤ shortCap)) ∧
      ((min 3 q)*t ≤ R → (feasible ↔ s ≤ 2*q*t)) ∧
      (s = 2*q*t → (feasible ↔ (min 3 q)*t ≤ R))) := by
  classical
  open Finset in
  open PEqualNP.Outside.L_lib_2682 in
  intro s b l hs hb hl p D mesh C legal rim step hx vy around F V fits J W layout answers Pair hit reach q t R hq ht feasible shortCap
  have hf : PEqualNP.Outside.L_lib_2682.FitsChar l fits :=
    PEqualNP.Outside.L_lib_2682.fits_char s b l (by omega) hb hl
  have hans_iff : ∀ (c : Fin s) (w : Fin s → ℤ),
      answers (false, c) w ↔ PEqualNP.Outside.L_lib_2682.Adm2 l c w := by
    intro c w
    have h2589 := PEqualNP.Outside.L_lib_2682.answers_iff 1 l s (fun _ => s) (fun _ => by omega)
      fits hf (fun _ => 0) (fun a a' h => by fin_cases a; fin_cases a'; omega) (fun _ => by omega)
      (fun _ => c) (fun _ => w)
    have hrhs : (∀ a : Fin 1, PEqualNP.Outside.L_lib_2682.Adm2 l c w) ↔
        PEqualNP.Outside.L_lib_2682.Adm2 l c w := ⟨fun h => h 0, fun h _ => h⟩
    dsimp only [answers]
    rw [← hrhs, ← h2589]
    apply Iff.of_eq
    apply congrArg fits
    funext h
    simp only [Fin.sum_univ_one, Nat.zero_add]
    apply sum_congr rfl; intro j _
    simp only [Bool.false_eq_true, ↓reduceIte]
  have hhit_iff : ∀ (c : Fin s) (e : Pair),
      hit c e ↔ e.1 ≠ e.2 ∧
        0 < (c.val + s - e.2.val) % s ∧ (c.val + s - e.2.val) % s ≤ (e.1.val + s - e.2.val) % s := by
    intro c e
    dsimp only [hit]
    constructor
    · rintro ⟨hne, hans⟩
      refine ⟨hne, ?_⟩
      have hadm := (hans_iff c _).mp hans
      have heq_u : (fun j : Fin s => @ite ℤ (j = e.1) (Classical.propDecidable _) (-1)
          (@ite ℤ (j = e.2) (Classical.propDecidable _) 1 0)) =
        (fun j : Fin s => if j = e.1 then (-1 : ℤ) else if j = e.2 then 1 else 0) := by
        funext j; split_ifs <;> rfl
      rw [heq_u] at hadm
      exact (adm2_pair_iff hl e.1 e.2 c hne).mp hadm
    · rintro ⟨hne, h1, h2⟩
      refine ⟨hne, (hans_iff c _).mpr ?_⟩
      have heq_u : (fun j : Fin s => @ite ℤ (j = e.1) (Classical.propDecidable _) (-1)
          (@ite ℤ (j = e.2) (Classical.propDecidable _) 1 0)) =
        (fun j : Fin s => if j = e.1 then (-1 : ℤ) else if j = e.2 then 1 else 0) := by
        funext j; split_ifs <;> rfl
      rw [heq_u]
      exact (adm2_pair_iff hl e.1 e.2 c hne).mpr ⟨h1, h2⟩
  have hfeas_iff : feasible ↔ ArcFeasible s q t R := by
    constructor
    · rintro ⟨E, hreach, hfib⟩
      let flip : Fin q → Bool := fun j =>
        decide ((E j).1 ≠ (E j).2 ∧ ((E j).2.val + s - (E j).1.val) % s < ((E j).1.val + s - (E j).2.val) % s)
      let st : Fin q → ℕ := fun j =>
        if (E j).1 = (E j).2 then 0
        else if flip j = true then ((E j).1.val + 1) % s
        else ((E j).2.val + 1) % s
      let ln : Fin q → ℕ := fun j =>
        if (E j).1 = (E j).2 then 0
        else reach (E j)
      refine ⟨st, ln, ?_, ?_⟩
      · intro j
        dsimp only [ln]
        split_ifs with heq
        · exact ⟨Nat.zero_le R, by omega⟩
        · refine ⟨hreach j, ?_⟩
          have hsym := cyc_dist_symm (E j).1.isLt (E j).2.isLt (fun h => heq (Fin.ext h))
          dsimp only [reach]; omega
      · intro x
        let x' : Fin q → Bool := fun j => if flip j = true then !(x j) else x j
        have heq_filt : Finset.univ.filter (fun c : Fin s => ∀ j, x j = true ↔ arc s (st j) (ln j) c) =
            @Finset.filter (Fin s) (fun c : J => ∀ j, x' j = true ↔ hit c (E j)) (fun _ => Classical.propDecidable _) Finset.univ := by
          ext c
          simp only [mem_filter, mem_univ, true_and]
          apply forall_congr'; intro j
          rw [hhit_iff c (E j)]
          by_cases heq : (E j).1 = (E j).2
          · have hfl : flip j = false := by simp [flip, heq]
            have hst : st j = 0 := by simp [st, heq]
            have hln : ln j = 0 := by simp [ln, heq]
            simp [x', hfl, hst, hln, arc, heq]
          · by_cases hlt : ((E j).2.val + s - (E j).1.val) % s < ((E j).1.val + s - (E j).2.val) % s
            · have hfl : flip j = true := by simp [flip, heq, hlt]
              have hst : st j = ((E j).1.val + 1) % s := by simp [st, heq, hfl]
              have hln : ln j = ((E j).2.val + s - (E j).1.val) % s := by
                simp only [ln, if_neg heq, reach]; exact min_eq_right (le_of_lt hlt)
              rw [hst, hln, ← hit_iff_arc_pos (by omega) (E j).2 (E j).1 c (Ne.symm heq)]
              have hcomp := hit_complement (by omega) (E j).1 (E j).2 c heq
              dsimp only [x']; rw [if_pos hfl]
              cases x j <;> simp [heq, hcomp]
            · have hfl : flip j = false := by simp [flip, heq, hlt]
              have hst : st j = ((E j).2.val + 1) % s := by simp [st, heq, hfl]
              have hln : ln j = ((E j).1.val + s - (E j).2.val) % s := by
                simp only [ln, if_neg heq, reach]; exact min_eq_left (by omega)
              rw [hst, hln, ← hit_iff_arc_pos (by omega) (E j).1 (E j).2 c heq]
              dsimp only [x']; rw [if_neg (by simp [hfl])]
              simp [heq]
        rw [heq_filt]
        exact hfib x'
    · rintro ⟨st, ln, hln, hfib⟩
      let E : Fin q → Pair := fun j =>
        if ln j = 0 then (⟨0, by omega⟩, ⟨0, by omega⟩)
        else (⟨(st j % s + ln j - 1) % s, Nat.mod_lt _ (by omega)⟩,
              ⟨(st j % s + s - 1) % s, Nat.mod_lt _ (by omega)⟩)
      have hE_ne : ∀ j, ln j ≠ 0 → (E j).1 ≠ (E j).2 := by
        intro j h0 heq
        have hv : (st j % s + ln j - 1) % s = (st j % s + s - 1) % s := by
          simpa [E, h0] using congrArg Fin.val heq
        let st0 := st j % s
        have hst0 : st0 < s := Nat.mod_lt _ (by omega)
        have hlt := (hln j).2
        have hA : (st0 + ln j - 1) % s = if st0 + ln j - 1 < s then st0 + ln j - 1 else st0 + ln j - 1 - s := by
          split_ifs with h
          · exact Nat.mod_eq_of_lt h
          · have : st0 + ln j - 1 = (st0 + ln j - 1 - s) + s := by omega
            conv_lhs => rw [this]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hB : (st0 + s - 1) % s = if st0 = 0 then s - 1 else st0 - 1 := cyc_pred_lt (by omega) hst0
        rw [hA, hB] at hv
        split_ifs at hv <;> omega
      have hE_dist : ∀ j, ln j ≠ 0 → ((E j).1.val + s - (E j).2.val) % s = ln j := by
        intro j h0
        simp only [E, if_neg h0]
        let st0 := st j % s
        have hst0 : st0 < s := Nat.mod_lt _ (by omega)
        have hlt := (hln j).2
        have hA : (st0 + ln j - 1) % s = if st0 + ln j - 1 < s then st0 + ln j - 1 else st0 + ln j - 1 - s := by
          split_ifs with h
          · exact Nat.mod_eq_of_lt h
          · have : st0 + ln j - 1 = (st0 + ln j - 1 - s) + s := by omega
            conv_lhs => rw [this]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hB : (st0 + s - 1) % s = if st0 = 0 then s - 1 else st0 - 1 := cyc_pred_lt (by omega) hst0
        rw [cyc_sub_lt (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)), hA, hB]
        split_ifs <;> omega
      refine ⟨E, ?_, ?_⟩
      · intro j
        by_cases h0 : ln j = 0
        · simp [E, h0, reach]
        · dsimp only [reach]
          exact le_trans (min_le_left _ _) (by rw [hE_dist j h0]; exact (hln j).1)
      · intro x
        have heq_filt : @Finset.filter (Fin s) (fun c : J => ∀ j, x j = true ↔ hit c (E j)) (fun _ => Classical.propDecidable _) Finset.univ =
            Finset.univ.filter (fun c : Fin s => ∀ j, x j = true ↔ arc s (st j) (ln j) c) := by
          ext c
          simp only [mem_filter, mem_univ, true_and]
          apply forall_congr'; intro j
          rw [hhit_iff c (E j)]
          by_cases h0 : ln j = 0
          · simp [E, h0, arc]
          · have hne := hE_ne j h0
            rw [and_iff_right hne, hit_iff_arc_pos (by omega) (E j).1 (E j).2 c hne, hE_dist j h0]
            have hst_eq : ((E j).2.val + 1) % s = st j % s := by
              simp only [E, if_neg h0]
              let st0 := st j % s
              have hst0 : st0 < s := Nat.mod_lt _ (by omega)
              change ((st0 + s - 1) % s + 1) % s = st0
              rw [cyc_pred_lt (by omega) hst0]
              split_ifs with hz
              · rw [hz, Nat.sub_add_cancel (by omega), Nat.mod_self]
              · rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hst0]
            rw [hst_eq]; simp only [arc, Nat.mod_mod]
        rw [heq_filt]
        exact hfib x
  rw [hfeas_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro hR
    exact ⟨arc_short_ub (by omega) hq ht hR, arc_short_constr hs hq ht hR⟩
  · intro hR
    exact ⟨fun hf' => (arc_general_ub_and_tight (by omega) hq ht hf').1,
           arc_long_constr hs hq ht hR⟩
  · intro hs_eq
    exact ⟨fun hf' => (arc_general_ub_and_tight (by omega) hq ht hf').2 hs_eq,
           fun hR => arc_long_constr hs hq ht hR (le_of_eq hs_eq)⟩
