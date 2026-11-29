import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2447.Geo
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

end PEqualNP.Outside.L_lib_2447.Geo

namespace PEqualNP.Outside.L_lib_2447.Geo.General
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

end PEqualNP.Outside.L_lib_2447.Geo.General

namespace PEqualNP.Outside.L_lib_2447.Geo.Several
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

end PEqualNP.Outside.L_lib_2447.Geo.Several

namespace PEqualNP.Outside.L_lib_2447
open PEqualNP.Outside.L_lib_2447.Geo PEqualNP.Outside.L_lib_2447.Geo.General PEqualNP.Outside.L_lib_2447.Geo.Several in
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
end PEqualNP.Outside.L_lib_2447

namespace PEqualNP.Outside.L_lib_2447.Bld

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (Monotone2)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack)

abbrev Sig (N : Nat) := (Fin N → Bool) → Bool

def Scheduled (N k : Nat) (S : Set (Sig N)) : Prop :=
  ∃ gs : List Gate, gs.length = k ∧ ReadsBack N ⟨gs, 0⟩ ∧ Monotone2 ⟨gs, 0⟩ ∧
    ∀ f ∈ S, ∃ i : Nat, i < N + k ∧
      ∀ x : Fin N → Bool, ((Circuit.mk gs 0).wires (List.ofFn x)).getD i false = f x

theorem wireLength (C : Circuit) (w : List Bool) :
    (C.wires w).length = w.length + C.gates.length := by
  rcases C with ⟨gs, out⟩
  change (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    w).length = w.length + gs.length
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

def inputSig (N : Nat) (i : Fin N) : Sig N := fun x => x i

theorem start (N : Nat) : Scheduled N 0 (Set.range (inputSig N)) := by
  refine ⟨[], rfl, ?_, ?_, ?_⟩
  · simp [ReadsBack]
  · simp [Monotone2]
  · intro a ha
    obtain ⟨i, rfl⟩ := Set.mem_range.mp ha
    refine ⟨i.val, by simp, fun x => ?_⟩
    change (List.ofFn x).getD i.val false = x i
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

theorem restrict {N k : Nat} {S T : Set (Sig N)}
    (h : Scheduled N k S) (hsub : T ⊆ S) : Scheduled N k T := by
  obtain ⟨gs, hs, hr, hf, hw⟩ := h
  exact ⟨gs, hs, hr, hf, fun a ha => hw a (hsub ha)⟩

theorem realizeDeps {N k : Nat} {S : Set (Sig N)} {gs : List Gate}
    (hw : ∀ a ∈ S, ∃ i : Nat, i < N + k ∧
      ∀ x : Fin N → Bool, ((Circuit.mk gs 0).wires (List.ofFn x)).getD i false = a x)
    (deps : List (Sig N)) (hdeps : ∀ a ∈ deps, a ∈ S) :
    ∃ is : List Nat, is.length = deps.length ∧ (∀ i ∈ is, i < N + k) ∧
      ∀ x : Fin N → Bool,
        is.map (fun i => ((Circuit.mk gs 0).wires (List.ofFn x)).getD i false) =
          deps.map (fun a => a x) := by
  induction deps with
  | nil => exact ⟨[], rfl, by simp, by simp⟩
  | cons a deps ih =>
    obtain ⟨i, hi, hval⟩ := hw a (hdeps a List.mem_cons_self)
    obtain ⟨is, hlen, hbound, hvals⟩ := ih (fun b hb => hdeps b (List.mem_cons_of_mem a hb))
    refine ⟨i :: is, by simp [hlen], ?_, fun x => ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hi
      · exact hbound j hj
    · simp only [List.map_cons, hval x, hvals x]

theorem push {N k : Nat} {S : Set (Sig N)}
    (h : Scheduled N k S) (op : GateOp) (deps : List (Sig N)) (out : Sig N)
    (hop : op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    (hlen : deps.length ≤ 2) (hdeps : ∀ a ∈ deps, a ∈ S)
    (hval : ∀ x, out x = op.eval (deps.map fun a => a x)) :
    Scheduled N (k + 1) (insert out S) := by
  obtain ⟨gs, hgs, hr, hf, hw⟩ := h
  obtain ⟨is, his, hbound, hvalues⟩ := realizeDeps hw deps hdeps
  let g : Gate := ⟨op, is⟩
  have hlength (x : Fin N → Bool) :
      ((Circuit.mk gs 0).wires (List.ofFn x)).length = N + k := by
    rw [wireLength]
    simpa using congrArg (N + ·) hgs
  have hsnoc (x : Fin N → Bool) :
      (Circuit.mk (gs ++ [g]) 0).wires (List.ofFn x) =
        (Circuit.mk gs 0).wires (List.ofFn x) ++ [out x] := by
    simp only [Circuit.wires, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (Circuit.mk gs 0).wires (List.ofFn x) ++
      [op.eval (is.map fun i => ((Circuit.mk gs 0).wires (List.ofFn x)).getD i false)] =
        (Circuit.mk gs 0).wires (List.ofFn x) ++ [out x]
    rw [hvalues x, hval x]
  refine ⟨gs ++ [g], by simp [hgs], ?_, ?_, ?_⟩
  · intro j hj i hi
    change j < (gs ++ [g]).length at hj
    change i ∈ ((gs ++ [g]).getD j ⟨GateOp.or, []⟩).inputs at hi
    by_cases hj' : j < gs.length
    · rw [List.getD_append _ _ _ _ hj'] at hi
      exact hr j hj' i hi
    · have heq : j = gs.length := by
        simp only [List.length_append, List.length_singleton] at hj
        omega
      subst j
      rw [List.getD_append_right _ _ _ _ le_rfl] at hi
      have hi' : i ∈ is := by simpa [g] using hi
      simpa [hgs] using hbound i hi'
  · intro g' hg'
    change g' ∈ gs ++ [g] at hg'
    rcases List.mem_append.mp hg' with hg' | hg'
    · exact hf g' hg'
    · have heq : g' = g := List.mem_singleton.mp hg'
      subst g'
      refine ⟨hop, ?_⟩
      change is.length ≤ 2
      simpa only [his] using hlen
  · intro a ha
    rcases Set.mem_insert_iff.mp ha with rfl | ha
    · refine ⟨N + k, by omega, fun x => ?_⟩
      rw [hsnoc x, List.getD_append_right _ _ _ _ (by simp [hlength x])]
      simp [hlength x]
    · obtain ⟨i, hi, hval'⟩ := hw a ha
      refine ⟨i, by omega, fun x => ?_⟩
      rw [hsnoc x, List.getD_append _ _ _ _ (by simpa [hlength x] using hi), hval' x]

variable {N : Nat}

def BuildN (A B : Set (Sig N)) (b : Nat) : Prop :=
  ∀ m S, Scheduled N m S → A ⊆ S → ∃ c ≤ b, Scheduled N (m + c) (S ∪ B)

theorem idle {A B : Set (Sig N)} (h : B ⊆ A) : BuildN A B 0 := by
  intro m S HS hA
  refine ⟨0, Nat.le_refl _, ?_⟩
  simpa [Set.union_eq_left.mpr (h.trans hA)] using HS

theorem relax {A B C D : Set (Sig N)} {b d : Nat}
    (H : BuildN A B b) (hA : A ⊆ C) (hB : D ⊆ B) (h : b ≤ d) : BuildN C D d := by
  intro m S HS hC
  obtain ⟨c, hc, HS'⟩ := H _ _ HS (hA.trans hC)
  exact ⟨c, hc.trans h, restrict HS' (Set.union_subset_union le_rfl hB)⟩

theorem seq {A B C : Set (Sig N)} {b c : Nat}
    (H : BuildN A B b) (J : BuildN (A ∪ B) C c) : BuildN A (B ∪ C) (b + c) := by
  intro m S HS hA
  obtain ⟨d, hd, K⟩ := H _ _ HS hA
  obtain ⟨e, he, K'⟩ := J _ _ K (Set.union_subset_union hA le_rfl)
  exact ⟨d + e, Nat.add_le_add hd he, by simpa [Nat.add_assoc, Set.union_assoc] using K'⟩

theorem one {A : Set (Sig N)} (op : GateOp) (deps : List (Sig N))
    (hop : op ∈ ({GateOp.and, GateOp.or} : Set GateOp)) (hlen : deps.length ≤ 2)
    (hd : ∀ g ∈ deps, g ∈ A) (f : Sig N)
    (hv : ∀ x, f x = op.eval (deps.map fun g => g x)) :
    BuildN A {f} 1 := by
  intro m S HS hA
  refine ⟨1, le_rfl, ?_⟩
  have h := push HS op deps f hop hlen (fun g hg => hA (hd g hg)) hv
  rw [Set.insert_eq] at h
  exact restrict h (by intro g hg; exact hg.elim Or.inr Or.inl)

def ban (f g : Sig N) : Sig N := fun x => f x && g x
def bor (f g : Sig N) : Sig N := fun x => f x || g x

theorem andG {A : Set (Sig N)} {f g : Sig N} (hf : f ∈ A) (hg : g ∈ A) :
    BuildN A {ban f g} 1 :=
  one .and [f, g] (by simp) (by simp) (by simpa using And.intro hf hg) (ban f g)
    (by simp [GateOp.eval, ban])

theorem orG {A : Set (Sig N)} {f g : Sig N} (hf : f ∈ A) (hg : g ∈ A) :
    BuildN A {bor f g} 1 :=
  one .or [f, g] (by simp) (by simp) (by simpa using And.intro hf hg) (bor f g)
    (by simp [GateOp.eval, bor])

theorem constG {A : Set (Sig N)} (b : Bool) : BuildN A {fun _ => b} 1 := by
  cases b
  · exact one .or [] (by simp) (by simp) (by simp) (fun _ => false) (by intro; rfl)
  · exact one .and [] (by simp) (by simp) (by simp) (fun _ => true) (by intro; rfl)

theorem listBuild {α : Type*} {A : Set (Sig N)} (xs : List α)
    (F : α → Sig N) (c : Nat) (H : ∀ a ∈ xs, BuildN A {F a} c) :
    BuildN A {f | ∃ a ∈ xs, f = F a} (xs.length * c) := by
  induction xs with
  | nil =>
    exact relax (idle (A := A) (B := ∅) (by simp)) le_rfl (by simp) (by simp)
  | cons a xs ih =>
    have h1 := H a List.mem_cons_self
    have h2 := ih (fun b hb => H b (List.mem_cons_of_mem a hb))
    have h2' := relax h2 (C := A ∪ {F a}) Set.subset_union_left le_rfl le_rfl
    refine relax (seq h1 h2') le_rfl ?_ ?_
    · rintro f ⟨b, hb, rfl⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl rfl
      · exact Or.inr ⟨b, hb, rfl⟩
    · simp only [List.length_cons]
      rw [Nat.succ_mul xs.length, Nat.add_comm]

theorem univBuild {α : Type*} [Fintype α] {A : Set (Sig N)}
    (F : α → Sig N) (c : Nat) (H : ∀ a, BuildN A {F a} c) :
    BuildN A (Set.range F) (Fintype.card α * c) := by
  have h := listBuild (Finset.univ : Finset α).toList F c (fun a _ => H a)
  rw [Finset.length_toList, Finset.card_univ] at h
  refine relax h le_rfl ?_ le_rfl
  rintro _ ⟨a, rfl⟩
  exact ⟨a, by simp, rfl⟩

def allSig (gs : List (Sig N)) : Sig N := fun x => gs.all (fun g => g x)

theorem chainG {A : Set (Sig N)} (hT : (fun _ => true) ∈ A) :
    ∀ gs : List (Sig N), (∀ g ∈ gs, g ∈ A) → BuildN A {allSig gs} gs.length := by
  intro gs
  induction gs with
  | nil =>
    intro _
    refine idle ?_
    intro f hf
    rw [Set.mem_singleton_iff.mp hf]
    exact hT
  | cons g gs ih =>
    intro hg
    have h1 := ih (fun h hh => hg h (List.mem_cons_of_mem g hh))
    have h2 := andG (A := A ∪ {allSig gs}) (f := g) (g := allSig gs)
      (Or.inl (hg g List.mem_cons_self)) (Or.inr rfl)
    refine relax (seq h1 h2) le_rfl ?_ (by simp)
    intro f hf
    rw [Set.mem_singleton_iff.mp hf]
    right
    show allSig (g :: gs) = ban g (allSig gs)
    funext x
    simp [allSig, ban]

end PEqualNP.Outside.L_lib_2447.Bld

namespace PEqualNP.Outside.L_lib_2447

section Abs
variable {V : Type} [Fintype V] [DecidableEq V]

def Up (E : V → V → Prop) (P : V → Bool) : Prop :=
  ∀ p q, P p = true → E q p → P q = true

def Ok (E : V → V → Prop) (W : V → ℤ) : Prop :=
  (∑ v, W v) = 0 ∧ ∀ P : V → Bool, Up E P → (∑ v, if P v = true then W v else 0) ≤ 0

def tr (W : V → ℤ) (q p : V) : V → ℤ :=
  fun v => W v + (if v = q then 1 else 0) + (if v = p then -1 else 0)

theorem sum_ind (P : V → Bool) (W : V → ℤ) (q : V) (c : ℤ) :
    (∑ v, if P v = true then (W v + (if v = q then c else 0)) else 0) =
      (∑ v, if P v = true then W v else 0) + (if P q = true then c else 0) := by
  have e : ∀ v, (if P v = true then (W v + (if v = q then c else 0)) else 0) =
      (if P v = true then W v else 0) + (if v = q then (if P q = true then c else 0) else 0) := by
    intro v
    by_cases h1 : v = q
    · subst h1
      by_cases hv : P v = true <;> simp [hv]
    · by_cases hv : P v = true <;> simp [hv, h1]
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem sum_tr (P : V → Bool) (W : V → ℤ) (q p : V) :
    (∑ v, if P v = true then tr W q p v else 0) =
      (∑ v, if P v = true then W v else 0) + (if P q = true then 1 else 0) +
        (if P p = true then -1 else 0) := by
  unfold tr
  rw [sum_ind P (fun v => W v + (if v = q then 1 else 0)) p (-1), sum_ind P W q 1]

theorem sum_tr_all (W : V → ℤ) (q p : V) : (∑ v, tr W q p v) = ∑ v, W v := by
  unfold tr
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

theorem ok_sound (E : V → V → Prop) (W : V → ℤ) (h : Ok E W) (q p : V) (hE : E q p) :
    Ok E (tr W p q) := by
  refine ⟨by rw [sum_tr_all]; exact h.1, fun P hP => ?_⟩
  rw [sum_tr]
  have h2 := h.2 P hP
  have hpq : P p = true → P q = true := fun hp => hP p q hp hE
  by_cases hp : P p = true
  · rw [if_pos hp, if_pos (hpq hp)]; omega
  · rw [if_neg hp]; split_ifs <;> omega

theorem ok_pos (E : V → V → Prop) (hN : ∀ q p r, E q p → E p r → False) (W : V → ℤ)
    (h : Ok E W) (p : V) (hp : 0 < W p) : ∃ q, E q p ∧ W q < 0 := by
  classical
  by_contra hc
  have hall : ∀ q, E q p → 0 ≤ W q := by
    intro q hq
    by_contra hlt
    exact hc ⟨q, hq, by omega⟩
  have hup : Up E (fun v => decide (v = p ∨ E v p)) := by
    intro p' q' hp' hq'
    simp only [decide_eq_true_eq] at hp' ⊢
    rcases hp' with rfl | hp'
    · exact Or.inr hq'
    · exact (hN _ _ _ hq' hp').elim
  have h2 := h.2 _ hup
  have key : ∑ v, (if v = p then W p else 0) ≤
      ∑ v, if decide (v = p ∨ E v p) = true then W v else 0 := by
    refine Finset.sum_le_sum (fun v _ => ?_)
    by_cases h1 : v = p
    · subst h1; simp
    · by_cases h2' : E v p
      · simpa [h1, h2'] using hall v h2'
      · simp [h1, h2']
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at key
  omega

theorem ok_neg (E : V → V → Prop) (hN : ∀ q p r, E q p → E p r → False) (W : V → ℤ)
    (h : Ok E W) (q : V) (hq : W q < 0) : ∃ p, E q p ∧ 0 < W p := by
  classical
  by_contra hc
  have hall : ∀ p, E q p → W p ≤ 0 := by
    intro p hp
    by_contra hlt
    exact hc ⟨p, hp, by omega⟩
  have hup : Up E (fun v => decide (¬ (v = q ∨ E q v))) := by
    intro p' q' hp' hq'
    simp only [decide_eq_true_eq] at hp' ⊢
    intro hh
    rcases hh with rfl | hh
    · exact hp' (Or.inr hq')
    · exact hN _ _ _ hh hq'
  have h2 := h.2 _ hup
  have h1 := h.1
  have key : ∑ v, (W v - (if v = q then W q else 0)) ≤
      ∑ v, if decide (¬ (v = q ∨ E q v)) = true then W v else 0 := by
    refine Finset.sum_le_sum (fun v _ => ?_)
    by_cases h1 : v = q
    · subst h1; simp
    · by_cases h2' : E q v
      · simpa [h1, h2'] using hall v h2'
      · simp [h1, h2']
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at key
  omega

theorem ok_complete (E : V → V → Prop) (hN : ∀ q p r, E q p → E p r → False) (W : V → ℤ)
    (h : Ok E W) (q p : V) (hq : W q < 0) (hp : 0 < W p)
    (H : ∀ q' p', E q' p → E q p' → W q' < 0 → 0 < W p' → q' ≠ q → p' ≠ p → E q' p') :
    Ok E (tr W q p) := by
  classical
  refine ⟨by rw [sum_tr_all]; exact h.1, fun P hP => ?_⟩
  rw [sum_tr]
  have h2 := h.2 P hP
  by_cases hPq : P q = true
  swap
  · rw [if_neg hPq]; split_ifs <;> omega
  by_cases hPp : P p = true
  · rw [if_pos hPq, if_pos hPp]; omega
  rw [if_pos hPq, if_neg hPp]
  by_contra hcon
  have h0 : 0 ≤ ∑ v, if P v = true then W v else 0 := by omega
  have ex1 : ∃ q', P q' ≠ true ∧ E q' p ∧ W q' < 0 := by
    by_contra hno
    have hall : ∀ v, P v ≠ true → E v p → 0 ≤ W v := by
      intro v hv he
      by_contra hlt
      exact hno ⟨v, hv, he, by omega⟩
    have hup : Up E (fun v => P v || decide (v = p ∨ E v p)) := by
      intro p' q' hp' hq'
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hp' ⊢
      rcases hp' with hp' | rfl | hp'
      · exact Or.inl (hP p' q' hp' hq')
      · exact Or.inr (Or.inr hq')
      · exact (hN _ _ _ hq' hp').elim
    have h3 := h.2 _ hup
    have key : ∑ v, ((if P v = true then W v else 0) + (if v = p then W p else 0)) ≤
        ∑ v, if (P v || decide (v = p ∨ E v p)) = true then W v else 0 := by
      refine Finset.sum_le_sum (fun v _ => ?_)
      by_cases hv : P v = true
      · have hne : v ≠ p := fun hh => hPp (hh ▸ hv)
        simp [hv, hne]
      · by_cases h1 : v = p
        · subst h1; simp [hv]
        · by_cases h2' : E v p
          · simpa [hv, h1, h2'] using hall v hv h2'
          · simp [hv, h1, h2']
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at key
    omega
  have ex2 : ∃ p', P p' = true ∧ E q p' ∧ 0 < W p' := by
    by_contra hno
    have hall : ∀ v, P v = true → E q v → W v ≤ 0 := by
      intro v hv he
      by_contra hlt
      exact hno ⟨v, hv, he, by omega⟩
    have hup : Up E (fun v => P v && decide (¬ (v = q ∨ E q v))) := by
      intro p' q' hp' hq'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp' ⊢
      refine ⟨hP p' q' hp'.1 hq', fun hh => ?_⟩
      rcases hh with rfl | hh
      · exact hp'.2 (Or.inr hq')
      · exact hN _ _ _ hh hq'
    have h3 := h.2 _ hup
    have key : ∑ v, ((if P v = true then W v else 0) - (if v = q then W q else 0)) ≤
        ∑ v, if (P v && decide (¬ (v = q ∨ E q v))) = true then W v else 0 := by
      refine Finset.sum_le_sum (fun v _ => ?_)
      by_cases hv : P v = true
      · by_cases h1 : v = q
        · subst h1; simp [hv]
        · by_cases h2' : E q v
          · simpa [hv, h1, h2'] using hall v hv h2'
          · simp [hv, h1, h2']
      · have hne : v ≠ q := fun hh => hv (hh ▸ hPq)
        simp [hv, hne]
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at key
    omega
  obtain ⟨q', hq'1, hq'2, hq'3⟩ := ex1
  obtain ⟨p', hp'1, hp'2, hp'3⟩ := ex2
  have hne1 : q' ≠ q := fun hh => hq'1 (hh ▸ hPq)
  have hne2 : p' ≠ p := fun hh => hPp (hh ▸ hp'1)
  exact hq'1 (hP p' q' hp'1 (H q' p' hq'2 hp'2 hq'3 hp'3 hne1 hne2))

end Abs

structure Reg (d1 d2 : ℕ → ℕ → Prop) : Prop where
  x1 : ∀ i t j r, i < t → j < r → d1 i r → d1 t j → d1 i j ∧ d1 t r
  x2 : ∀ i t j r, i < t → j < r → d2 i r → d2 t j → d2 i j ∧ d2 t r
  x3 : ∀ i t j r, i < t → j < r → d1 i r → d2 t j → False
  x4 : ∀ i t j r, i < t → j < r → d2 i r → d1 t j → False
  na : ∀ i j r, d1 i j → d2 i r → False
  nc : ∀ i t j, d1 i j → d2 t j → False

def Ed {m n : ℕ} (d1 d2 : ℕ → ℕ → Prop) : Fin m ⊕ Fin n → Fin m ⊕ Fin n → Prop
  | Sum.inl i, Sum.inr j => d1 i.val j.val
  | Sum.inr j, Sum.inl i => d2 i.val j.val
  | Sum.inl _, Sum.inl _ => False
  | Sum.inr _, Sum.inr _ => False

abbrev St4 := ℕ × ℕ × ℕ × ℕ

section DP
variable {m n K : ℕ} {d1 d2 : ℕ → ℕ → Prop}

theorem ed_n2 (hR : Reg d1 d2) : ∀ q p r : Fin m ⊕ Fin n,
    Ed d1 d2 q p → Ed d1 d2 p r → False := by
  intro q p r h1 h2
  rcases q with i | j <;> rcases p with i' | j' <;> rcases r with i'' | j'' <;>
    simp only [Ed] at h1 h2
  · exact hR.nc _ _ _ h1 h2
  · exact hR.na _ _ _ h2 h1

theorem ed_to_inr {q : Fin m ⊕ Fin n} {j : Fin n} (h : Ed d1 d2 q (Sum.inr j)) :
    ∃ t : Fin m, q = Sum.inl t ∧ d1 t.val j.val := by
  rcases q with t | r
  · exact ⟨t, rfl, h⟩
  · exact (h : False).elim

theorem ed_to_inl {q : Fin m ⊕ Fin n} {i : Fin m} (h : Ed d1 d2 q (Sum.inl i)) :
    ∃ r : Fin n, q = Sum.inr r ∧ d2 i.val r.val := by
  rcases q with t | r
  · exact (h : False).elim
  · exact ⟨r, rfl, h⟩

theorem ed_from_inl {p : Fin m ⊕ Fin n} {i : Fin m} (h : Ed d1 d2 (Sum.inl i) p) :
    ∃ r : Fin n, p = Sum.inr r ∧ d1 i.val r.val := by
  rcases p with t | r
  · exact (h : False).elim
  · exact ⟨r, rfl, h⟩

theorem ed_from_inr {p : Fin m ⊕ Fin n} {j : Fin n} (h : Ed d1 d2 (Sum.inr j) p) :
    ∃ t : Fin m, p = Sum.inl t ∧ d2 t.val j.val := by
  rcases p with t | r
  · exact ⟨t, rfl, h⟩
  · exact (h : False).elim

theorem edge_exists (hR : Reg d1 d2) (W : Fin m ⊕ Fin n → ℤ)
    (hW : Ok (Ed d1 d2) W) (i : Fin m) (j : Fin n)
    (hsa : ∀ t : Fin m, t.val < i.val → W (Sum.inl t) = 0)
    (hsc : ∀ r : Fin n, r.val < j.val → W (Sum.inr r) = 0)
    (ha : W (Sum.inl i) ≠ 0) (hc : W (Sum.inr j) ≠ 0) :
    (W (Sum.inl i) < 0 ∧ 0 < W (Sum.inr j) ∧ d1 i.val j.val) ∨
      (0 < W (Sum.inl i) ∧ W (Sum.inr j) < 0 ∧ d2 i.val j.val) := by
  have hN := ed_n2 (m := m) (n := n) hR
  rcases lt_or_gt_of_ne hc with hcn | hcp
  ·
    obtain ⟨p, hp1, hp2⟩ := ok_neg _ hN W hW _ hcn
    obtain ⟨t, rfl, ht⟩ := ed_from_inr hp1
    have hti : i.val ≤ t.val := by
      by_contra hlt
      have := hsa t (by omega)
      omega
    rcases Nat.eq_or_lt_of_le hti with heq | hlt
    · have : t = i := Fin.ext heq.symm
      subst this
      exact Or.inr ⟨hp2, hcn, ht⟩
    · rcases lt_or_gt_of_ne ha with han | hap
      · obtain ⟨p, hp1', hp2'⟩ := ok_neg _ hN W hW _ han
        obtain ⟨r, rfl, hr⟩ := ed_from_inl hp1'
        have hrj : j.val ≤ r.val := by
          by_contra hlt'
          have := hsc r (by omega)
          omega
        rcases Nat.eq_or_lt_of_le hrj with heq' | hlt'
        · have : r = j := Fin.ext heq'.symm
          subst this
          omega
        · exact (hR.x3 _ _ _ _ hlt hlt' hr ht).elim
      · obtain ⟨q, hq1, hq2⟩ := ok_pos _ hN W hW _ hap
        obtain ⟨r, rfl, hr⟩ := ed_to_inl hq1
        have hrj : j.val ≤ r.val := by
          by_contra hlt'
          have := hsc r (by omega)
          omega
        rcases Nat.eq_or_lt_of_le hrj with heq' | hlt'
        · have : r = j := Fin.ext heq'.symm
          subst this
          exact Or.inr ⟨hap, hcn, hr⟩
        · exact Or.inr ⟨hap, hcn, (hR.x2 _ _ _ _ hlt hlt' hr ht).1⟩
  · obtain ⟨q, hq1, hq2⟩ := ok_pos _ hN W hW _ hcp
    obtain ⟨t, rfl, ht⟩ := ed_to_inr hq1
    have hti : i.val ≤ t.val := by
      by_contra hlt
      have := hsa t (by omega)
      omega
    rcases Nat.eq_or_lt_of_le hti with heq | hlt
    · have : t = i := Fin.ext heq.symm
      subst this
      exact Or.inl ⟨hq2, hcp, ht⟩
    · rcases lt_or_gt_of_ne ha with han | hap
      · obtain ⟨p, hp1', hp2'⟩ := ok_neg _ hN W hW _ han
        obtain ⟨r, rfl, hr⟩ := ed_from_inl hp1'
        have hrj : j.val ≤ r.val := by
          by_contra hlt'
          have := hsc r (by omega)
          omega
        rcases Nat.eq_or_lt_of_le hrj with heq' | hlt'
        · have : r = j := Fin.ext heq'.symm
          subst this
          exact Or.inl ⟨han, hcp, hr⟩
        · exact Or.inl ⟨han, hcp, (hR.x1 _ _ _ _ hlt hlt' hr ht).1⟩
      · obtain ⟨q, hq1', hq2'⟩ := ok_pos _ hN W hW _ hap
        obtain ⟨r, rfl, hr⟩ := ed_to_inl hq1'
        have hrj : j.val ≤ r.val := by
          by_contra hlt'
          have := hsc r (by omega)
          omega
        rcases Nat.eq_or_lt_of_le hrj with heq' | hlt'
        · have : r = j := Fin.ext heq'.symm
          subst this
          omega
        · exact (hR.x4 _ _ _ _ hlt hlt' hr ht).elim

inductive Step (m n K : ℕ) (d1 d2 : ℕ → ℕ → Prop) (MA MB : ℕ → ℕ → Prop) : St4 → St4 → Prop
  | cA (i j X Y : ℕ) : i < m → MA i X → Step m n K d1 d2 MA MB (i, j, X, Y) (i + 1, j, K, Y)
  | cB (i j X Y : ℕ) : j < n → MB j Y → Step m n K d1 d2 MA MB (i, j, X, Y) (i, j + 1, X, K)
  | t1 (i j X Y : ℕ) : i < m → j < n → d1 i j → X + 1 ≤ K → K ≤ Y → Y + 1 ≤ 2 * K →
      Step m n K d1 d2 MA MB (i, j, X + 1, Y) (i, j, X, Y + 1)
  | t2 (i j X Y : ℕ) : i < m → j < n → d2 i j → K ≤ X → X + 1 ≤ 2 * K → Y + 1 ≤ K →
      Step m n K d1 d2 MA MB (i, j, X, Y + 1) (i, j, X + 1, Y)

abbrev Run (m n K : ℕ) (d1 d2 : ℕ → ℕ → Prop) (MA MB : ℕ → ℕ → Prop) : St4 → St4 → Prop :=
  Relation.ReflTransGen (Step m n K d1 d2 MA MB)

def Res {m n : ℕ} (K : ℕ) (s : St4) (U V : ℕ → ℕ) : Fin m ⊕ Fin n → ℤ
  | Sum.inl t => if t.val < s.1 then 0 else if t.val = s.1 then (U t.val : ℤ) - (s.2.2.1 : ℤ)
      else (U t.val : ℤ) - (K : ℤ)
  | Sum.inr r => if r.val < s.2.1 then 0 else if r.val = s.2.1 then (V r.val : ℤ) - (s.2.2.2 : ℤ)
      else (V r.val : ℤ) - (K : ℤ)

theorem res_cA {U V : ℕ → ℕ} (i j X Y : ℕ) (hX : X = U i) :
    (Res K (i, j, X, Y) U V : Fin m ⊕ Fin n → ℤ) = Res K (i + 1, j, K, Y) U V := by
  funext v
  rcases v with t | r
  · simp only [Res]
    split_ifs with h1 h2 h3 h4 <;> first | rfl | (exfalso; omega) | (subst hX; rw [h3]; simp) | (subst hX; rw [h2]; simp) | (subst hX; simp_all)
  · rfl

theorem res_cB {U V : ℕ → ℕ} (i j X Y : ℕ) (hY : Y = V j) :
    (Res K (i, j, X, Y) U V : Fin m ⊕ Fin n → ℤ) = Res K (i, j + 1, X, K) U V := by
  funext v
  rcases v with t | r
  · rfl
  · simp only [Res]
    split_ifs with h1 h2 h3 h4 <;> first | rfl | (exfalso; omega) | (subst hY; rw [h3]; simp) | (subst hY; rw [h2]; simp) | (subst hY; simp_all)

theorem res_congr {U V U' V' : ℕ → ℕ} (s : St4) (hU : ∀ t, s.1 ≤ t → U t = U' t)
    (hV : ∀ r, s.2.1 ≤ r → V r = V' r) :
    (Res K s U V : Fin m ⊕ Fin n → ℤ) = Res K s U' V' := by
  funext v
  rcases v with t | r
  · simp only [Res]
    split_ifs with h1 h2
    · rfl
    · rw [hU _ (by omega)]
    · rw [hU _ (by omega)]
  · simp only [Res]
    split_ifs with h1 h2
    · rfl
    · rw [hV _ (by omega)]
    · rw [hV _ (by omega)]

theorem res_g1 {U V : ℕ → ℕ} (i j X Y : ℕ) (hi : i < m) (hj : j < n) :
    (Res K (i, j, X + 1, Y) U V : Fin m ⊕ Fin n → ℤ) =
      tr (Res K (i, j, X, Y + 1) U V) (Sum.inr ⟨j, hj⟩) (Sum.inl ⟨i, hi⟩) := by
  funext v
  rcases v with t | r
  · simp only [Res, tr, Sum.inl.injEq, reduceCtorEq, if_false, Fin.ext_iff]
    push_cast
    split_ifs <;> omega
  · simp only [Res, tr, Sum.inr.injEq, reduceCtorEq, if_false, Fin.ext_iff]
    push_cast
    split_ifs <;> omega

theorem res_g2 {U V : ℕ → ℕ} (i j X Y : ℕ) (hi : i < m) (hj : j < n) :
    (Res K (i, j, X, Y + 1) U V : Fin m ⊕ Fin n → ℤ) =
      tr (Res K (i, j, X + 1, Y) U V) (Sum.inl ⟨i, hi⟩) (Sum.inr ⟨j, hj⟩) := by
  funext v
  rcases v with t | r
  · simp only [Res, tr, Sum.inl.injEq, reduceCtorEq, if_false, Fin.ext_iff]
    push_cast
    split_ifs <;> omega
  · simp only [Res, tr, Sum.inr.injEq, reduceCtorEq, if_false, Fin.ext_iff]
    push_cast
    split_ifs <;> omega

def Sol (m n K : ℕ) (d1 d2 : ℕ → ℕ → Prop) (MA MB : ℕ → ℕ → Prop) (s : St4) (U V : ℕ → ℕ) : Prop :=
  (∀ t, s.1 ≤ t → t < m → MA t (U t)) ∧ (∀ r, s.2.1 ≤ r → r < n → MB r (V r)) ∧
    Ok (Ed d1 d2 : Fin m ⊕ Fin n → Fin m ⊕ Fin n → Prop) (Res K s U V)

variable {MA MB : ℕ → ℕ → Prop}

theorem step_sound {s s' : St4} (hStep : Step m n K d1 d2 MA MB s s') (U V : ℕ → ℕ)
    (hS : Sol m n K d1 d2 MA MB s' U V) :
    ∃ U' V', Sol m n K d1 d2 MA MB s U' V' ∧ (∀ t, s'.1 ≤ t → U' t = U t) ∧
      (∀ r, s'.2.1 ≤ r → V' r = V r) ∧ (s'.1 = s.1 + 1 → U' s.1 = s.2.2.1) ∧
      (s'.2.1 = s.2.1 + 1 → V' s.2.1 = s.2.2.2) := by
  obtain ⟨hA, hB, hOk⟩ := hS
  cases hStep with
  | cA i j X Y hi hM =>
    refine ⟨Function.update U i X, V, ⟨?_, hB, ?_⟩, ?_, fun _ _ => rfl, ?_, ?_⟩
    · intro t ht htm
      by_cases hti : t = i
      · subst hti; rw [Function.update_self]; exact hM
      · rw [Function.update_of_ne hti]; exact hA t (by dsimp only at ht ⊢; omega) htm
    · have e : (Res K (i, j, X, Y) (Function.update U i X) V : Fin m ⊕ Fin n → ℤ) =
          Res K (i + 1, j, K, Y) U V :=
        (res_cA i j X Y (by rw [Function.update_self])).trans
          (res_congr _ (fun t ht => Function.update_of_ne (by dsimp only at ht; omega) _ _)
            (fun _ _ => rfl))
      rw [e]; exact hOk
    · intro t ht
      exact Function.update_of_ne (by dsimp only at ht; omega) _ _
    · intro _; exact Function.update_self _ _ _
    · intro h; dsimp only at h; omega
  | cB i j X Y hj hM =>
    refine ⟨U, Function.update V j Y, ⟨hA, ?_, ?_⟩, fun _ _ => rfl, ?_, ?_, ?_⟩
    · intro t ht htm
      by_cases hti : t = j
      · subst hti; rw [Function.update_self]; exact hM
      · rw [Function.update_of_ne hti]; exact hB t (by dsimp only at ht ⊢; omega) htm
    · have e : (Res K (i, j, X, Y) U (Function.update V j Y) : Fin m ⊕ Fin n → ℤ) =
          Res K (i, j + 1, X, K) U V :=
        (res_cB i j X Y (by rw [Function.update_self])).trans
          (res_congr _ (fun _ _ => rfl)
            (fun t ht => Function.update_of_ne (by dsimp only at ht; omega) _ _))
      rw [e]; exact hOk
    · intro t ht
      exact Function.update_of_ne (by dsimp only at ht; omega) _ _
    · intro h; dsimp only at h; omega
    · intro _; exact Function.update_self _ _ _
  | t1 i j X Y hi hj hd h1 h2 h3 =>
    refine ⟨U, V, ⟨hA, hB, ?_⟩, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩
    · rw [res_g1 i j X Y hi hj]
      exact ok_sound _ _ hOk (Sum.inl ⟨i, hi⟩) (Sum.inr ⟨j, hj⟩) hd
    · intro h; dsimp only at h; omega
    · intro h; dsimp only at h; omega
  | t2 i j X Y hi hj hd h1 h2 h3 =>
    refine ⟨U, V, ⟨hA, hB, ?_⟩, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩
    · rw [res_g2 i j X Y hi hj]
      exact ok_sound _ _ hOk (Sum.inr ⟨j, hj⟩) (Sum.inl ⟨i, hi⟩) hd
    · intro h; dsimp only at h; omega
    · intro h; dsimp only at h; omega

theorem step_idx {s s' : St4} (h : Step m n K d1 d2 MA MB s s') :
    s.1 ≤ s'.1 ∧ s.2.1 ≤ s'.2.1 := by
  cases h <;> dsimp only <;> constructor <;> omega

theorem run_idx {s s' : St4} (h : Run m n K d1 d2 MA MB s s') :
    s.1 ≤ s'.1 ∧ s.2.1 ≤ s'.2.1 := by
  induction h with
  | refl => exact ⟨le_rfl, le_rfl⟩
  | tail _ hst ih =>
    have := step_idx hst
    exact ⟨ih.1.trans this.1, ih.2.trans this.2⟩

theorem run_sound {s s' : St4} (h : Run m n K d1 d2 MA MB s s') :
    ∀ U V, Sol m n K d1 d2 MA MB s' U V → ∃ U' V', Sol m n K d1 d2 MA MB s U' V' ∧
      (∀ t, s'.1 ≤ t → U' t = U t) ∧ (∀ r, s'.2.1 ≤ r → V' r = V r) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => intro U V hS; exact ⟨U, V, hS, fun _ _ => rfl, fun _ _ => rfl⟩
  | head hst hrest ih =>
    intro U V hS
    obtain ⟨U1, V1, hS1, hU1, hV1⟩ := ih U V hS
    obtain ⟨U2, V2, hS2, hU2, hV2, -, -⟩ := step_sound hst U1 V1 hS1
    have hidx := run_idx hrest
    exact ⟨U2, V2, hS2, fun t ht => (hU2 t (by omega)).trans (hU1 t ht),
      fun r hr => (hV2 r (by omega)).trans (hV1 r hr)⟩

theorem run_mono {MA' MB' : ℕ → ℕ → Prop} (hA : ∀ t X, MA' t X → MA t X)
    (hB : ∀ t X, MB' t X → MB t X) {s s' : St4} (h : Run m n K d1 d2 MA' MB' s s') :
    Run m n K d1 d2 MA MB s s' := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
  refine Relation.ReflTransGen.tail ih ?_
  cases hab with
  | cA i j X Y hi hM => exact Step.cA i j X Y hi (hA _ _ hM)
  | cB i j X Y hj hM => exact Step.cB i j X Y hj (hB _ _ hM)
  | t1 i j X Y hi hj hd h1 h2 h3 => exact Step.t1 i j X Y hi hj hd h1 h2 h3
  | t2 i j X Y hi hj hd h1 h2 h3 => exact Step.t2 i j X Y hi hj hd h1 h2 h3

theorem throughA {s : St4} (h : Run m n K d1 d2 MA MB s (m, n, K, K)) (i : ℕ) :
    s.1 ≤ i → i < m → ∃ j X Y, Run m n K d1 d2 MA MB s (i, j, X, Y) ∧ MA i X ∧
      Run m n K d1 d2 MA MB (i + 1, j, K, Y) (m, n, K, K) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => intro h1 h2; dsimp only at h1; omega
  | head hst hrest ih =>
    intro h1 h2
    cases hst with
    | cA i0 j0 X0 Y0 hi hM =>
      dsimp only at h1
      rcases Nat.eq_or_lt_of_le h1 with heq | hlt
      · subst heq
        exact ⟨j0, X0, Y0, Relation.ReflTransGen.refl, hM, hrest⟩
      · obtain ⟨j, X, Y, hr1, hm, hr2⟩ := ih (by dsimp only; omega) h2
        exact ⟨j, X, Y, Relation.ReflTransGen.head (Step.cA i0 j0 X0 Y0 hi hM) hr1, hm, hr2⟩
    | cB i0 j0 X0 Y0 hj hM =>
      obtain ⟨j, X, Y, hr1, hm, hr2⟩ := ih h1 h2
      exact ⟨j, X, Y, Relation.ReflTransGen.head (Step.cB i0 j0 X0 Y0 hj hM) hr1, hm, hr2⟩
    | t1 i0 j0 X0 Y0 hi hj hd h3 h4 h5 =>
      obtain ⟨j, X, Y, hr1, hm, hr2⟩ := ih h1 h2
      exact ⟨j, X, Y, Relation.ReflTransGen.head (Step.t1 i0 j0 X0 Y0 hi hj hd h3 h4 h5) hr1, hm, hr2⟩
    | t2 i0 j0 X0 Y0 hi hj hd h3 h4 h5 =>
      obtain ⟨j, X, Y, hr1, hm, hr2⟩ := ih h1 h2
      exact ⟨j, X, Y, Relation.ReflTransGen.head (Step.t2 i0 j0 X0 Y0 hi hj hd h3 h4 h5) hr1, hm, hr2⟩

theorem throughB {s : St4} (h : Run m n K d1 d2 MA MB s (m, n, K, K)) (j : ℕ) :
    s.2.1 ≤ j → j < n → ∃ i X Y, Run m n K d1 d2 MA MB s (i, j, X, Y) ∧ MB j Y ∧
      Run m n K d1 d2 MA MB (i, j + 1, X, K) (m, n, K, K) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => intro h1 h2; dsimp only at h1; omega
  | head hst hrest ih =>
    intro h1 h2
    cases hst with
    | cB i0 j0 X0 Y0 hj hM =>
      dsimp only at h1
      rcases Nat.eq_or_lt_of_le h1 with heq | hlt
      · subst heq
        exact ⟨i0, X0, Y0, Relation.ReflTransGen.refl, hM, hrest⟩
      · obtain ⟨i, X, Y, hr1, hm, hr2⟩ := ih (by dsimp only; omega) h2
        exact ⟨i, X, Y, Relation.ReflTransGen.head (Step.cB i0 j0 X0 Y0 hj hM) hr1, hm, hr2⟩
    | cA i0 j0 X0 Y0 hi hM =>
      obtain ⟨i, X, Y, hr1, hm, hr2⟩ := ih h1 h2
      exact ⟨i, X, Y, Relation.ReflTransGen.head (Step.cA i0 j0 X0 Y0 hi hM) hr1, hm, hr2⟩
    | t1 i0 j0 X0 Y0 hi hj hd h3 h4 h5 =>
      obtain ⟨i, X, Y, hr1, hm, hr2⟩ := ih h1 h2
      exact ⟨i, X, Y, Relation.ReflTransGen.head (Step.t1 i0 j0 X0 Y0 hi hj hd h3 h4 h5) hr1, hm, hr2⟩
    | t2 i0 j0 X0 Y0 hi hj hd h3 h4 h5 =>
      obtain ⟨i, X, Y, hr1, hm, hr2⟩ := ih h1 h2
      exact ⟨i, X, Y, Relation.ReflTransGen.head (Step.t2 i0 j0 X0 Y0 hi hj hd h3 h4 h5) hr1, hm, hr2⟩

end DP

end PEqualNP.Outside.L_lib_2447

namespace PEqualNP.Outside.L_lib_2447

section DP2
variable {m n K : ℕ} {d1 d2 : ℕ → ℕ → Prop} {MA MB : ℕ → ℕ → Prop}

def Bet (K X U : ℕ) : Prop := (K ≤ X ∧ X ≤ U) ∨ (U ≤ X ∧ X ≤ K)

def SolP (m n K : ℕ) (d1 d2 : ℕ → ℕ → Prop) (s : St4) (U V : ℕ → ℕ) : Prop :=
  Ok (Ed d1 d2 : Fin m ⊕ Fin n → Fin m ⊕ Fin n → Prop) (Res K s U V) ∧ s.1 ≤ m ∧ s.2.1 ≤ n ∧
  (if s.1 < m then Bet K s.2.2.1 (U s.1) else s.2.2.1 = K) ∧
  (if s.2.1 < n then Bet K s.2.2.2 (V s.2.1) else s.2.2.2 = K)

theorem complete (hR : Reg d1 d2) (U V : ℕ → ℕ) (hMA : ∀ t, t < m → MA t (U t))
    (hMB : ∀ r, r < n → MB r (V r)) (hU : ∀ t, U t ≤ 2 * K) (hV : ∀ r, V r ≤ 2 * K) :
    ∀ k i j X Y : ℕ, ((m - i) + (n - j)) * (4 * K + 1) + ((U i - X) + (X - U i)) +
        ((V j - Y) + (Y - V j)) ≤ k →
      SolP m n K d1 d2 (i, j, X, Y) U V → Run m n K d1 d2 MA MB (i, j, X, Y) (m, n, K, K) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro i j X Y hk hS
  obtain ⟨hOk, him, hjn, hBa, hBb⟩ := hS
  dsimp only at him hjn hBa hBb
  have hN := ed_n2 (m := m) (n := n) hR
  have hUi := hU i
  have hVj := hV j
  by_cases hA : i < m ∧ X = U i
  · obtain ⟨hi, hX⟩ := hA
    refine Relation.ReflTransGen.head (Step.cA i j X Y hi (by rw [hX]; exact hMA i hi)) ?_
    have e : ((m - i) + (n - j)) * (4 * K + 1) =
        ((m - (i + 1)) + (n - j)) * (4 * K + 1) + (4 * K + 1) := by
      rw [show (m - i) + (n - j) = ((m - (i + 1)) + (n - j)) + 1 by omega, Nat.add_mul, Nat.one_mul]
    have hUi1 := hU (i + 1)
    refine ih _ ?_ (i + 1) j K Y le_rfl ⟨?_, ?_, hjn, ?_, hBb⟩
    · generalize ((m - (i + 1)) + (n - j)) * (4 * K + 1) = A at e ⊢
      generalize ((m - i) + (n - j)) * (4 * K + 1) = B at e hk
      omega
    · rw [← res_cA i j X Y hX]; exact hOk
    · dsimp only; omega
    · dsimp only
      split_ifs
      · unfold Bet; omega
      · rfl
  by_cases hB : j < n ∧ Y = V j
  · obtain ⟨hj, hY⟩ := hB
    refine Relation.ReflTransGen.head (Step.cB i j X Y hj (by rw [hY]; exact hMB j hj)) ?_
    have e : ((m - i) + (n - j)) * (4 * K + 1) =
        ((m - i) + (n - (j + 1))) * (4 * K + 1) + (4 * K + 1) := by
      rw [show (m - i) + (n - j) = ((m - i) + (n - (j + 1))) + 1 by omega, Nat.add_mul, Nat.one_mul]
    have hVj1 := hV (j + 1)
    refine ih _ ?_ i (j + 1) X K le_rfl ⟨?_, him, ?_, hBa, ?_⟩
    · generalize ((m - i) + (n - (j + 1))) * (4 * K + 1) = A at e ⊢
      generalize ((m - i) + (n - j)) * (4 * K + 1) = B at e hk
      omega
    · rw [← res_cB i j X Y hY]; exact hOk
    · dsimp only; omega
    · dsimp only
      split_ifs
      · unfold Bet; omega
      · rfl
  have hsa : ∀ t : Fin m, t.val < i →
      (Res K (i, j, X, Y) U V : Fin m ⊕ Fin n → ℤ) (Sum.inl t) = 0 := by
    intro t ht; simp [Res, ht]
  have hsc : ∀ r : Fin n, r.val < j →
      (Res K (i, j, X, Y) U V : Fin m ⊕ Fin n → ℤ) (Sum.inr r) = 0 := by
    intro r hr; simp [Res, hr]
  rcases Nat.lt_or_ge i m with hi | hi
  · have hXne : X ≠ U i := fun h => hA ⟨hi, h⟩
    have hwa : (Res K (i, j, X, Y) U V : Fin m ⊕ Fin n → ℤ) (Sum.inl ⟨i, hi⟩) = (U i : ℤ) - X := by
      simp [Res]
    rcases Nat.lt_or_ge j n with hj | hj
    · have hYne : Y ≠ V j := fun h => hB ⟨hj, h⟩
      have hwc : (Res K (i, j, X, Y) U V : Fin m ⊕ Fin n → ℤ) (Sum.inr ⟨j, hj⟩) = (V j : ℤ) - Y := by
        simp [Res]
      rw [if_pos hi] at hBa
      rw [if_pos hj] at hBb
      unfold Bet at hBa hBb
      have hsa' : ∀ t : Fin m, (Res K (i, j, X, Y) U V : Fin m ⊕ Fin n → ℤ) (Sum.inl t) ≠ 0 →
          i ≤ t.val := by
        intro t ht; by_contra hlt; exact ht (hsa t (by omega))
      have hsc' : ∀ r : Fin n, (Res K (i, j, X, Y) U V : Fin m ⊕ Fin n → ℤ) (Sum.inr r) ≠ 0 →
          j ≤ r.val := by
        intro r hr; by_contra hlt; exact hr (hsc r (by omega))
      rcases edge_exists hR _ hOk ⟨i, hi⟩ ⟨j, hj⟩ hsa hsc (by rw [hwa]; omega) (by rw [hwc]; omega)
        with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · rw [hwa] at h1; rw [hwc] at h2
        obtain ⟨X0, rfl⟩ : ∃ X0, X = X0 + 1 := ⟨X - 1, by omega⟩
        refine Relation.ReflTransGen.head
          (Step.t1 i j X0 Y hi hj h3 (by omega) (by omega) (by omega)) ?_
        refine ih _ ?_ i j X0 (Y + 1) le_rfl ⟨?_, him, hjn, ?_, ?_⟩
        · omega
        · rw [res_g2 i j X0 Y hi hj]
          refine ok_complete _ hN _ hOk _ _ (by rw [hwa]; omega) (by rw [hwc]; omega) ?_
          intro q' p' hq' hp' hq'w hp'w hq'ne hp'ne
          obtain ⟨t, rfl, ht⟩ := ed_to_inr hq'
          obtain ⟨r, rfl, hr⟩ := ed_from_inl hp'
          have ht1 : i ≤ t.val := hsa' t (by omega)
          have ht2 : t.val ≠ i := fun h => hq'ne (congrArg Sum.inl (Fin.ext h))
          have hr1 : j ≤ r.val := hsc' r (by omega)
          have hr2 : r.val ≠ j := fun h => hp'ne (congrArg Sum.inr (Fin.ext h))
          exact (hR.x1 i t.val j r.val (by omega) (by omega) hr ht).2
        · dsimp only; rw [if_pos hi]; unfold Bet; omega
        · dsimp only; rw [if_pos hj]; unfold Bet; omega
      · rw [hwa] at h1; rw [hwc] at h2
        obtain ⟨Y0, rfl⟩ : ∃ Y0, Y = Y0 + 1 := ⟨Y - 1, by omega⟩
        refine Relation.ReflTransGen.head
          (Step.t2 i j X Y0 hi hj h3 (by omega) (by omega) (by omega)) ?_
        refine ih _ ?_ i j (X + 1) Y0 le_rfl ⟨?_, him, hjn, ?_, ?_⟩
        · omega
        · rw [res_g1 i j X Y0 hi hj]
          refine ok_complete _ hN _ hOk _ _ (by rw [hwc]; omega) (by rw [hwa]; omega) ?_
          intro q' p' hq' hp' hq'w hp'w hq'ne hp'ne
          obtain ⟨r, rfl, hr⟩ := ed_to_inl hq'
          obtain ⟨t, rfl, ht⟩ := ed_from_inr hp'
          have ht1 : i ≤ t.val := hsa' t (by omega)
          have ht2 : t.val ≠ i := fun h => hp'ne (congrArg Sum.inl (Fin.ext h))
          have hr1 : j ≤ r.val := hsc' r (by omega)
          have hr2 : r.val ≠ j := fun h => hq'ne (congrArg Sum.inr (Fin.ext h))
          exact (hR.x2 i t.val j r.val (by omega) (by omega) hr ht).2
        · dsimp only; rw [if_pos hi]; unfold Bet; omega
        · dsimp only; rw [if_pos hj]; unfold Bet; omega
    ·
      exfalso
      rcases lt_or_gt_of_ne (show (U i : ℤ) - X ≠ 0 by omega) with hneg | hpos
      · obtain ⟨p, hp1, hp2⟩ := ok_neg _ hN _ hOk (Sum.inl ⟨i, hi⟩) (by rw [hwa]; exact hneg)
        obtain ⟨r, rfl, hr⟩ := ed_from_inl hp1
        have := hsc r (by have := r.isLt; omega)
        omega
      · obtain ⟨q, hq1, hq2⟩ := ok_pos _ hN _ hOk (Sum.inl ⟨i, hi⟩) (by rw [hwa]; exact hpos)
        obtain ⟨r, rfl, hr⟩ := ed_to_inl hq1
        have := hsc r (by have := r.isLt; omega)
        omega
  · rcases Nat.lt_or_ge j n with hj | hj
    · exfalso
      have hYne : Y ≠ V j := fun h => hB ⟨hj, h⟩
      have hwc : (Res K (i, j, X, Y) U V : Fin m ⊕ Fin n → ℤ) (Sum.inr ⟨j, hj⟩) = (V j : ℤ) - Y := by
        simp [Res]
      rcases lt_or_gt_of_ne (show (V j : ℤ) - Y ≠ 0 by omega) with hneg | hpos
      · obtain ⟨p, hp1, hp2⟩ := ok_neg _ hN _ hOk (Sum.inr ⟨j, hj⟩) (by rw [hwc]; exact hneg)
        obtain ⟨t, rfl, ht⟩ := ed_from_inr hp1
        have := hsa t (by have := t.isLt; omega)
        omega
      · obtain ⟨q, hq1, hq2⟩ := ok_pos _ hN _ hOk (Sum.inr ⟨j, hj⟩) (by rw [hwc]; exact hpos)
        obtain ⟨t, rfl, ht⟩ := ed_to_inr hq1
        have := hsa t (by have := t.isLt; omega)
        omega
    · rw [if_neg (by omega)] at hBa
      rw [if_neg (by omega)] at hBb
      have h1 : i = m := by omega
      have h2 : j = n := by omega
      subst h1 h2 hBa hBb
      exact Relation.ReflTransGen.refl

theorem ok_zero {V : Type} [Fintype V] [DecidableEq V] (E : V → V → Prop) :
    Ok E (fun _ => (0 : ℤ)) := ⟨by simp, fun P _ => by simp⟩

theorem res_end (U V : ℕ → ℕ) :
    (Res K (m, n, K, K) U V : Fin m ⊕ Fin n → ℤ) = fun _ => 0 := by
  funext v
  rcases v with t | r
  · simp [Res, t.isLt]
  · simp [Res, r.isLt]

theorem res_congr' {U V U' V' : ℕ → ℕ} (s : St4) (hU : ∀ t, t < m → U t = U' t)
    (hV : ∀ r, r < n → V r = V' r) :
    (Res K s U V : Fin m ⊕ Fin n → ℤ) = Res K s U' V' := by
  funext v
  rcases v with t | r
  · simp only [Res]; rw [hU _ t.isLt]
  · simp only [Res]; rw [hV _ r.isLt]

theorem sol_end : Sol m n K d1 d2 MA MB (m, n, K, K) (fun _ => K) (fun _ => K) := by
  refine ⟨fun t h1 h2 => by dsimp only at h1; omega, fun t h1 h2 => by dsimp only at h1; omega, ?_⟩
  rw [res_end]; exact ok_zero _

def Feas (m n K : ℕ) (d1 d2 : ℕ → ℕ → Prop) (MA MB : ℕ → ℕ → Prop) (U V : ℕ → ℕ) : Prop :=
  Sol m n K d1 d2 MA MB (0, 0, K, K) U V

theorem feas_run (hR : Reg d1 d2) (hMAb : ∀ t X, MA t X → X ≤ 2 * K)
    (hMBb : ∀ t X, MB t X → X ≤ 2 * K) (U V : ℕ → ℕ) (hF : Feas m n K d1 d2 MA MB U V) :
    Run m n K d1 d2 (fun t X => MA t X ∧ (t < m → X = U t)) (fun t X => MB t X ∧ (t < n → X = V t))
      (0, 0, K, K) (m, n, K, K) := by
  obtain ⟨hA, hB, hOk⟩ := hF
  let U' : ℕ → ℕ := fun t => if t < m then U t else K
  let V' : ℕ → ℕ := fun t => if t < n then V t else K
  have hU' : ∀ t, t < m → U' t = U t := fun t ht => if_pos ht
  have hV' : ∀ t, t < n → V' t = V t := fun t ht => if_pos ht
  refine complete (MA := fun t X => MA t X ∧ (t < m → X = U t))
    (MB := fun t X => MB t X ∧ (t < n → X = V t)) hR U' V' ?_ ?_ ?_ ?_ _ 0 0 K K le_rfl
    ⟨?_, Nat.zero_le _, Nat.zero_le _, ?_, ?_⟩
  · intro t ht
    rw [hU' t ht]
    exact ⟨hA t (Nat.zero_le _) ht, fun _ => rfl⟩
  · intro t ht
    rw [hV' t ht]
    exact ⟨hB t (Nat.zero_le _) ht, fun _ => rfl⟩
  · intro t
    by_cases ht : t < m
    · rw [hU' t ht]; exact hMAb _ _ (hA t (Nat.zero_le _) ht)
    · show (if t < m then U t else K) ≤ 2 * K
      rw [if_neg ht]; omega
  · intro t
    by_cases ht : t < n
    · rw [hV' t ht]; exact hMBb _ _ (hB t (Nat.zero_le _) ht)
    · show (if t < n then V t else K) ≤ 2 * K
      rw [if_neg ht]; omega
  · rw [res_congr' (U' := U) (V' := V) _ hU' hV']; exact hOk
  · dsimp only
    split_ifs
    · unfold Bet; omega
    · rfl
  · dsimp only
    split_ifs
    · unfold Bet; omega
    · rfl

theorem sem_out (hR : Reg d1 d2) (hMAb : ∀ t X, MA t X → X ≤ 2 * K)
    (hMBb : ∀ t X, MB t X → X ≤ 2 * K) :
    Run m n K d1 d2 MA MB (0, 0, K, K) (m, n, K, K) ↔ ∃ U V, Feas m n K d1 d2 MA MB U V := by
  constructor
  · intro h
    obtain ⟨U, V, hS, -, -⟩ := run_sound h _ _ sol_end
    exact ⟨U, V, hS⟩
  · rintro ⟨U, V, hF⟩
    exact run_mono (fun _ _ h => h.1) (fun _ _ h => h.1) (feas_run hR hMAb hMBb U V hF)

theorem sem_tapA (hR : Reg d1 d2) (hMAb : ∀ t X, MA t X → X ≤ 2 * K)
    (hMBb : ∀ t X, MB t X → X ≤ 2 * K) (i X : ℕ) (hi : i < m) :
    (∃ j Y, Run m n K d1 d2 MA MB (0, 0, K, K) (i, j, X, Y) ∧ MA i X ∧
      Run m n K d1 d2 MA MB (i + 1, j, K, Y) (m, n, K, K)) ↔
    ∃ U V, Feas m n K d1 d2 MA MB U V ∧ U i = X := by
  constructor
  · rintro ⟨j, Y, h1, hM, h2⟩
    obtain ⟨U1, V1, hS1, -, -⟩ := run_sound h2 _ _ sol_end
    obtain ⟨U2, V2, hS2, -, -, hx, -⟩ := step_sound (Step.cA i j X Y hi hM) U1 V1 hS1
    obtain ⟨U3, V3, hS3, hU3, -⟩ := run_sound h1 U2 V2 hS2
    exact ⟨U3, V3, hS3, (hU3 i le_rfl).trans (hx rfl)⟩
  · rintro ⟨U, V, hF, hUi⟩
    have hrun := feas_run hR hMAb hMBb U V hF
    obtain ⟨j, X0, Y, hr1, hm, hr2⟩ := throughA hrun i (Nat.zero_le _) hi
    have hX0 : X0 = X := (hm.2 hi).trans hUi
    subst hX0
    exact ⟨j, Y, run_mono (fun _ _ h => h.1) (fun _ _ h => h.1) hr1, hm.1,
      run_mono (fun _ _ h => h.1) (fun _ _ h => h.1) hr2⟩

theorem sem_tapB (hR : Reg d1 d2) (hMAb : ∀ t X, MA t X → X ≤ 2 * K)
    (hMBb : ∀ t X, MB t X → X ≤ 2 * K) (j Y : ℕ) (hj : j < n) :
    (∃ i X, Run m n K d1 d2 MA MB (0, 0, K, K) (i, j, X, Y) ∧ MB j Y ∧
      Run m n K d1 d2 MA MB (i, j + 1, X, K) (m, n, K, K)) ↔
    ∃ U V, Feas m n K d1 d2 MA MB U V ∧ V j = Y := by
  constructor
  · rintro ⟨i, X, h1, hM, h2⟩
    obtain ⟨U1, V1, hS1, -, -⟩ := run_sound h2 _ _ sol_end
    obtain ⟨U2, V2, hS2, -, -, -, hx⟩ := step_sound (Step.cB i j X Y hj hM) U1 V1 hS1
    obtain ⟨U3, V3, hS3, -, hV3⟩ := run_sound h1 U2 V2 hS2
    exact ⟨U3, V3, hS3, (hV3 j le_rfl).trans (hx rfl)⟩
  · rintro ⟨U, V, hF, hVj⟩
    have hrun := feas_run hR hMAb hMBb U V hF
    obtain ⟨i, X, Y0, hr1, hm, hr2⟩ := throughB hrun j (Nat.zero_le _) hj
    have hY0 : Y0 = Y := (hm.2 hj).trans hVj
    subst hY0
    exact ⟨i, X, run_mono (fun _ _ h => h.1) (fun _ _ h => h.1) hr1, hm.1,
      run_mono (fun _ _ h => h.1) (fun _ _ h => h.1) hr2⟩

end DP2

end PEqualNP.Outside.L_lib_2447

namespace PEqualNP.Outside.L_lib_2447

section Geo2
variable {m n s : ℕ}

abbrev nwR (u v : Fin s × Fin s) : Prop := u.1.val < v.1.val ∧ v.2.val < u.2.val

def GoodP (a : Fin m → Fin s × Fin s) (c : Fin n → Fin s × Fin s) : Prop :=
  Function.Injective (fun t : Fin m ⊕ Fin n => ((Sum.elim a c) t).1) ∧
  Function.Injective (fun t : Fin m ⊕ Fin n => ((Sum.elim a c) t).2) ∧
  StrictMono (fun i => (a i).1) ∧ StrictMono (fun i => (a i).2) ∧
  StrictMono (fun j => (c j).1) ∧ StrictMono (fun j => (c j).2)

def D1 (a : Fin m → Fin s × Fin s) (c : Fin n → Fin s × Fin s) (i j : ℕ) : Prop :=
  ∃ (hi : i < m) (hj : j < n), nwR (a ⟨i, hi⟩) (c ⟨j, hj⟩)

def D2 (a : Fin m → Fin s × Fin s) (c : Fin n → Fin s × Fin s) (i j : ℕ) : Prop :=
  ∃ (hi : i < m) (hj : j < n), nwR (c ⟨j, hj⟩) (a ⟨i, hi⟩)

theorem sm_val {k : ℕ} (f : Fin k → Fin s) (h : StrictMono f) (i t : Fin k) :
    i.val < t.val → (f i).val < (f t).val := fun hlt => h hlt

theorem sm_val' {k : ℕ} (f : Fin k → Fin s) (h : StrictMono f) (i t : Fin k) :
    (f i).val < (f t).val → i.val < t.val := fun hlt => h.lt_iff_lt.mp hlt

theorem reg_of_good (a : Fin m → Fin s × Fin s) (c : Fin n → Fin s × Fin s) (hg : GoodP a c) :
    Reg (D1 a c) (D2 a c) := by
  obtain ⟨-, -, ha1, ha2, hc1, hc2⟩ := hg
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro i t j r hit hjr ⟨hi, hr, h1, h2⟩ ⟨ht, hj, h3, h4⟩
    have e1 := sm_val _ ha1 ⟨i, hi⟩ ⟨t, ht⟩ hit
    have e2 := sm_val _ ha2 ⟨i, hi⟩ ⟨t, ht⟩ hit
    have e3 := sm_val _ hc1 ⟨j, hj⟩ ⟨r, hr⟩ hjr
    have e4 := sm_val _ hc2 ⟨j, hj⟩ ⟨r, hr⟩ hjr
    exact ⟨⟨hi, hj, by omega, by omega⟩, ⟨ht, hr, by omega, by omega⟩⟩
  · rintro i t j r hit hjr ⟨hi, hr, h1, h2⟩ ⟨ht, hj, h3, h4⟩
    have e1 := sm_val _ ha1 ⟨i, hi⟩ ⟨t, ht⟩ hit
    have e2 := sm_val _ ha2 ⟨i, hi⟩ ⟨t, ht⟩ hit
    have e3 := sm_val _ hc1 ⟨j, hj⟩ ⟨r, hr⟩ hjr
    have e4 := sm_val _ hc2 ⟨j, hj⟩ ⟨r, hr⟩ hjr
    exact ⟨⟨hi, hj, by omega, by omega⟩, ⟨ht, hr, by omega, by omega⟩⟩
  · rintro i t j r hit hjr ⟨hi, hr, h1, h2⟩ ⟨ht, hj, h3, h4⟩
    have e2 := sm_val _ ha2 ⟨i, hi⟩ ⟨t, ht⟩ hit
    have e4 := sm_val _ hc2 ⟨j, hj⟩ ⟨r, hr⟩ hjr
    omega
  · rintro i t j r hit hjr ⟨hi, hr, h1, h2⟩ ⟨ht, hj, h3, h4⟩
    have e1 := sm_val _ ha1 ⟨i, hi⟩ ⟨t, ht⟩ hit
    have e3 := sm_val _ hc1 ⟨j, hj⟩ ⟨r, hr⟩ hjr
    omega
  · rintro i j r ⟨hi, hj, h1, h2⟩ ⟨hi', hr, h3, h4⟩
    have e := sm_val _ hc2 ⟨r, hr⟩ ⟨j, hj⟩ (sm_val' _ hc1 ⟨r, hr⟩ ⟨j, hj⟩ (by omega))
    omega
  · rintro i t j ⟨hi, hj, h1, h2⟩ ⟨ht, hj', h3, h4⟩
    have e := sm_val _ ha2 ⟨i, hi⟩ ⟨t, ht⟩ (sm_val' _ ha1 ⟨i, hi⟩ ⟨t, ht⟩ (by omega))
    omega

theorem ed_iff (a : Fin m → Fin s × Fin s) (c : Fin n → Fin s × Fin s) (hg : GoodP a c)
    (q p : Fin m ⊕ Fin n) :
    Ed (D1 a c) (D2 a c) q p ↔ nwR (Sum.elim a c q) (Sum.elim a c p) := by
  obtain ⟨-, -, ha1, ha2, hc1, hc2⟩ := hg
  rcases q with i | j <;> rcases p with i' | j'
  · simp only [Ed, Sum.elim_inl, false_iff]
    rintro ⟨h1, h2⟩
    have e := sm_val _ ha2 i i' (sm_val' _ ha1 i i' h1)
    omega
  · simp only [Ed, Sum.elim_inl, Sum.elim_inr]
    exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨i.isLt, j'.isLt, h⟩⟩
  · simp only [Ed, Sum.elim_inl, Sum.elim_inr]
    exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨i'.isLt, j.isLt, h⟩⟩
  · simp only [Ed, Sum.elim_inr, false_iff]
    rintro ⟨h1, h2⟩
    have e := sm_val _ hc2 j j' (sm_val' _ hc1 j j' h1)
    omega

theorem bridge (l : ℕ) (fits : (Fin s × Fin s → ℤ) → Prop)
    (hch : ∀ w : Fin s × Fin s → ℤ,
      (∀ a h : Fin s × Fin s, w a ≠ 0 → w h ≠ 0 → a ≠ h → a.1 ≠ h.1 ∧ a.2 ≠ h.2) →
      (fits w ↔ (∑ h : Fin s × Fin s, w h) = 0 ∧
        (∀ h : Fin s × Fin s, 3 * (w h).natAbs ≤ 2 * l) ∧
        ∀ I : Finset (Fin s × Fin s),
          (∀ h ∈ I, ∀ a : Fin s × Fin s, (a.1 ≤ h.1 ∧ h.2 ≤ a.2) → a ∈ I) → (∑ h ∈ I, w h) ≤ 0))
    {T : Type} [Fintype T] [DecidableEq T] (pos : T → Fin s × Fin s)
    (h1 : Function.Injective (fun t => (pos t).1)) (h2 : Function.Injective (fun t => (pos t).2))
    (E : T → T → Prop) (hE : ∀ q p, E q p ↔ nwR (pos q) (pos p))
    (W : T → ℤ) (hWb : ∀ t, 3 * (W t).natAbs ≤ 2 * l) :
    fits (fun h => ∑ t, if pos t = h then W t else 0) ↔ Ok E W := by
  classical
  have hinj : Function.Injective pos := fun x y hxy => h1 (by
    show (pos x).1 = (pos y).1
    rw [hxy])
  have hwpos : ∀ t, (∑ t', if pos t' = pos t then W t' else 0) = W t := by
    intro t
    rw [Finset.sum_eq_single t]
    · simp
    · intro b _ hb; rw [if_neg (fun h => hb (hinj h))]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hwz : ∀ h, (∀ t, pos t ≠ h) → (∑ t', if pos t' = h then W t' else 0) = 0 := by
    intro h hh
    exact Finset.sum_eq_zero (fun t _ => if_neg (hh t))
  have hwne : ∀ h, (∑ t', if pos t' = h then W t' else 0) ≠ 0 → ∃ t, pos t = h := by
    intro h hh; by_contra hno; exact hh (hwz h (fun t ht => hno ⟨t, ht⟩))
  have hsumI : ∀ I : Finset (Fin s × Fin s),
      (∑ h ∈ I, ∑ t, if pos t = h then W t else 0) = ∑ t, if pos t ∈ I then W t else 0 := by
    intro I
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [Finset.sum_ite_eq]
  have hsumU : (∑ h : Fin s × Fin s, ∑ t, if pos t = h then W t else 0) = ∑ t, W t := by
    rw [hsumI Finset.univ]; simp
  rw [hch _ (by
    intro a h ha hh hne
    obtain ⟨t, rfl⟩ := hwne a ha
    obtain ⟨t', rfl⟩ := hwne h hh
    have htt : t ≠ t' := fun e => hne (by rw [e])
    exact ⟨fun e => htt (h1 e), fun e => htt (h2 e)⟩)]
  constructor
  · rintro ⟨hs, -, hI⟩
    refine ⟨by rw [← hsumU]; exact hs, fun P hP => ?_⟩
    have hup : ∀ h ∈ Finset.univ.filter (fun h : Fin s × Fin s =>
        ∃ t, P t = true ∧ (h.1 ≤ (pos t).1 ∧ (pos t).2 ≤ h.2)),
        ∀ a : Fin s × Fin s, (a.1 ≤ h.1 ∧ h.2 ≤ a.2) → a ∈ Finset.univ.filter
          (fun h : Fin s × Fin s => ∃ t, P t = true ∧ (h.1 ≤ (pos t).1 ∧ (pos t).2 ≤ h.2)) := by
      intro h hh a' ha'
      rw [Finset.mem_filter] at hh ⊢
      obtain ⟨-, t, hPt, hle1, hle2⟩ := hh
      exact ⟨Finset.mem_univ _, t, hPt, le_trans ha'.1 hle1, le_trans hle2 ha'.2⟩
    have := hI _ hup
    rw [hsumI] at this
    refine le_of_eq_of_le (Finset.sum_congr rfl (fun t _ => ?_)) this
    have hiff : pos t ∈ Finset.univ.filter (fun h : Fin s × Fin s =>
        ∃ t, P t = true ∧ (h.1 ≤ (pos t).1 ∧ (pos t).2 ≤ h.2)) ↔ P t = true := by
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨-, t', hPt', hle1, hle2⟩
        by_cases htt : t = t'
        · rw [htt]; exact hPt'
        · have hne1 : (pos t).1 ≠ (pos t').1 := fun e => htt (h1 e)
          have hne2 : (pos t').2 ≠ (pos t).2 := fun e => htt (h2 e.symm)
          have hnw : nwR (pos t) (pos t') :=
            ⟨Fin.lt_def.mp (lt_of_le_of_ne hle1 hne1), Fin.lt_def.mp (lt_of_le_of_ne hle2 hne2)⟩
          exact hP t' t hPt' ((hE _ _).mpr hnw)
      · intro hPt
        exact ⟨Finset.mem_univ _, t, hPt, le_rfl, le_rfl⟩
    by_cases hPt : P t = true
    · rw [if_pos hPt, if_pos (hiff.mpr hPt)]
    · rw [if_neg hPt, if_neg (fun h => hPt (hiff.mp h))]
  · rintro ⟨hs, hP⟩
    refine ⟨by rw [hsumU]; exact hs, ?_, ?_⟩
    · intro h
      by_cases hex : ∃ t, pos t = h
      · obtain ⟨t, rfl⟩ := hex
        rw [hwpos]; exact hWb t
      · rw [hwz h (fun t ht => hex ⟨t, ht⟩)]; simp
    · intro I hI
      rw [hsumI]
      have := hP (fun t => decide (pos t ∈ I)) (by
        intro p q hp hq
        simp only [decide_eq_true_eq] at hp ⊢
        have hnw := (hE q p).mp hq
        exact hI _ hp _ ⟨Fin.le_def.mpr (Nat.le_of_lt hnw.1), Fin.le_def.mpr (Nat.le_of_lt hnw.2)⟩)
      simpa only [decide_eq_true_eq] using this

end Geo2

section Iface
variable {m n : ℕ}

def MAof {k Z : ℕ} (A : Fin k → Fin Z → Bool) (t X : ℕ) : Prop :=
  ∃ (ht : t < k) (hX : X < Z), A ⟨t, ht⟩ ⟨X, hX⟩ = true

def Uof {k Z : ℕ} (K : ℕ) (u : Fin k → Fin Z) (t : ℕ) : ℕ :=
  if h : t < k then (u ⟨t, h⟩).val else K

def possR (l : ℕ) (fits : (Fin (m + n) × Fin (m + n) → ℤ) → Prop)
    (a : Fin m → Fin (m + n) × Fin (m + n)) (c : Fin n → Fin (m + n) × Fin (m + n))
    (A : Fin m → Fin (2 * (2 * l / 3) + 1) → Bool) (B : Fin n → Fin (2 * (2 * l / 3) + 1) → Bool)
    (u : Fin m → Fin (2 * (2 * l / 3) + 1)) (v : Fin n → Fin (2 * (2 * l / 3) + 1)) : Prop :=
  (∀ i, A i (u i) = true) ∧ (∀ j, B j (v j) = true) ∧
    fits (fun h => (∑ i, if a i = h then ((u i).val : ℤ) - ((2 * l / 3 : ℕ) : ℤ) else 0) +
      ∑ j, if c j = h then ((v j).val : ℤ) - ((2 * l / 3 : ℕ) : ℤ) else 0)

theorem poss_feas (l : ℕ) (fits : (Fin (m + n) × Fin (m + n) → ℤ) → Prop)
    (hch : ∀ w : Fin (m + n) × Fin (m + n) → ℤ,
      (∀ a h : Fin (m + n) × Fin (m + n), w a ≠ 0 → w h ≠ 0 → a ≠ h → a.1 ≠ h.1 ∧ a.2 ≠ h.2) →
      (fits w ↔ (∑ h : Fin (m + n) × Fin (m + n), w h) = 0 ∧
        (∀ h : Fin (m + n) × Fin (m + n), 3 * (w h).natAbs ≤ 2 * l) ∧
        ∀ I : Finset (Fin (m + n) × Fin (m + n)),
          (∀ h ∈ I, ∀ a : Fin (m + n) × Fin (m + n), (a.1 ≤ h.1 ∧ h.2 ≤ a.2) → a ∈ I) →
            (∑ h ∈ I, w h) ≤ 0))
    (a : Fin m → Fin (m + n) × Fin (m + n)) (c : Fin n → Fin (m + n) × Fin (m + n))
    (hg : GoodP a c)
    (A : Fin m → Fin (2 * (2 * l / 3) + 1) → Bool) (B : Fin n → Fin (2 * (2 * l / 3) + 1) → Bool)
    (u : Fin m → Fin (2 * (2 * l / 3) + 1)) (v : Fin n → Fin (2 * (2 * l / 3) + 1)) :
    possR l fits a c A B u v ↔
      Feas m n (2 * l / 3) (D1 a c) (D2 a c) (MAof A) (MAof B) (Uof (2 * l / 3) u)
        (Uof (2 * l / 3) v) := by
  have hbr := bridge l fits hch (Sum.elim a c) hg.1 hg.2.1 (Ed (D1 a c) (D2 a c))
    (ed_iff a c hg)
    (Sum.elim (fun i => ((u i).val : ℤ) - ((2 * l / 3 : ℕ) : ℤ))
      (fun j => ((v j).val : ℤ) - ((2 * l / 3 : ℕ) : ℤ))) (by
      intro t
      rcases t with i | j
      · have := (u i).isLt
        simp only [Sum.elim_inl]; omega
      · have := (v j).isLt
        simp only [Sum.elim_inr]; omega)
  have hw : (fun h : Fin (m + n) × Fin (m + n) =>
      ∑ t : Fin m ⊕ Fin n, if Sum.elim a c t = h then
        (Sum.elim (fun i => ((u i).val : ℤ) - ((2 * l / 3 : ℕ) : ℤ))
          (fun j => ((v j).val : ℤ) - ((2 * l / 3 : ℕ) : ℤ))) t else 0) =
      (fun h => (∑ i, if a i = h then ((u i).val : ℤ) - ((2 * l / 3 : ℕ) : ℤ) else 0) +
        ∑ j, if c j = h then ((v j).val : ℤ) - ((2 * l / 3 : ℕ) : ℤ) else 0) := by
    funext h
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rfl
  have hres : (Sum.elim (fun i => ((u i).val : ℤ) - ((2 * l / 3 : ℕ) : ℤ))
      (fun j => ((v j).val : ℤ) - ((2 * l / 3 : ℕ) : ℤ)) : Fin m ⊕ Fin n → ℤ) =
      Res (2 * l / 3) (0, 0, 2 * l / 3, 2 * l / 3) (Uof (2 * l / 3) u) (Uof (2 * l / 3) v) := by
    funext t
    rcases t with i | j
    · simp only [Sum.elim_inl, Res, Uof, dif_pos i.isLt, Nat.not_lt_zero, if_false]
      split_ifs <;> rfl
    · simp only [Sum.elim_inr, Res, Uof, dif_pos j.isLt, Nat.not_lt_zero, if_false]
      split_ifs <;> rfl
  rw [hw, hres] at hbr
  unfold possR Feas Sol
  rw [hbr]
  constructor
  · rintro ⟨hA, hB, hOk⟩
    refine ⟨fun t _ ht => ?_, fun t _ ht => ?_, hOk⟩
    · have e : Uof (2 * l / 3) u t = (u ⟨t, ht⟩).val := by simp only [Uof, dif_pos ht]
      rw [e]
      exact ⟨ht, (u ⟨t, ht⟩).isLt, hA ⟨t, ht⟩⟩
    · have e : Uof (2 * l / 3) v t = (v ⟨t, ht⟩).val := by simp only [Uof, dif_pos ht]
      rw [e]
      exact ⟨ht, (v ⟨t, ht⟩).isLt, hB ⟨t, ht⟩⟩
  · rintro ⟨hA, hB, hOk⟩
    refine ⟨fun i => ?_, fun j => ?_, hOk⟩
    · obtain ⟨ht, hX, h⟩ := hA i.val (Nat.zero_le _) i.isLt
      simp only [Uof, dif_pos i.isLt] at h
      exact h
    · obtain ⟨ht, hX, h⟩ := hB j.val (Nat.zero_le _) j.isLt
      simp only [Uof, dif_pos j.isLt] at h
      exact h

theorem feas_lift (K : ℕ) (d1 d2 : ℕ → ℕ → Prop) {Z : ℕ}
    (A : Fin m → Fin Z → Bool) (B : Fin n → Fin Z → Bool) (U V : ℕ → ℕ)
    (hF : Feas m n K d1 d2 (MAof A) (MAof B) U V) :
    ∃ (u : Fin m → Fin Z) (v : Fin n → Fin Z),
      Feas m n K d1 d2 (MAof A) (MAof B) (Uof K u) (Uof K v) ∧
      (∀ i : Fin m, (u i).val = U i.val) ∧ (∀ j : Fin n, (v j).val = V j.val) := by
  obtain ⟨hA, hB, hOk⟩ := hF
  have hA' : ∀ i : Fin m, U i.val < Z := fun i => by
    obtain ⟨_, hX, _⟩ := hA i.val (Nat.zero_le _) i.isLt
    exact hX
  have hB' : ∀ j : Fin n, V j.val < Z := fun j => by
    obtain ⟨_, hX, _⟩ := hB j.val (Nat.zero_le _) j.isLt
    exact hX
  refine ⟨fun i => ⟨U i.val, hA' i⟩, fun j => ⟨V j.val, hB' j⟩, ⟨?_, ?_, ?_⟩, fun _ => rfl,
    fun _ => rfl⟩
  · intro t _ ht
    have : Uof K (fun i : Fin m => (⟨U i.val, hA' i⟩ : Fin Z)) t = U t := by
      simp only [Uof, dif_pos ht]
    rw [this]; exact hA t (Nat.zero_le _) ht
  · intro t _ ht
    have : Uof K (fun j : Fin n => (⟨V j.val, hB' j⟩ : Fin Z)) t = V t := by
      simp only [Uof, dif_pos ht]
    rw [this]; exact hB t (Nat.zero_le _) ht
  · rw [res_congr' (U' := U) (V' := V) _ (fun t ht => by simp only [Uof, dif_pos ht])
      (fun t ht => by simp only [Uof, dif_pos ht])]
    exact hOk

theorem maof_le {k Z : ℕ} (A : Fin k → Fin Z → Bool) (t X : ℕ) (h : MAof A t X) : X < Z := by
  obtain ⟨_, hX, _⟩ := h
  exact hX

end Iface

end PEqualNP.Outside.L_lib_2447

namespace PEqualNP.Outside.L_lib_2447

open PEqualNP.CircuitLowerBounds

def AgreeExc (k : ℕ) (x y : List Bool) : Prop :=
  x.length = y.length ∧ ∀ q, q ≠ k → x.getD q false = y.getD q false

theorem agree_app_r {k : ℕ} {x y : List Bool} (R : List Bool) (h : AgreeExc k x y) :
    AgreeExc k (x ++ R) (y ++ R) := by
  refine ⟨by simp [h.1], fun q hq => ?_⟩
  by_cases hl : q < x.length
  · have hl' : q < y.length := by rw [← h.1]; exact hl
    rw [List.getD_append _ _ _ _ hl, List.getD_append _ _ _ _ hl']
    exact h.2 q hq
  · have hl' : y.length ≤ q := by rw [← h.1]; exact not_lt.mp hl
    rw [List.getD_append_right _ _ _ _ (not_lt.mp hl), List.getD_append_right _ _ _ _ hl', h.1]

theorem agree_app_l {k : ℕ} {x y : List Bool} (L : List Bool) (h : AgreeExc k x y) :
    AgreeExc (L.length + k) (L ++ x) (L ++ y) := by
  refine ⟨by simp [h.1], fun q hq => ?_⟩
  by_cases hl : q < L.length
  · rw [List.getD_append _ _ _ _ hl, List.getD_append _ _ _ _ hl]
  · rw [List.getD_append_right _ _ _ _ (not_lt.mp hl), List.getD_append_right _ _ _ _ (not_lt.mp hl)]
    exact h.2 _ (by omega)

def evg (g : Gate) (x : List Bool) : Bool :=
  g.op.eval (g.inputs.map fun i => x.getD i false)

theorem wires_cons (g : Gate) (gs : List Gate) (o : ℕ) (x : List Bool) :
    (Circuit.mk (g :: gs) o).wires x = (Circuit.mk gs o).wires (x ++ [evg g x]) := rfl

def Dep (gs : List Gate) (o N k : ℕ) : Prop :=
  ∃ x y : List Bool, x.length = N ∧ AgreeExc k x y ∧
    ((Circuit.mk gs o).wires x).getD o false ≠ ((Circuit.mk gs o).wires y).getD o false

theorem dep_lt {gs : List Gate} {o N k : ℕ} (h : Dep gs o N k) : k < N := by
  obtain ⟨x, y, hx, ha, hne⟩ := h
  by_contra hk
  apply hne
  have hxy : x = y := by
    apply List.ext_getElem ha.1
    intro i h1 h2
    have h3 := ha.2 i (by omega)
    rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at h3
  rw [hxy]

theorem dep_nil {o N k : ℕ} (h : Dep [] o N k) : k = o := by
  obtain ⟨x, y, hx, ha, hne⟩ := h
  by_contra hk
  exact hne (ha.2 o (fun h => hk h.symm))

theorem dep_step {g : Gate} {gs : List Gate} {o N k : ℕ} (h : Dep (g :: gs) o N k) :
    Dep gs o (N + 1) k ∨ (k ∈ g.inputs ∧ Dep gs o (N + 1) N) := by
  obtain ⟨x, y, hx, ha, hne⟩ := h
  rw [wires_cons, wires_cons] at hne
  have hy : y.length = N := by rw [← ha.1]; exact hx
  by_cases h2 : ((Circuit.mk gs o).wires (x ++ [evg g x])).getD o false =
      ((Circuit.mk gs o).wires (y ++ [evg g x])).getD o false
  · right
    have hv : evg g x ≠ evg g y := by
      intro hv
      rw [← hv] at hne
      exact hne h2
    refine ⟨?_, y ++ [evg g x], y ++ [evg g y], by simp [hy], ⟨by simp, ?_⟩, ?_⟩
    · by_contra hk
      apply hv
      unfold evg
      congr 1
      apply List.map_congr_left
      intro i hi
      exact ha.2 i (fun h => hk (h ▸ hi))
    · intro q hq
      by_cases hl : q < y.length
      · rw [List.getD_append _ _ _ _ hl, List.getD_append _ _ _ _ hl]
      · rw [List.getD_append_right _ _ _ _ (not_lt.mp hl),
          List.getD_append_right _ _ _ _ (not_lt.mp hl),
          List.getD_eq_default _ _ (by simp only [List.length_singleton]; omega),
          List.getD_eq_default _ _ (by simp only [List.length_singleton]; omega)]
    · rw [← h2]
      exact hne
  · left
    exact ⟨x ++ [evg g x], y ++ [evg g x], by simp [hx], agree_app_r _ ha, h2⟩

theorem cone_core (gs : List Gate) : ∀ (N o : ℕ) (P : Finset ℕ),
    (∀ g ∈ gs, g.inputs.length ≤ 2) → (∀ k ∈ P, Dep gs o N k) → P.card ≤ gs.length + 1 := by
  induction gs with
  | nil =>
    intro N o P _ hP
    have hsub : P ⊆ {o} := fun k hk => Finset.mem_singleton.mpr (dep_nil (hP k hk))
    simpa using Finset.card_le_card hsub
  | cons g gs ih =>
    intro N o P hF hP
    classical
    have hF' : ∀ g' ∈ gs, g'.inputs.length ≤ 2 := fun g' hg' => hF g' (List.mem_cons_of_mem _ hg')
    by_cases hall : ∀ k ∈ P, Dep gs o (N + 1) k
    · have h0 := ih (N + 1) o P hF' hall
      simp only [List.length_cons]
      omega
    · have hN : Dep gs o (N + 1) N := by
        by_contra hN
        apply hall
        intro k hk
        rcases dep_step (hP k hk) with h | h
        · exact h
        · exact absurd h.2 hN
      have hNP : N ∉ P := fun h => lt_irrefl N (dep_lt (hP N h))
      have hNQ : N ∉ P.filter (fun k => Dep gs o (N + 1) k) :=
        fun h => hNP (Finset.mem_filter.mp h).1
      have h1 := ih (N + 1) o (insert N (P.filter (fun k => Dep gs o (N + 1) k))) hF' (by
        intro k hk
        rcases Finset.mem_insert.mp hk with h | hk
        · rw [h]
          exact hN
        · exact (Finset.mem_filter.mp hk).2)
      rw [Finset.card_insert_of_notMem hNQ] at h1
      have hsub : P ⊆ P.filter (fun k => Dep gs o (N + 1) k) ∪ g.inputs.toFinset := by
        intro k hk
        rcases dep_step (hP k hk) with h | h
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk, h⟩)
        · exact Finset.mem_union_right _ (List.mem_toFinset.mpr h.1)
      have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h3 : g.inputs.toFinset.card ≤ 2 :=
        (List.toFinset_card_le _).trans (hF g List.mem_cons_self)
      simp only [List.length_cons]
      omega

theorem cone_bound (G : Circuit) (N : ℕ) (hF : PEqualNP.MetaComplexity.FanInTwo G)
    (hR : PEqualNP.MetaComplexity.NestedCover.ReadsBack N G) (P : Finset ℕ)
    (hP : ∀ k ∈ P, ∃ x y : List Bool, x.length = N ∧ AgreeExc k x y ∧
      (G.wires x).getD G.output false ≠ (G.wires y).getD G.output false) :
    P.card ≤ G.size + 1 := by
  obtain ⟨gs, o⟩ := G
  exact cone_core gs N o P (fun g hg => (hF g hg).2) hP

def flat {m n : ℕ} (f : Fin m → Fin n → Bool) : List Bool :=
  (List.ofFn (fun i : Fin m => List.ofFn (fun j : Fin n => f i j))).flatten

def inp {m n Z : ℕ} (d1 d2 : Fin m → Fin n → Bool) (A : Fin m → Fin Z → Bool)
    (B : Fin n → Fin Z → Bool) : List Bool :=
  flat d1 ++ flat d2 ++ flat A ++ flat B ++ [false, true]

theorem flat_succ {m n : ℕ} (f : Fin (m + 1) → Fin n → Bool) :
    flat f = List.ofFn (fun j : Fin n => f 0 j) ++ flat (fun i : Fin m => f i.succ) := by
  unfold flat
  rw [List.ofFn_succ, List.flatten_cons]

theorem flat_len {m n : ℕ} (f : Fin m → Fin n → Bool) : (flat f).length = m * n := by
  induction m with
  | zero => simp [flat]
  | succ m ih =>
    rw [flat_succ, List.length_append, List.length_ofFn, ih]
    ring

theorem gR (L x : List Bool) (q : ℕ) : (L ++ x).getD (L.length + q) false = x.getD q false := by
  rw [List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem flat_get {m n : ℕ} (f : Fin m → Fin n → Bool) (i : Fin m) (j : Fin n) :
    (flat f).getD (i.val * n + j.val) false = f i j := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    rw [flat_succ]
    refine Fin.cases ?_ (fun i' => ?_) i
    · have e : (0 : Fin (m + 1)).val * n + j.val = j.val := by simp
      rw [e, List.getD_append _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp),
        List.getElem_ofFn]
    · have e : (i'.succ).val * n + j.val =
          (List.ofFn (fun j : Fin n => f 0 j)).length + (i'.val * n + j.val) := by
        rw [List.length_ofFn, Fin.val_succ, Nat.succ_mul]
        omega
      rw [e, gR]
      exact ih (fun i => f i.succ) i'

theorem idx_lt {m n i j : ℕ} (hi : i < m) (hj : j < n) : i * n + j < m * n := by
  have h := Nat.mul_le_mul_right n (show i + 1 ≤ m by omega)
  rw [Nat.succ_mul] at h
  omega

theorem flat_agree {m n : ℕ} (f g : Fin m → Fin n → Bool) (i0 : Fin m) (j0 : Fin n)
    (h : ∀ i j, (i ≠ i0 ∨ j ≠ j0) → f i j = g i j) :
    AgreeExc (i0.val * n + j0.val) (flat f) (flat g) := by
  refine ⟨by rw [flat_len, flat_len], fun q hq => ?_⟩
  by_cases hl : q < m * n
  · have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0
        simp at hl
      · exact h0
    have hi : q / n < m := by
      rw [Nat.div_lt_iff_lt_mul hn]
      exact hl
    have hj : q % n < n := Nat.mod_lt _ hn
    have e : q / n * n + q % n = q := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod q n
    have h1 := flat_get f ⟨q / n, hi⟩ ⟨q % n, hj⟩
    have h2 := flat_get g ⟨q / n, hi⟩ ⟨q % n, hj⟩
    simp only [e] at h1 h2
    rw [h1, h2]
    apply h
    by_cases ha : (⟨q / n, hi⟩ : Fin m) = i0
    · right
      intro hb
      apply hq
      have a := congrArg Fin.val ha
      have b := congrArg Fin.val hb
      simp only at a b
      rw [← a, ← b]
      exact e.symm
    · left
      exact ha
  · rw [List.getD_eq_default _ _ (by rw [flat_len]; omega),
      List.getD_eq_default _ _ (by rw [flat_len]; omega)]

section inpLemmas

variable {m n Z : ℕ} (d1 d2 : Fin m → Fin n → Bool) (A : Fin m → Fin Z → Bool)
  (B : Fin n → Fin Z → Bool)

theorem inp_len : (inp d1 d2 A B).length = 2 * m * n + (m + n) * Z + 2 := by
  simp only [inp, List.length_append, flat_len, List.length_cons, List.length_nil]
  ring

theorem inp_at1 (q : ℕ) (hq : q < m * n) :
    (inp d1 d2 A B).getD q false = (flat d1).getD q false := by
  unfold inp
  rw [List.getD_append _ _ _ _ (by simp only [List.length_append, flat_len]; omega),
    List.getD_append _ _ _ _ (by simp only [List.length_append, flat_len]; omega),
    List.getD_append _ _ _ _ (by simp only [List.length_append, flat_len]; omega),
    List.getD_append _ _ _ _ (by simp only [flat_len]; omega)]

theorem inp_at2 (q : ℕ) (hq : q < m * n) :
    (inp d1 d2 A B).getD (m * n + q) false = (flat d2).getD q false := by
  unfold inp
  rw [List.getD_append _ _ _ _ (by simp only [List.length_append, flat_len]; omega),
    List.getD_append _ _ _ _ (by simp only [List.length_append, flat_len]; omega),
    List.getD_append _ _ _ _ (by simp only [List.length_append, flat_len]; omega)]
  have h := gR (flat d1) (flat d2) q
  rw [flat_len] at h
  exact h

theorem inp_atA (q : ℕ) (hq : q < m * Z) :
    (inp d1 d2 A B).getD (2 * m * n + q) false = (flat A).getD q false := by
  have e : 2 * m * n = m * n + m * n := by ring
  rw [e]
  unfold inp
  rw [List.getD_append _ _ _ _ (by simp only [List.length_append, flat_len]; omega),
    List.getD_append _ _ _ _ (by simp only [List.length_append, flat_len]; omega)]
  have h := gR (flat d1 ++ flat d2) (flat A) q
  rw [List.length_append, flat_len, flat_len] at h
  exact h

theorem inp_atB (q : ℕ) (hq : q < n * Z) :
    (inp d1 d2 A B).getD (2 * m * n + m * Z + q) false = (flat B).getD q false := by
  have e : 2 * m * n = m * n + m * n := by ring
  rw [e]
  unfold inp
  rw [List.getD_append _ _ _ _ (by simp only [List.length_append, flat_len]; omega)]
  have h := gR (flat d1 ++ flat d2 ++ flat A) (flat B) q
  rw [List.length_append, List.length_append, flat_len, flat_len, flat_len] at h
  exact h

theorem inp_get1 (i : Fin m) (j : Fin n) :
    (inp d1 d2 A B).getD (i.val * n + j.val) false = d1 i j := by
  rw [inp_at1 d1 d2 A B _ (idx_lt i.isLt j.isLt), flat_get]

theorem inp_get2 (i : Fin m) (j : Fin n) :
    (inp d1 d2 A B).getD (m * n + i.val * n + j.val) false = d2 i j := by
  rw [Nat.add_assoc, inp_at2 d1 d2 A B _ (idx_lt i.isLt j.isLt), flat_get]

theorem inp_getA (i : Fin m) (w : Fin Z) :
    (inp d1 d2 A B).getD (2 * m * n + i.val * Z + w.val) false = A i w := by
  rw [Nat.add_assoc, inp_atA d1 d2 A B _ (idx_lt i.isLt w.isLt), flat_get]

theorem inp_getB (j : Fin n) (w : Fin Z) :
    (inp d1 d2 A B).getD (2 * m * n + m * Z + j.val * Z + w.val) false = B j w := by
  rw [Nat.add_assoc, inp_atB d1 d2 A B _ (idx_lt j.isLt w.isLt), flat_get]

theorem inp_getT : (inp d1 d2 A B).getD (2 * m * n + (m + n) * Z + 1) false = true := by
  have h := gR (flat d1 ++ flat d2 ++ flat A ++ flat B) [false, true] 1
  have hl : (flat d1 ++ flat d2 ++ flat A ++ flat B).length = 2 * m * n + (m + n) * Z := by
    simp only [List.length_append, flat_len]
    ring
  rw [hl] at h
  exact h

theorem inp_agree1 (d1' : Fin m → Fin n → Bool) (i0 : Fin m) (j0 : Fin n)
    (h : ∀ i j, (i ≠ i0 ∨ j ≠ j0) → d1 i j = d1' i j) :
    AgreeExc (i0.val * n + j0.val) (inp d1 d2 A B) (inp d1' d2 A B) := by
  unfold inp
  exact agree_app_r _ (agree_app_r _ (agree_app_r _ (agree_app_r _ (flat_agree d1 d1' i0 j0 h))))

theorem inp_agree2 (d2' : Fin m → Fin n → Bool) (i0 : Fin m) (j0 : Fin n)
    (h : ∀ i j, (i ≠ i0 ∨ j ≠ j0) → d2 i j = d2' i j) :
    AgreeExc (m * n + i0.val * n + j0.val) (inp d1 d2 A B) (inp d1 d2' A B) := by
  have h0 := agree_app_l (flat d1) (flat_agree d2 d2' i0 j0 h)
  rw [flat_len, ← Nat.add_assoc] at h0
  unfold inp
  exact agree_app_r _ (agree_app_r _ (agree_app_r _ h0))

theorem inp_agreeA (A' : Fin m → Fin Z → Bool) (i0 : Fin m) (w0 : Fin Z)
    (h : ∀ i w, (i ≠ i0 ∨ w ≠ w0) → A i w = A' i w) :
    AgreeExc (2 * m * n + i0.val * Z + w0.val) (inp d1 d2 A B) (inp d1 d2 A' B) := by
  have h0 := agree_app_l (flat d1 ++ flat d2) (flat_agree A A' i0 w0 h)
  have e : (flat d1 ++ flat d2).length + (i0.val * Z + w0.val) =
      2 * m * n + i0.val * Z + w0.val := by
    rw [List.length_append, flat_len, flat_len]
    ring
  rw [e] at h0
  unfold inp
  exact agree_app_r _ (agree_app_r _ h0)

theorem inp_agreeB (B' : Fin n → Fin Z → Bool) (j0 : Fin n) (w0 : Fin Z)
    (h : ∀ j w, (j ≠ j0 ∨ w ≠ w0) → B j w = B' j w) :
    AgreeExc (2 * m * n + m * Z + j0.val * Z + w0.val) (inp d1 d2 A B) (inp d1 d2 A B') := by
  have h0 := agree_app_l (flat d1 ++ flat d2 ++ flat A) (flat_agree B B' j0 w0 h)
  have e : (flat d1 ++ flat d2 ++ flat A).length + (j0.val * Z + w0.val) =
      2 * m * n + m * Z + j0.val * Z + w0.val := by
    rw [List.length_append, List.length_append, flat_len, flat_len, flat_len]
    ring
  rw [e] at h0
  unfold inp
  exact agree_app_r _ h0

end inpLemmas

end PEqualNP.Outside.L_lib_2447

namespace PEqualNP.Outside.L_lib_2447

open PEqualNP.CircuitLowerBounds

section Rec
variable {m n K : ℕ} {d1 d2 : ℕ → ℕ → Prop} {MA MB : ℕ → ℕ → Prop}

theorem fw_rec (i j X Y : ℕ) (hne : (i, j, X, Y) ≠ ((0, 0, K, K) : St4)) :
    Run m n K d1 d2 MA MB (0, 0, K, K) (i, j, X, Y) ↔
      ((1 ≤ Y ∧ X + 1 ≤ K ∧ K + 1 ≤ Y ∧ Y ≤ 2 * K ∧ i < m ∧ j < n) ∧ d1 i j ∧
          Run m n K d1 d2 MA MB (0, 0, K, K) (i, j, X + 1, Y - 1)) ∨
      ((1 ≤ X ∧ K + 1 ≤ X ∧ X ≤ 2 * K ∧ Y + 1 ≤ K ∧ i < m ∧ j < n) ∧ d2 i j ∧
          Run m n K d1 d2 MA MB (0, 0, K, K) (i, j, X - 1, Y + 1)) ∨
      ((1 ≤ i ∧ i ≤ m ∧ X = K) ∧
          ∃ X0, Run m n K d1 d2 MA MB (0, 0, K, K) (i - 1, j, X0, Y) ∧ MA (i - 1) X0) ∨
      ((1 ≤ j ∧ j ≤ n ∧ Y = K) ∧
          ∃ Y0, Run m n K d1 d2 MA MB (0, 0, K, K) (i, j - 1, X, Y0) ∧ MB (j - 1) Y0) := by
  constructor
  · intro h
    rcases Relation.ReflTransGen.cases_tail h with heq | ⟨s, hrun, hstep⟩
    · exact (hne heq).elim
    · generalize hs' : ((i, j, X, Y) : St4) = s' at hstep
      cases hstep with
      | cA i0 j0 X0 Y0 hi hM =>
        simp only [Prod.mk.injEq] at hs'
        obtain ⟨h1, h2, h3, h4⟩ := hs'
        subst h1 h2 h3 h4
        exact Or.inr (Or.inr (Or.inl ⟨⟨by omega, by omega, rfl⟩, X0, by simpa using hrun,
          by simpa using hM⟩))
      | cB i0 j0 X0 Y0 hj hM =>
        simp only [Prod.mk.injEq] at hs'
        obtain ⟨h1, h2, h3, h4⟩ := hs'
        subst h1 h2 h3 h4
        exact Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega, rfl⟩, Y0, by simpa using hrun,
          by simpa using hM⟩))
      | t1 i0 j0 X0 Y0 hi hj hd h1' h2' h3' =>
        simp only [Prod.mk.injEq] at hs'
        obtain ⟨h1, h2, h3, h4⟩ := hs'
        subst h1 h2 h3 h4
        exact Or.inl ⟨⟨by omega, by omega, by omega, by omega, hi, hj⟩, hd, by simpa using hrun⟩
      | t2 i0 j0 X0 Y0 hi hj hd h1' h2' h3' =>
        simp only [Prod.mk.injEq] at hs'
        obtain ⟨h1, h2, h3, h4⟩ := hs'
        subst h1 h2 h3 h4
        exact Or.inr (Or.inl ⟨⟨by omega, by omega, by omega, by omega, hi, hj⟩, hd,
          by simpa using hrun⟩)
  · rintro (⟨⟨g1, g2, g3, g4, hi, hj⟩, hd, hr⟩ | ⟨⟨g1, g2, g3, g4, hi, hj⟩, hd, hr⟩ |
      ⟨⟨g1, g2, g3⟩, X0, hr, hM⟩ | ⟨⟨g1, g2, g3⟩, Y0, hr, hM⟩)
    · obtain ⟨Y1, rfl⟩ : ∃ Y1, Y = Y1 + 1 := ⟨Y - 1, by omega⟩
      rw [Nat.add_sub_cancel] at hr
      exact hr.tail (Step.t1 i j X Y1 hi hj hd (by omega) (by omega) (by omega))
    · obtain ⟨X1, rfl⟩ : ∃ X1, X = X1 + 1 := ⟨X - 1, by omega⟩
      rw [Nat.add_sub_cancel] at hr
      exact hr.tail (Step.t2 i j X1 Y hi hj hd (by omega) (by omega) (by omega))
    · obtain ⟨i0, rfl⟩ : ∃ i0, i = i0 + 1 := ⟨i - 1, by omega⟩
      rw [Nat.add_sub_cancel] at hr hM
      rw [g3]
      exact hr.tail (Step.cA i0 j X0 Y (by omega) hM)
    · obtain ⟨j0, rfl⟩ : ∃ j0, j = j0 + 1 := ⟨j - 1, by omega⟩
      rw [Nat.add_sub_cancel] at hr hM
      rw [g3]
      exact hr.tail (Step.cB i j0 X Y0 (by omega) hM)

theorem bw_rec (i j X Y : ℕ) (hne : (i, j, X, Y) ≠ ((m, n, K, K) : St4)) :
    Run m n K d1 d2 MA MB (i, j, X, Y) (m, n, K, K) ↔
      (i < m ∧ MA i X ∧ Run m n K d1 d2 MA MB (i + 1, j, K, Y) (m, n, K, K)) ∨
      (j < n ∧ MB j Y ∧ Run m n K d1 d2 MA MB (i, j + 1, X, K) (m, n, K, K)) ∨
      ((1 ≤ X ∧ X ≤ K ∧ K ≤ Y ∧ Y + 1 ≤ 2 * K ∧ i < m ∧ j < n) ∧ d1 i j ∧
          Run m n K d1 d2 MA MB (i, j, X - 1, Y + 1) (m, n, K, K)) ∨
      ((1 ≤ Y ∧ K ≤ X ∧ X + 1 ≤ 2 * K ∧ Y ≤ K ∧ i < m ∧ j < n) ∧ d2 i j ∧
          Run m n K d1 d2 MA MB (i, j, X + 1, Y - 1) (m, n, K, K)) := by
  constructor
  · intro h
    rcases Relation.ReflTransGen.cases_head h with heq | ⟨s, hstep, hrun⟩
    · exact (hne heq).elim
    · generalize hs' : ((i, j, X, Y) : St4) = s' at hstep
      cases hstep with
      | cA i0 j0 X0 Y0 hi hM =>
        simp only [Prod.mk.injEq] at hs'
        obtain ⟨h1, h2, h3, h4⟩ := hs'
        subst h1 h2 h3 h4
        exact Or.inl ⟨hi, hM, hrun⟩
      | cB i0 j0 X0 Y0 hj hM =>
        simp only [Prod.mk.injEq] at hs'
        obtain ⟨h1, h2, h3, h4⟩ := hs'
        subst h1 h2 h3 h4
        exact Or.inr (Or.inl ⟨hj, hM, hrun⟩)
      | t1 i0 j0 X0 Y0 hi hj hd h1' h2' h3' =>
        simp only [Prod.mk.injEq] at hs'
        obtain ⟨h1, h2, h3, h4⟩ := hs'
        subst h1 h2 h3 h4
        exact Or.inr (Or.inr (Or.inl ⟨⟨by omega, by omega, by omega, by omega, hi, hj⟩, hd,
          by simpa using hrun⟩))
      | t2 i0 j0 X0 Y0 hi hj hd h1' h2' h3' =>
        simp only [Prod.mk.injEq] at hs'
        obtain ⟨h1, h2, h3, h4⟩ := hs'
        subst h1 h2 h3 h4
        exact Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega, by omega, by omega, hi, hj⟩, hd,
          by simpa using hrun⟩))
  · rintro (⟨hi, hM, hr⟩ | ⟨hj, hM, hr⟩ | ⟨⟨g1, g2, g3, g4, hi, hj⟩, hd, hr⟩ |
      ⟨⟨g1, g2, g3, g4, hi, hj⟩, hd, hr⟩)
    · exact Relation.ReflTransGen.head (Step.cA i j X Y hi hM) hr
    · exact Relation.ReflTransGen.head (Step.cB i j X Y hj hM) hr
    · obtain ⟨X1, rfl⟩ : ∃ X1, X = X1 + 1 := ⟨X - 1, by omega⟩
      rw [Nat.add_sub_cancel] at hr
      exact Relation.ReflTransGen.head (Step.t1 i j X1 Y hi hj hd (by omega) (by omega) (by omega)) hr
    · obtain ⟨Y1, rfl⟩ : ∃ Y1, Y = Y1 + 1 := ⟨Y - 1, by omega⟩
      rw [Nat.add_sub_cancel] at hr
      exact Relation.ReflTransGen.head (Step.t2 i j X Y1 hi hj hd (by omega) (by omega) (by omega)) hr

theorem run_valid {s : St4} (h : Run m n K d1 d2 MA MB (0, 0, K, K) s) :
    s.1 ≤ m ∧ s.2.1 ≤ n ∧ s.2.2.1 ≤ 2 * K ∧ s.2.2.2 ≤ 2 * K := by
  induction h with
  | refl => exact ⟨Nat.zero_le _, Nat.zero_le _, by dsimp only; omega, by dsimp only; omega⟩
  | tail _ hst ih =>
    cases hst <;> dsimp only at ih ⊢ <;> exact ⟨by omega, by omega, by omega, by omega⟩

end Rec

abbrev NN (m n K : ℕ) : ℕ := 2 * m * n + (m + n) * (2 * K + 1) + 2

def gx {N : ℕ} (x : Fin N → Bool) (k : ℕ) : Bool := if h : k < N then x ⟨k, h⟩ else false

def d1x (m n : ℕ) {N : ℕ} (x : Fin N → Bool) (i j : ℕ) : Prop :=
  i < m ∧ j < n ∧ gx x (i * n + j) = true

def d2x (m n : ℕ) {N : ℕ} (x : Fin N → Bool) (i j : ℕ) : Prop :=
  i < m ∧ j < n ∧ gx x (m * n + i * n + j) = true

def MAx (m n K : ℕ) {N : ℕ} (x : Fin N → Bool) (t X : ℕ) : Prop :=
  t < m ∧ X < 2 * K + 1 ∧ gx x (2 * m * n + t * (2 * K + 1) + X) = true

def MBx (m n K : ℕ) {N : ℕ} (x : Fin N → Bool) (t X : ℕ) : Prop :=
  t < n ∧ X < 2 * K + 1 ∧ gx x (2 * m * n + m * (2 * K + 1) + t * (2 * K + 1) + X) = true

abbrev Runx (m n K : ℕ) (x : Fin (NN m n K) → Bool) : St4 → St4 → Prop :=
  Run m n K (d1x m n x) (d2x m n x) (MAx m n K x) (MBx m n K x)

noncomputable def fwS (m n K : ℕ) (s : St4) : Bld.Sig (NN m n K) :=
  fun x => @decide (Runx m n K x (0, 0, K, K) s) (Classical.propDecidable _)

noncomputable def bwS (m n K : ℕ) (s : St4) : Bld.Sig (NN m n K) :=
  fun x => @decide (Runx m n K x s (m, n, K, K)) (Classical.propDecidable _)

noncomputable def pAS (m n K : ℕ) (i j X Y : ℕ) : Bld.Sig (NN m n K) :=
  fun x => @decide (∃ X0, X0 ≤ X ∧ Runx m n K x (0, 0, K, K) (i, j, X0, Y) ∧ MAx m n K x i X0)
    (Classical.propDecidable _)

noncomputable def pBS (m n K : ℕ) (i j X Y : ℕ) : Bld.Sig (NN m n K) :=
  fun x => @decide (∃ Y0, Y0 ≤ Y ∧ Runx m n K x (0, 0, K, K) (i, j, X, Y0) ∧ MBx m n K x j Y0)
    (Classical.propDecidable _)

def inS (N : ℕ) (k : ℕ) : Bld.Sig N := fun x => gx x k

theorem inS_mem (N k : ℕ) (h : k < N) : inS N k ∈ Set.range (Bld.inputSig N) :=
  ⟨⟨k, h⟩, funext fun x => by simp [Bld.inputSig, inS, gx, h]⟩

theorem fwS_iff (m n K : ℕ) (s : St4) (x : Fin (NN m n K) → Bool) :
    fwS m n K s x = true ↔ Runx m n K x (0, 0, K, K) s := by
  unfold fwS; exact @decide_eq_true_iff _ (Classical.propDecidable _)

theorem bwS_iff (m n K : ℕ) (s : St4) (x : Fin (NN m n K) → Bool) :
    bwS m n K s x = true ↔ Runx m n K x s (m, n, K, K) := by
  unfold bwS; exact @decide_eq_true_iff _ (Classical.propDecidable _)

theorem pAS_iff (m n K i j X Y : ℕ) (x : Fin (NN m n K) → Bool) :
    pAS m n K i j X Y x = true ↔
      ∃ X0, X0 ≤ X ∧ Runx m n K x (0, 0, K, K) (i, j, X0, Y) ∧ MAx m n K x i X0 := by
  unfold pAS; exact @decide_eq_true_iff _ (Classical.propDecidable _)

theorem pBS_iff (m n K i j X Y : ℕ) (x : Fin (NN m n K) → Bool) :
    pBS m n K i j X Y x = true ↔
      ∃ Y0, Y0 ≤ Y ∧ Runx m n K x (0, 0, K, K) (i, j, X, Y0) ∧ MBx m n K x j Y0 := by
  unfold pBS; exact @decide_eq_true_iff _ (Classical.propDecidable _)

theorem term_iff {N : ℕ} (g : Prop) [Decidable g] (f : Bld.Sig N) (x : Fin N → Bool) (Q : Prop)
    (h : g → (f x = true ↔ Q)) :
    ((if g then f else (fun _ => false)) x = true) ↔ (g ∧ Q) := by
  by_cases hg : g
  · rw [if_pos hg]; exact ⟨fun hf => ⟨hg, (h hg).mp hf⟩, fun hq => (h hg).mpr hq.2⟩
  · rw [if_neg hg]; exact ⟨fun hf => (Bool.false_ne_true hf).elim, fun hq => (hg hq.1).elim⟩

theorem fwS_start (m n K : ℕ) : fwS m n K (0, 0, K, K) = fun _ => true := by
  funext x
  exact (fwS_iff m n K _ x).mpr Relation.ReflTransGen.refl

theorem bwS_end (m n K : ℕ) : bwS m n K (m, n, K, K) = fun _ => true := by
  funext x
  exact (bwS_iff m n K _ x).mpr Relation.ReflTransGen.refl

theorem fwS_eq (m n K i j X Y : ℕ) (hne : (i, j, X, Y) ≠ ((0, 0, K, K) : St4)) :
    fwS m n K (i, j, X, Y) =
      Bld.bor
        (Bld.bor
          (if (1 ≤ Y ∧ X + 1 ≤ K ∧ K + 1 ≤ Y ∧ Y ≤ 2 * K ∧ i < m ∧ j < n) then
            Bld.ban (inS _ (i * n + j)) (fwS m n K (i, j, X + 1, Y - 1)) else (fun _ => false))
          (if (1 ≤ X ∧ K + 1 ≤ X ∧ X ≤ 2 * K ∧ Y + 1 ≤ K ∧ i < m ∧ j < n) then
            Bld.ban (inS _ (m * n + i * n + j)) (fwS m n K (i, j, X - 1, Y + 1))
            else (fun _ => false)))
        (Bld.bor
          (if (1 ≤ i ∧ i ≤ m ∧ X = K) then pAS m n K (i - 1) j (2 * K) Y else (fun _ => false))
          (if (1 ≤ j ∧ j ≤ n ∧ Y = K) then pBS m n K i (j - 1) X (2 * K)
            else (fun _ => false))) := by
  funext x
  rw [Bool.eq_iff_iff]
  simp only [Bld.bor, Bool.or_eq_true]
  rw [or_assoc]
  rw [fwS_iff]
  refine (fw_rec i j X Y hne).trans ?_
  refine or_congr ?_ (or_congr ?_ (or_congr ?_ ?_))
  · symm; refine term_iff _ _ x _ (fun hg => ?_)
    simp only [Bld.ban, inS, fwS_iff, Bool.and_eq_true, d1x]
    exact ⟨fun h => ⟨⟨hg.2.2.2.2.1, hg.2.2.2.2.2, h.1⟩, h.2⟩, fun h => ⟨h.1.2.2, h.2⟩⟩
  · symm; refine term_iff _ _ x _ (fun hg => ?_)
    simp only [Bld.ban, inS, fwS_iff, Bool.and_eq_true, d2x]
    exact ⟨fun h => ⟨⟨hg.2.2.2.2.1, hg.2.2.2.2.2, h.1⟩, h.2⟩, fun h => ⟨h.1.2.2, h.2⟩⟩
  · symm; refine term_iff _ _ x _ (fun hg => ?_)
    simp only [pAS_iff]
    constructor
    · rintro ⟨X0, -, hr, hM⟩; exact ⟨X0, hr, hM⟩
    · rintro ⟨X0, hr, hM⟩; exact ⟨X0, by have := hM.2.1; omega, hr, hM⟩
  · symm; refine term_iff _ _ x _ (fun hg => ?_)
    simp only [pBS_iff]
    constructor
    · rintro ⟨Y0, -, hr, hM⟩; exact ⟨Y0, hr, hM⟩
    · rintro ⟨Y0, hr, hM⟩; exact ⟨Y0, by have := hM.2.1; omega, hr, hM⟩

theorem pAS_eq (m n K i j X Y : ℕ) :
    pAS m n K i j X Y =
      Bld.bor (if 1 ≤ X then pAS m n K i j (X - 1) Y else (fun _ => false))
        (if (i < m ∧ X < 2 * K + 1) then
          Bld.ban (inS _ (2 * m * n + i * (2 * K + 1) + X)) (fwS m n K (i, j, X, Y))
          else (fun _ => false)) := by
  funext x
  rw [Bool.eq_iff_iff]
  simp only [Bld.bor, Bool.or_eq_true]
  rw [term_iff (1 ≤ X) (pAS m n K i j (X - 1) Y) x _ (fun _ => Iff.rfl),
    term_iff (i < m ∧ X < 2 * K + 1) _ x _ (fun _ => Iff.rfl)]
  simp only [pAS_iff, Bld.ban, inS, fwS_iff, Bool.and_eq_true, MAx]
  constructor
  · rintro ⟨X0, hle, hr, hM⟩
    rcases Nat.lt_or_ge X0 X with h | h
    · exact Or.inl ⟨by omega, X0, by omega, hr, hM⟩
    · have hXX : X0 = X := by omega
      subst hXX
      exact Or.inr ⟨⟨hM.1, hM.2.1⟩, hM.2.2, hr⟩
  · rintro (⟨h1, X0, hle, hr, hM⟩ | ⟨⟨h1, h2⟩, hg, hr⟩)
    · exact ⟨X0, by omega, hr, hM⟩
    · exact ⟨X, le_rfl, hr, h1, h2, hg⟩

theorem pBS_eq (m n K i j X Y : ℕ) :
    pBS m n K i j X Y =
      Bld.bor (if 1 ≤ Y then pBS m n K i j X (Y - 1) else (fun _ => false))
        (if (j < n ∧ Y < 2 * K + 1) then
          Bld.ban (inS _ (2 * m * n + m * (2 * K + 1) + j * (2 * K + 1) + Y))
            (fwS m n K (i, j, X, Y))
          else (fun _ => false)) := by
  funext x
  rw [Bool.eq_iff_iff]
  simp only [Bld.bor, Bool.or_eq_true]
  rw [term_iff (1 ≤ Y) (pBS m n K i j X (Y - 1)) x _ (fun _ => Iff.rfl),
    term_iff (j < n ∧ Y < 2 * K + 1) _ x _ (fun _ => Iff.rfl)]
  simp only [pBS_iff, Bld.ban, inS, fwS_iff, Bool.and_eq_true, MBx]
  constructor
  · rintro ⟨Y0, hle, hr, hM⟩
    rcases Nat.lt_or_ge Y0 Y with h | h
    · exact Or.inl ⟨by omega, Y0, by omega, hr, hM⟩
    · have hYY : Y0 = Y := by omega
      subst hYY
      exact Or.inr ⟨⟨hM.1, hM.2.1⟩, hM.2.2, hr⟩
  · rintro (⟨h1, Y0, hle, hr, hM⟩ | ⟨⟨h1, h2⟩, hg, hr⟩)
    · exact ⟨Y0, by omega, hr, hM⟩
    · exact ⟨Y, le_rfl, hr, h1, h2, hg⟩

theorem bwS_eq (m n K i j X Y : ℕ) (hne : (i, j, X, Y) ≠ ((m, n, K, K) : St4))
    (hX : X ≤ 2 * K) (hY : Y ≤ 2 * K) :
    bwS m n K (i, j, X, Y) =
      Bld.bor
        (Bld.bor
          (if i < m then Bld.ban (inS _ (2 * m * n + i * (2 * K + 1) + X))
            (bwS m n K (i + 1, j, K, Y)) else (fun _ => false))
          (if j < n then Bld.ban (inS _ (2 * m * n + m * (2 * K + 1) + j * (2 * K + 1) + Y))
            (bwS m n K (i, j + 1, X, K)) else (fun _ => false)))
        (Bld.bor
          (if (1 ≤ X ∧ X ≤ K ∧ K ≤ Y ∧ Y + 1 ≤ 2 * K ∧ i < m ∧ j < n) then
            Bld.ban (inS _ (i * n + j)) (bwS m n K (i, j, X - 1, Y + 1)) else (fun _ => false))
          (if (1 ≤ Y ∧ K ≤ X ∧ X + 1 ≤ 2 * K ∧ Y ≤ K ∧ i < m ∧ j < n) then
            Bld.ban (inS _ (m * n + i * n + j)) (bwS m n K (i, j, X + 1, Y - 1))
            else (fun _ => false))) := by
  funext x
  rw [Bool.eq_iff_iff]
  simp only [Bld.bor, Bool.or_eq_true]
  rw [or_assoc]
  rw [bwS_iff]
  refine (bw_rec i j X Y hne).trans ?_
  refine or_congr ?_ (or_congr ?_ (or_congr ?_ ?_))
  · symm; refine term_iff _ _ x _ (fun hg => ?_)
    simp only [Bld.ban, inS, bwS_iff, Bool.and_eq_true, MAx]
    exact ⟨fun h => ⟨⟨hg, by omega, h.1⟩, h.2⟩, fun h => ⟨h.1.2.2, h.2⟩⟩
  · symm; refine term_iff _ _ x _ (fun hg => ?_)
    simp only [Bld.ban, inS, bwS_iff, Bool.and_eq_true, MBx]
    exact ⟨fun h => ⟨⟨hg, by omega, h.1⟩, h.2⟩, fun h => ⟨h.1.2.2, h.2⟩⟩
  · symm; refine term_iff _ _ x _ (fun hg => ?_)
    simp only [Bld.ban, inS, bwS_iff, Bool.and_eq_true, d1x]
    exact ⟨fun h => ⟨⟨hg.2.2.2.2.1, hg.2.2.2.2.2, h.1⟩, h.2⟩, fun h => ⟨h.1.2.2, h.2⟩⟩
  · symm; refine term_iff _ _ x _ (fun hg => ?_)
    simp only [Bld.ban, inS, bwS_iff, Bool.and_eq_true, d2x]
    exact ⟨fun h => ⟨⟨hg.2.2.2.2.1, hg.2.2.2.2.2, h.1⟩, h.2⟩, fun h => ⟨h.1.2.2, h.2⟩⟩

end PEqualNP.Outside.L_lib_2447

namespace PEqualNP.Outside.L_lib_2447

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (Monotone2)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack)
open Bld

section Comb
variable {N : ℕ}

theorem memB {S : Set (Sig N)} {f : Sig N} (h : f ∈ S) : BuildN S {f} 0 :=
  idle (by intro g hg; rw [Set.mem_singleton_iff.mp hg]; exact h)

theorem bor2 {S : Set (Sig N)} {f g : Sig N} {a b : ℕ} (H1 : BuildN S {f} a)
    (H2 : BuildN S {g} b) : BuildN S {bor f g} (a + b + 1) := by
  have h2 : BuildN (S ∪ {f}) {g} b := relax H2 Set.subset_union_left le_rfl le_rfl
  have h3 := seq H1 h2
  have h4 : BuildN (S ∪ ({f} ∪ {g})) {bor f g} 1 :=
    orG (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
  exact relax (seq h3 h4) le_rfl Set.subset_union_right le_rfl

theorem ban2 {S : Set (Sig N)} {f g : Sig N} {a b : ℕ} (H1 : BuildN S {f} a)
    (H2 : BuildN S {g} b) : BuildN S {ban f g} (a + b + 1) := by
  have h2 : BuildN (S ∪ {f}) {g} b := relax H2 Set.subset_union_left le_rfl le_rfl
  have h3 := seq H1 h2
  have h4 : BuildN (S ∪ ({f} ∪ {g})) {ban f g} 1 :=
    andG (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
  exact relax (seq h3 h4) le_rfl Set.subset_union_right le_rfl

theorem guardB {S : Set (Sig N)} (g : Prop) [Decidable g] (f : Sig N) (c : ℕ)
    (hF : (fun _ => false) ∈ S) (H : g → BuildN S {f} c) :
    BuildN S {if g then f else (fun _ => false)} c := by
  by_cases hg : g
  · rw [if_pos hg]; exact H hg
  · rw [if_neg hg]; exact relax (memB hF) le_rfl le_rfl (Nat.zero_le _)

theorem rankBuild {α : Type} [Fintype α] (A : Set (Sig N)) (F : α → Sig N) (ρ : α → ℕ) (c : ℕ)
    (H : ∀ a, BuildN (A ∪ {f | ∃ b, ρ b < ρ a ∧ f = F b}) {F a} c) :
    BuildN A (Set.range F) (Fintype.card α * c) := by
  classical
  have key : ∀ r, BuildN A {f | ∃ b, ρ b < r ∧ f = F b}
      ((Finset.univ.filter (fun a => ρ a < r)).card * c) := by
    intro r
    induction r with
    | zero =>
      refine relax (idle (A := A) (B := ∅) (by simp)) le_rfl ?_ (Nat.zero_le _)
      rintro f ⟨b, hb, -⟩
      omega
    | succ r ih =>
      have hl := listBuild (A := A ∪ {f | ∃ b, ρ b < r ∧ f = F b})
        (Finset.univ.filter (fun a => ρ a = r)).toList F c (by
          intro a ha
          rw [Finset.mem_toList, Finset.mem_filter] at ha
          have := H a
          rw [ha.2] at this
          exact this)
      rw [Finset.length_toList] at hl
      refine relax (seq ih hl) le_rfl ?_ ?_
      · rintro f ⟨b, hb, rfl⟩
        rcases Nat.lt_or_ge (ρ b) r with h | h
        · exact Or.inl ⟨b, h, rfl⟩
        · exact Or.inr ⟨b, by
            rw [Finset.mem_toList, Finset.mem_filter]
            exact ⟨Finset.mem_univ _, by omega⟩, rfl⟩
      · rw [← Nat.add_mul]
        refine Nat.mul_le_mul_right c ?_
        rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum (fun a _ => ?_)
        split_ifs <;> omega
  obtain ⟨R, hR⟩ : ∃ R, ∀ a, ρ a < R :=
    ⟨Finset.univ.sup ρ + 1, fun a => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ a))⟩
  refine relax (key R) le_rfl ?_ (Nat.mul_le_mul_right c (Finset.card_le_univ _))
  rintro f ⟨a, rfl⟩
  exact ⟨a, hR a, rfl⟩

def anySig (gs : List (Sig N)) : Sig N := fun x => gs.any (fun g => g x)

theorem orChainG {A : Set (Sig N)} (hF : (fun _ => false) ∈ A) :
    ∀ gs : List (Sig N), (∀ g ∈ gs, g ∈ A) → BuildN A {anySig gs} gs.length := by
  intro gs
  induction gs with
  | nil =>
    intro _
    refine idle ?_
    intro f hf
    rw [Set.mem_singleton_iff.mp hf]
    exact hF
  | cons g gs ih =>
    intro hg
    have h1 := ih (fun h hh => hg h (List.mem_cons_of_mem g hh))
    have h2 := orG (A := A ∪ {anySig gs}) (f := g) (g := anySig gs)
      (Or.inl (hg g List.mem_cons_self)) (Or.inr rfl)
    refine relax (seq h1 h2) le_rfl ?_ (by simp)
    intro f hf
    rw [Set.mem_singleton_iff.mp hf]
    right
    show anySig (g :: gs) = bor g (anySig gs)
    funext x
    simp [anySig, bor]

theorem anyBuild {β : Type} [Fintype β] {A : Set (Sig N)} (hF : (fun _ => false) ∈ A)
    (T : β → Sig N) (c : ℕ) (H : ∀ b, BuildN A {T b} c) :
    BuildN A {anySig ((Finset.univ : Finset β).toList.map T)} (Fintype.card β * (c + 1)) := by
  have h1 := univBuild T c H
  have h2 := orChainG (A := A ∪ Set.range T) (Or.inl hF) ((Finset.univ : Finset β).toList.map T)
    (by
      intro g hg
      obtain ⟨b, -, rfl⟩ := List.mem_map.mp hg
      exact Or.inr ⟨b, rfl⟩)
  rw [List.length_map, Finset.length_toList, Finset.card_univ] at h2
  refine relax (seq h1 h2) le_rfl Set.subset_union_right ?_
  rw [Nat.mul_add, Nat.mul_one]

theorem any_iff {β : Type} [Fintype β] (T : β → Sig N) (x : Fin N → Bool) :
    anySig ((Finset.univ : Finset β).toList.map T) x = true ↔ ∃ b, T b x = true := by
  simp only [anySig, List.any_eq_true, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨g, ⟨b, rfl⟩, h⟩; exact ⟨b, h⟩
  · rintro ⟨b, h⟩; exact ⟨T b, ⟨b, rfl⟩, h⟩

end Comb

section Idx
variable (m n K : ℕ)

theorem k1_lt {i j : ℕ} (hi : i < m) (hj : j < n) : i * n + j < NN m n K := by
  have := idx_lt hi hj
  have e : 2 * m * n = m * n + m * n := by ring
  show i * n + j < 2 * m * n + (m + n) * (2 * K + 1) + 2
  omega

theorem k2_lt {i j : ℕ} (hi : i < m) (hj : j < n) : m * n + i * n + j < NN m n K := by
  have := idx_lt hi hj
  have e : 2 * m * n = m * n + m * n := by ring
  show m * n + i * n + j < 2 * m * n + (m + n) * (2 * K + 1) + 2
  omega

theorem kA_lt {i X : ℕ} (hi : i < m) (hX : X < 2 * K + 1) :
    2 * m * n + i * (2 * K + 1) + X < NN m n K := by
  have := idx_lt hi hX
  have e : (m + n) * (2 * K + 1) = m * (2 * K + 1) + n * (2 * K + 1) := by ring
  show 2 * m * n + i * (2 * K + 1) + X < 2 * m * n + (m + n) * (2 * K + 1) + 2
  omega

theorem kB_lt {j Y : ℕ} (hj : j < n) (hY : Y < 2 * K + 1) :
    2 * m * n + m * (2 * K + 1) + j * (2 * K + 1) + Y < NN m n K := by
  have := idx_lt hj hY
  have e : (m + n) * (2 * K + 1) = m * (2 * K + 1) + n * (2 * K + 1) := by ring
  show 2 * m * n + m * (2 * K + 1) + j * (2 * K + 1) + Y <
    2 * m * n + (m + n) * (2 * K + 1) + 2
  omega

end Idx

abbrev StF (m n K : ℕ) := Fin (m + 1) × Fin (n + 1) × Fin (2 * K + 1) × Fin (2 * K + 1)

def dev (K X Y : ℕ) : ℕ := (X - K) + (K - X) + ((Y - K) + (K - Y))

noncomputable def F1 (m n K : ℕ) : StF m n K ⊕ (StF m n K ⊕ StF m n K) → Sig (NN m n K) :=
  Sum.elim (fun σ => fwS m n K (σ.1.val, σ.2.1.val, σ.2.2.1.val, σ.2.2.2.val))
    (Sum.elim (fun σ => pAS m n K σ.1.val σ.2.1.val σ.2.2.1.val σ.2.2.2.val)
      (fun σ => pBS m n K σ.1.val σ.2.1.val σ.2.2.1.val σ.2.2.2.val))

def rho1 (m n K : ℕ) : StF m n K ⊕ (StF m n K ⊕ StF m n K) → ℕ :=
  Sum.elim (fun σ => (σ.1.val + σ.2.1.val) * (4 * K + 4) + dev K σ.2.2.1.val σ.2.2.2.val)
    (Sum.elim (fun σ => (σ.1.val + σ.2.1.val) * (4 * K + 4) + (2 * K + 1 + σ.2.2.1.val))
      (fun σ => (σ.1.val + σ.2.1.val) * (4 * K + 4) + (2 * K + 1 + σ.2.2.2.val)))

section P1
variable (m n K : ℕ) (A : Set (Sig (NN m n K))) (r0 : ℕ)

theorem mem_fw (i j X Y : ℕ) (hi : i ≤ m) (hj : j ≤ n) (hX : X ≤ 2 * K) (hY : Y ≤ 2 * K)
    (hr : (i + j) * (4 * K + 4) + dev K X Y < r0) :
    fwS m n K (i, j, X, Y) ∈ A ∪ {f | ∃ b, rho1 m n K b < r0 ∧ f = F1 m n K b} :=
  Or.inr ⟨Sum.inl (⟨i, by omega⟩, ⟨j, by omega⟩, ⟨X, by omega⟩, ⟨Y, by omega⟩), hr, rfl⟩

theorem mem_pA (i j X Y : ℕ) (hi : i ≤ m) (hj : j ≤ n) (hX : X ≤ 2 * K) (hY : Y ≤ 2 * K)
    (hr : (i + j) * (4 * K + 4) + (2 * K + 1 + X) < r0) :
    pAS m n K i j X Y ∈ A ∪ {f | ∃ b, rho1 m n K b < r0 ∧ f = F1 m n K b} :=
  Or.inr ⟨Sum.inr (Sum.inl (⟨i, by omega⟩, ⟨j, by omega⟩, ⟨X, by omega⟩, ⟨Y, by omega⟩)), hr, rfl⟩

theorem mem_pB (i j X Y : ℕ) (hi : i ≤ m) (hj : j ≤ n) (hX : X ≤ 2 * K) (hY : Y ≤ 2 * K)
    (hr : (i + j) * (4 * K + 4) + (2 * K + 1 + Y) < r0) :
    pBS m n K i j X Y ∈ A ∪ {f | ∃ b, rho1 m n K b < r0 ∧ f = F1 m n K b} :=
  Or.inr ⟨Sum.inr (Sum.inr (⟨i, by omega⟩, ⟨j, by omega⟩, ⟨X, by omega⟩, ⟨Y, by omega⟩)), hr, rfl⟩

end P1

theorem build1 (m n K : ℕ) (A : Set (Sig (NN m n K)))
    (hin : ∀ k, k < NN m n K → inS _ k ∈ A) (hT : (fun _ => true) ∈ A)
    (hF : (fun _ => false) ∈ A) :
    ∀ p, BuildN (A ∪ {f | ∃ b, rho1 m n K b < rho1 m n K p ∧ f = F1 m n K b})
      {F1 m n K p} 5 := by
  rintro (⟨i, j, X, Y⟩ | ⟨i, j, X, Y⟩ | ⟨i, j, X, Y⟩)
  · have hi := i.isLt
    have hj := j.isLt
    have hX := X.isLt
    have hY := Y.isLt
    show BuildN (A ∪ {f | ∃ b, rho1 m n K b <
        (i.val + j.val) * (4 * K + 4) + dev K X.val Y.val ∧ f = F1 m n K b})
      {fwS m n K (i.val, j.val, X.val, Y.val)} 5
    by_cases hst : ((i.val, j.val, X.val, Y.val) : St4) = (0, 0, K, K)
    · rw [hst, fwS_start]
      exact relax (memB (Or.inl hT)) le_rfl le_rfl (Nat.zero_le _)
    · rw [fwS_eq m n K _ _ _ _ hst]
      refine relax (bor2 (bor2 (guardB _ _ 1 (Or.inl hF) (fun hg => ?_))
        (guardB _ _ 1 (Or.inl hF) (fun hg => ?_)))
        (bor2 (guardB _ _ 0 (Or.inl hF) (fun hg => ?_))
          (guardB _ _ 0 (Or.inl hF) (fun hg => ?_)))) le_rfl le_rfl (by norm_num)
      · exact ban2 (memB (Or.inl (hin _ (k1_lt m n K hg.2.2.2.2.1 hg.2.2.2.2.2))))
          (memB (mem_fw m n K A _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
            (by unfold dev; omega)))
      · exact ban2 (memB (Or.inl (hin _ (k2_lt m n K hg.2.2.2.2.1 hg.2.2.2.2.2))))
          (memB (mem_fw m n K A _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
            (by unfold dev; omega)))
      · have e : (i.val + j.val) * (4 * K + 4) =
            ((i.val - 1) + j.val) * (4 * K + 4) + (4 * K + 4) := by
          rw [show i.val + j.val = ((i.val - 1) + j.val) + 1 by omega, Nat.add_mul, Nat.one_mul]
        exact memB (mem_pA m n K A _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
          (by
            generalize ((i.val - 1) + j.val) * (4 * K + 4) = Q at e ⊢
            omega))
      · have e : (i.val + j.val) * (4 * K + 4) =
            (i.val + (j.val - 1)) * (4 * K + 4) + (4 * K + 4) := by
          rw [show i.val + j.val = (i.val + (j.val - 1)) + 1 by omega, Nat.add_mul, Nat.one_mul]
        exact memB (mem_pB m n K A _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
          (by
            generalize (i.val + (j.val - 1)) * (4 * K + 4) = Q at e ⊢
            omega))
  · have hi := i.isLt
    have hj := j.isLt
    have hX := X.isLt
    have hY := Y.isLt
    show BuildN (A ∪ {f | ∃ b, rho1 m n K b <
        (i.val + j.val) * (4 * K + 4) + (2 * K + 1 + X.val) ∧ f = F1 m n K b})
      {pAS m n K i.val j.val X.val Y.val} 5
    rw [pAS_eq]
    refine relax (bor2 (guardB _ _ 0 (Or.inl hF) (fun hg => ?_))
      (guardB _ _ 1 (Or.inl hF) (fun hg => ?_))) le_rfl le_rfl (by norm_num)
    · exact memB (mem_pA m n K A _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
        (by omega))
    · exact ban2 (memB (Or.inl (hin _ (kA_lt m n K hg.1 hg.2))))
        (memB (mem_fw m n K A _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
          (by unfold dev; omega)))
  · have hi := i.isLt
    have hj := j.isLt
    have hX := X.isLt
    have hY := Y.isLt
    show BuildN (A ∪ {f | ∃ b, rho1 m n K b <
        (i.val + j.val) * (4 * K + 4) + (2 * K + 1 + Y.val) ∧ f = F1 m n K b})
      {pBS m n K i.val j.val X.val Y.val} 5
    rw [pBS_eq]
    refine relax (bor2 (guardB _ _ 0 (Or.inl hF) (fun hg => ?_))
      (guardB _ _ 1 (Or.inl hF) (fun hg => ?_))) le_rfl le_rfl (by norm_num)
    · exact memB (mem_pB m n K A _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
        (by omega))
    · exact ban2 (memB (Or.inl (hin _ (kB_lt m n K hg.1 hg.2))))
        (memB (mem_fw m n K A _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
          (by unfold dev; omega)))

noncomputable def F2 (m n K : ℕ) : StF m n K → Sig (NN m n K) :=
  fun σ => bwS m n K (σ.1.val, σ.2.1.val, σ.2.2.1.val, σ.2.2.2.val)

def rho2 (m n K : ℕ) : StF m n K → ℕ :=
  fun σ => ((m - σ.1.val) + (n - σ.2.1.val)) * (4 * K + 4) +
    (2 * K - dev K σ.2.2.1.val σ.2.2.2.val)

theorem mem_bw (m n K : ℕ) (A : Set (Sig (NN m n K))) (r0 : ℕ) (i j X Y : ℕ) (hi : i ≤ m)
    (hj : j ≤ n) (hX : X ≤ 2 * K) (hY : Y ≤ 2 * K)
    (hr : ((m - i) + (n - j)) * (4 * K + 4) + (2 * K - dev K X Y) < r0) :
    bwS m n K (i, j, X, Y) ∈ A ∪ {f | ∃ b, rho2 m n K b < r0 ∧ f = F2 m n K b} :=
  Or.inr ⟨(⟨i, by omega⟩, ⟨j, by omega⟩, ⟨X, by omega⟩, ⟨Y, by omega⟩), hr, rfl⟩

theorem build2 (m n K : ℕ) (A : Set (Sig (NN m n K)))
    (hin : ∀ k, k < NN m n K → inS _ k ∈ A) (hT : (fun _ => true) ∈ A)
    (hF : (fun _ => false) ∈ A) :
    ∀ p, BuildN (A ∪ {f | ∃ b, rho2 m n K b < rho2 m n K p ∧ f = F2 m n K b})
      {F2 m n K p} 7 := by
  rintro ⟨i, j, X, Y⟩
  have hi := i.isLt
  have hj := j.isLt
  have hX := X.isLt
  have hY := Y.isLt
  show BuildN (A ∪ {f | ∃ b, rho2 m n K b <
      ((m - i.val) + (n - j.val)) * (4 * K + 4) + (2 * K - dev K X.val Y.val) ∧
        f = F2 m n K b})
    {bwS m n K (i.val, j.val, X.val, Y.val)} 7
  by_cases hst : ((i.val, j.val, X.val, Y.val) : St4) = (m, n, K, K)
  · rw [hst, bwS_end]
    exact relax (memB (Or.inl hT)) le_rfl le_rfl (Nat.zero_le _)
  · rw [bwS_eq m n K _ _ _ _ hst (by omega) (by omega)]
    refine relax (bor2 (bor2 (guardB _ _ 1 (Or.inl hF) (fun hg => ?_))
      (guardB _ _ 1 (Or.inl hF) (fun hg => ?_)))
      (bor2 (guardB _ _ 1 (Or.inl hF) (fun hg => ?_))
        (guardB _ _ 1 (Or.inl hF) (fun hg => ?_)))) le_rfl le_rfl (by norm_num)
    · have e : ((m - i.val) + (n - j.val)) * (4 * K + 4) =
          ((m - (i.val + 1)) + (n - j.val)) * (4 * K + 4) + (4 * K + 4) := by
        rw [show (m - i.val) + (n - j.val) = ((m - (i.val + 1)) + (n - j.val)) + 1 by omega,
          Nat.add_mul, Nat.one_mul]
      exact ban2 (memB (Or.inl (hin _ (kA_lt m n K hg hX))))
        (memB (mem_bw m n K A _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
          (by
            generalize ((m - (i.val + 1)) + (n - j.val)) * (4 * K + 4) = Q at e ⊢
            omega)))
    · have e : ((m - i.val) + (n - j.val)) * (4 * K + 4) =
          ((m - i.val) + (n - (j.val + 1))) * (4 * K + 4) + (4 * K + 4) := by
        rw [show (m - i.val) + (n - j.val) = ((m - i.val) + (n - (j.val + 1))) + 1 by omega,
          Nat.add_mul, Nat.one_mul]
      exact ban2 (memB (Or.inl (hin _ (kB_lt m n K hg hY))))
        (memB (mem_bw m n K A _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
          (by
            generalize ((m - i.val) + (n - (j.val + 1))) * (4 * K + 4) = Q at e ⊢
            omega)))
    · exact ban2 (memB (Or.inl (hin _ (k1_lt m n K hg.2.2.2.2.1 hg.2.2.2.2.2))))
        (memB (mem_bw m n K A _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
          (by unfold dev; omega)))
    · exact ban2 (memB (Or.inl (hin _ (k2_lt m n K hg.2.2.2.2.1 hg.2.2.2.2.2))))
        (memB (mem_bw m n K A _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
          (by unfold dev; omega)))

noncomputable def TA (m n K : ℕ) (iw : Fin m × Fin (2 * K + 1)) : Sig (NN m n K) :=
  anySig ((Finset.univ : Finset (Fin (n + 1) × Fin (2 * K + 1))).toList.map
    (fun jy => ban (ban (inS _ (2 * m * n + iw.1.val * (2 * K + 1) + iw.2.val))
      (fwS m n K (iw.1.val, jy.1.val, iw.2.val, jy.2.val)))
      (bwS m n K (iw.1.val + 1, jy.1.val, K, jy.2.val))))

noncomputable def TB (m n K : ℕ) (jw : Fin n × Fin (2 * K + 1)) : Sig (NN m n K) :=
  anySig ((Finset.univ : Finset (Fin (m + 1) × Fin (2 * K + 1))).toList.map
    (fun ix => ban (ban (inS _ (2 * m * n + m * (2 * K + 1) + jw.1.val * (2 * K + 1) + jw.2.val))
      (fwS m n K (ix.1.val, jw.1.val, ix.2.val, jw.2.val)))
      (bwS m n K (ix.1.val, jw.1.val + 1, ix.2.val, K))))

theorem TA_iff (m n K : ℕ) (i : Fin m) (w : Fin (2 * K + 1)) (x : Fin (NN m n K) → Bool) :
    TA m n K (i, w) x = true ↔ ∃ j Y, Runx m n K x (0, 0, K, K) (i.val, j, w.val, Y) ∧
      MAx m n K x i.val w.val ∧ Runx m n K x (i.val + 1, j, K, Y) (m, n, K, K) := by
  unfold TA
  rw [any_iff]
  simp only [ban, inS, Bool.and_eq_true, fwS_iff, bwS_iff, MAx]
  constructor
  · rintro ⟨jy, ⟨hg, hr1⟩, hr2⟩
    exact ⟨jy.1.val, jy.2.val, hr1, ⟨i.isLt, w.isLt, hg⟩, hr2⟩
  · rintro ⟨j, Y, hr1, ⟨-, -, hg⟩, hr2⟩
    have hv := run_valid hr1
    dsimp only at hv
    exact ⟨(⟨j, by omega⟩, ⟨Y, by omega⟩), ⟨hg, hr1⟩, hr2⟩

theorem TB_iff (m n K : ℕ) (j : Fin n) (w : Fin (2 * K + 1)) (x : Fin (NN m n K) → Bool) :
    TB m n K (j, w) x = true ↔ ∃ i X, Runx m n K x (0, 0, K, K) (i, j.val, X, w.val) ∧
      MBx m n K x j.val w.val ∧ Runx m n K x (i, j.val + 1, X, K) (m, n, K, K) := by
  unfold TB
  rw [any_iff]
  simp only [ban, inS, Bool.and_eq_true, fwS_iff, bwS_iff, MBx]
  constructor
  · rintro ⟨ix, ⟨hg, hr1⟩, hr2⟩
    exact ⟨ix.1.val, ix.2.val, hr1, ⟨j.isLt, w.isLt, hg⟩, hr2⟩
  · rintro ⟨i, X, hr1, ⟨-, -, hg⟩, hr2⟩
    have hv := run_valid hr1
    dsimp only at hv
    exact ⟨(⟨i, by omega⟩, ⟨X, by omega⟩), ⟨hg, hr1⟩, hr2⟩

theorem build3A (m n K : ℕ) (S : Set (Sig (NN m n K)))
    (hin : ∀ k, k < NN m n K → inS _ k ∈ S) (hF : (fun _ => false) ∈ S)
    (h1 : Set.range (F1 m n K) ⊆ S) (h2 : Set.range (F2 m n K) ⊆ S) :
    BuildN S (Set.range (TA m n K))
      (Fintype.card (Fin m × Fin (2 * K + 1)) *
        (Fintype.card (Fin (n + 1) × Fin (2 * K + 1)) * (2 + 1))) := by
  refine univBuild _ _ (fun iw => ?_)
  refine anyBuild hF _ 2 (fun jy => ?_)
  have hi := iw.1.isLt
  have hK : K < 2 * K + 1 := by omega
  refine relax (ban2 (ban2 (memB (hin _ (kA_lt m n K iw.1.isLt iw.2.isLt)))
    (memB (h1 ⟨Sum.inl (⟨iw.1.val, by omega⟩, jy.1, iw.2, jy.2), rfl⟩)))
    (memB (h2 ⟨(⟨iw.1.val + 1, by omega⟩, jy.1, ⟨K, hK⟩, jy.2), rfl⟩))) le_rfl le_rfl
    (by norm_num)

theorem build3B (m n K : ℕ) (S : Set (Sig (NN m n K)))
    (hin : ∀ k, k < NN m n K → inS _ k ∈ S) (hF : (fun _ => false) ∈ S)
    (h1 : Set.range (F1 m n K) ⊆ S) (h2 : Set.range (F2 m n K) ⊆ S) :
    BuildN S (Set.range (TB m n K))
      (Fintype.card (Fin n × Fin (2 * K + 1)) *
        (Fintype.card (Fin (m + 1) × Fin (2 * K + 1)) * (2 + 1))) := by
  refine univBuild _ _ (fun jw => ?_)
  refine anyBuild hF _ 2 (fun ix => ?_)
  have hj := jw.1.isLt
  have hK : K < 2 * K + 1 := by omega
  refine relax (ban2 (ban2 (memB (hin _ (kB_lt m n K jw.1.isLt jw.2.isLt)))
    (memB (h1 ⟨Sum.inl (ix.1, ⟨jw.1.val, by omega⟩, ix.2, jw.2), rfl⟩)))
    (memB (h2 ⟨(ix.1, ⟨jw.1.val + 1, by omega⟩, ix.2, ⟨K, hK⟩), rfl⟩))) le_rfl le_rfl
    (by norm_num)

end PEqualNP.Outside.L_lib_2447

namespace PEqualNP.Outside.L_lib_2447

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (Monotone2)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack)
open Bld

theorem size_arith (m n K c : ℕ)
    (hc : c ≤ (1 + 1) + (3 * ((m + 1) * (n + 1) * (2 * K + 1) * (2 * K + 1)) * 5 +
      ((m + 1) * (n + 1) * (2 * K + 1) * (2 * K + 1) * 7 +
        (m * (2 * K + 1) * ((n + 1) * (2 * K + 1) * (2 + 1)) +
          n * (2 * K + 1) * ((m + 1) * (2 * K + 1) * (2 + 1)))))) :
    c ≤ 32 * (m + 1) * (n + 1) * (2 * K + 1) ^ 2 := by
  have hP : 1 ≤ (m + 1) * (n + 1) * (2 * K + 1) * (2 * K + 1) := Nat.succ_le_of_lt (by positivity)
  have e1 : m * (2 * K + 1) * ((n + 1) * (2 * K + 1) * (2 + 1)) =
      3 * (m * (n + 1) * (2 * K + 1) * (2 * K + 1)) := by ring
  have e2 : n * (2 * K + 1) * ((m + 1) * (2 * K + 1) * (2 + 1)) =
      3 * ((m + 1) * n * (2 * K + 1) * (2 * K + 1)) := by ring
  have l1 : m * (n + 1) * (2 * K + 1) * (2 * K + 1) ≤ (m + 1) * (n + 1) * (2 * K + 1) * (2 * K + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ m)))
  have l2 : (m + 1) * n * (2 * K + 1) * (2 * K + 1) ≤ (m + 1) * (n + 1) * (2 * K + 1) * (2 * K + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ n)))
  have e3 : 32 * (m + 1) * (n + 1) * (2 * K + 1) ^ 2 =
      32 * ((m + 1) * (n + 1) * (2 * K + 1) * (2 * K + 1)) := by ring
  rw [e3]
  rw [e1, e2] at hc
  generalize (m + 1) * (n + 1) * (2 * K + 1) * (2 * K + 1) = P at *
  generalize m * (n + 1) * (2 * K + 1) * (2 * K + 1) = Q1 at *
  generalize (m + 1) * n * (2 * K + 1) * (2 * K + 1) = Q2 at *
  omega

theorem circuit_exists (m n K : ℕ) :
    ∃ (G : Circuit) (tapA : Fin m → Fin (2 * K + 1) → ℕ) (tapB : Fin n → Fin (2 * K + 1) → ℕ),
      Monotone2 G ∧ ReadsBack (NN m n K) G ∧ G.output < NN m n K + G.size ∧
      G.size ≤ 32 * (m + 1) * (n + 1) * (2 * K + 1) ^ 2 ∧
      (∀ i w, tapA i w < NN m n K + G.size) ∧ (∀ j w, tapB j w < NN m n K + G.size) ∧
      ∀ x : Fin (NN m n K) → Bool,
        ((G.wires (List.ofFn x)).getD G.output false = true ↔
          Runx m n K x (0, 0, K, K) (m, n, K, K)) ∧
        (∀ (i : Fin m) (w : Fin (2 * K + 1)),
          (G.wires (List.ofFn x)).getD (tapA i w) false = true ↔
            ∃ j Y, Runx m n K x (0, 0, K, K) (i.val, j, w.val, Y) ∧ MAx m n K x i.val w.val ∧
              Runx m n K x (i.val + 1, j, K, Y) (m, n, K, K)) ∧
        (∀ (j : Fin n) (w : Fin (2 * K + 1)),
          (G.wires (List.ofFn x)).getD (tapB j w) false = true ↔
            ∃ i X, Runx m n K x (0, 0, K, K) (i, j.val, X, w.val) ∧ MBx m n K x j.val w.val ∧
              Runx m n K x (i, j.val + 1, X, K) (m, n, K, K)) := by
  have B0 : BuildN (Set.range (inputSig (NN m n K)))
      ({fun _ => true} ∪ {fun _ => false}) (1 + 1) := seq (constG true) (constG false)
  have hin1 : ∀ k, k < NN m n K → inS (NN m n K) k ∈
      Set.range (inputSig (NN m n K)) ∪ ({fun _ => true} ∪ {fun _ => false}) :=
    fun k hk => Or.inl (inS_mem _ k hk)
  have hT1 : (fun _ => true) ∈
      Set.range (inputSig (NN m n K)) ∪ ({fun _ => true} ∪ {fun _ => false}) :=
    Or.inr (Or.inl rfl)
  have hF1 : (fun _ => false) ∈
      Set.range (inputSig (NN m n K)) ∪ ({fun _ => true} ∪ {fun _ => false}) :=
    Or.inr (Or.inr rfl)
  have B1 := rankBuild _ (F1 m n K) (rho1 m n K) 5 (build1 m n K _ hin1 hT1 hF1)
  have B2 := rankBuild _ (F2 m n K) (rho2 m n K) 7
    (build2 m n K (_ ∪ Set.range (F1 m n K)) (fun k hk => Or.inl (hin1 k hk)) (Or.inl hT1)
      (Or.inl hF1))
  have B3 := build3A m n K ((_ ∪ Set.range (F1 m n K)) ∪ Set.range (F2 m n K))
    (fun k hk => Or.inl (Or.inl (hin1 k hk))) (Or.inl (Or.inl hF1))
    (fun f hf => Or.inl (Or.inr hf)) (fun f hf => Or.inr hf)
  have B4 := build3B m n K (((_ ∪ Set.range (F1 m n K)) ∪ Set.range (F2 m n K)) ∪
      Set.range (TA m n K))
    (fun k hk => Or.inl (Or.inl (Or.inl (hin1 k hk)))) (Or.inl (Or.inl (Or.inl hF1)))
    (fun f hf => Or.inl (Or.inl (Or.inr hf))) (fun f hf => Or.inl (Or.inr hf))
  have Total := seq B0 (seq B1 (seq B2 (seq B3 B4)))
  obtain ⟨c, hc, gs, hlen, hrb, hmono, hw⟩ :=
    Total 0 _ (start (NN m n K)) (Set.Subset.refl _)
  have hc1 : Fintype.card (StF m n K ⊕ (StF m n K ⊕ StF m n K)) =
      3 * ((m + 1) * (n + 1) * (2 * K + 1) * (2 * K + 1)) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
  have hc2 : Fintype.card (StF m n K) = (m + 1) * (n + 1) * (2 * K + 1) * (2 * K + 1) := by
    simp only [Fintype.card_prod, Fintype.card_fin]; ring
  have hcA : Fintype.card (Fin m × Fin (2 * K + 1)) *
      (Fintype.card (Fin (n + 1) × Fin (2 * K + 1)) * (2 + 1)) =
      m * (2 * K + 1) * ((n + 1) * (2 * K + 1) * (2 + 1)) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
  have hcB : Fintype.card (Fin n × Fin (2 * K + 1)) *
      (Fintype.card (Fin (m + 1) × Fin (2 * K + 1)) * (2 + 1)) =
      n * (2 * K + 1) * ((m + 1) * (2 * K + 1) * (2 + 1)) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
  rw [hc1, hc2, hcA, hcB] at hc
  have hsz := size_arith m n K c hc
  have hK : K < 2 * K + 1 := by omega
  obtain ⟨o, ho, hov⟩ := hw (fwS m n K (m, n, K, K))
    (Or.inr (Or.inr (Or.inl ⟨Sum.inl (⟨m, by omega⟩, ⟨n, by omega⟩, ⟨K, hK⟩, ⟨K, hK⟩), rfl⟩)))
  choose tA htA hvA using fun iw : Fin m × Fin (2 * K + 1) => hw (TA m n K iw)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨iw, rfl⟩)))))
  choose tB htB hvB using fun jw : Fin n × Fin (2 * K + 1) => hw (TB m n K jw)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨jw, rfl⟩)))))
  have hlen' : gs.length = c := by omega
  refine ⟨⟨gs, o⟩, fun i w => tA (i, w), fun j w => tB (j, w), hmono, hrb, ?_, ?_, ?_, ?_, ?_⟩
  · show o < NN m n K + gs.length
    omega
  · show gs.length ≤ _
    omega
  · intro i w
    show tA (i, w) < NN m n K + gs.length
    have := htA (i, w)
    omega
  · intro j w
    show tB (j, w) < NN m n K + gs.length
    have := htB (j, w)
    omega
  · intro x
    refine ⟨?_, ?_, ?_⟩
    · show ((Circuit.mk gs 0).wires (List.ofFn x)).getD o false = true ↔ _
      rw [hov x, fwS_iff]
    · intro i w
      show ((Circuit.mk gs 0).wires (List.ofFn x)).getD (tA (i, w)) false = true ↔ _
      rw [hvA (i, w) x, TA_iff]
    · intro j w
      show ((Circuit.mk gs 0).wires (List.ofFn x)).getD (tB (j, w)) false = true ↔ _
      rw [hvB (j, w) x, TB_iff]

end PEqualNP.Outside.L_lib_2447

namespace PEqualNP.Outside.L_lib_2447

section W
variable {V : Type} [Fintype V] [DecidableEq V]

theorem ok_edge (E : V → V → Prop) (q p : V) (hE : E q p) (τ : ℤ) (hτ : 0 ≤ τ) :
    Ok E (fun v => 0 + (if v = p then τ else 0) + (if v = q then -τ else 0)) := by
  refine ⟨?_, fun P hP => ?_⟩
  · simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_const_zero]
    ring
  · rw [sum_ind P (fun v => 0 + (if v = p then τ else 0)) q (-τ), sum_ind P (fun _ => 0) p τ]
    have hpq : P p = true → P q = true := fun hp => hP p q hp hE
    have h0 : (∑ v : V, if P v = true then (0 : ℤ) else 0) = 0 := by simp
    rw [h0]
    by_cases hp : P p = true
    · rw [if_pos hp, if_pos (hpq hp)]; omega
    · rw [if_neg hp]; split_ifs <;> omega

end W

section Inst
variable (m n K : ℕ)

theorem res0_inl (U V : ℕ → ℕ) (t : Fin m) :
    (Res K (0, 0, K, K) U V : Fin m ⊕ Fin n → ℤ) (Sum.inl t) = (U t.val : ℤ) - K := by
  simp only [Res, Nat.not_lt_zero, if_false, ite_self]

theorem res0_inr (U V : ℕ → ℕ) (r : Fin n) :
    (Res K (0, 0, K, K) U V : Fin m ⊕ Fin n → ℤ) (Sum.inr r) = (V r.val : ℤ) - K := by
  simp only [Res, Nat.not_lt_zero, if_false, ite_self]

theorem res_edge1 (i0 j0 τ : ℕ) (hi : i0 < m) (hj : j0 < n) (hτ : τ ≤ K) :
    (Res K (0, 0, K, K) (fun t => if t = i0 then K - τ else K)
      (fun r => if r = j0 then K + τ else K) : Fin m ⊕ Fin n → ℤ) =
      fun v => 0 + (if v = Sum.inr ⟨j0, hj⟩ then (τ : ℤ) else 0) +
        (if v = Sum.inl ⟨i0, hi⟩ then -(τ : ℤ) else 0) := by
  funext v
  rcases v with t | r
  · rw [res0_inl]
    simp only [Sum.inl.injEq, reduceCtorEq, if_false, Fin.ext_iff]
    split_ifs <;> omega
  · rw [res0_inr]
    simp only [Sum.inr.injEq, reduceCtorEq, if_false, Fin.ext_iff]
    split_ifs <;> omega

theorem res_edge2 (i0 j0 τ : ℕ) (hi : i0 < m) (hj : j0 < n) (hτ : τ ≤ K) :
    (Res K (0, 0, K, K) (fun t => if t = i0 then K + τ else K)
      (fun r => if r = j0 then K - τ else K) : Fin m ⊕ Fin n → ℤ) =
      fun v => 0 + (if v = Sum.inl ⟨i0, hi⟩ then (τ : ℤ) else 0) +
        (if v = Sum.inr ⟨j0, hj⟩ then -(τ : ℤ) else 0) := by
  funext v
  rcases v with t | r
  · rw [res0_inl]
    simp only [Sum.inl.injEq, reduceCtorEq, if_false, Fin.ext_iff]
    split_ifs <;> omega
  · rw [res0_inr]
    simp only [Sum.inr.injEq, reduceCtorEq, if_false, Fin.ext_iff]
    split_ifs <;> omega

def singT (K kk i0 w0 : ℕ) : Fin kk → Fin (2 * K + 1) → Bool :=
  fun i w => decide (w.val = if i.val = i0 then w0 else K)

theorem maof_sing (kk i0 w0 t X : ℕ) :
    MAof (singT K kk i0 w0) t X ↔ t < kk ∧ X < 2 * K + 1 ∧ X = (if t = i0 then w0 else K) := by
  unfold MAof singT
  constructor
  · rintro ⟨ht, hX, h⟩; exact ⟨ht, hX, by simpa using h⟩
  · rintro ⟨ht, hX, h⟩; exact ⟨ht, hX, by simpa using h⟩

theorem feasP1 (i0 j0 τ : ℕ) (hi : i0 < m) (hj : j0 < n) (hτ : τ ≤ K) (d1 d2 : ℕ → ℕ → Prop)
    (hd : d1 i0 j0) :
    Feas m n K d1 d2 (MAof (singT K m i0 (K - τ))) (MAof (singT K n j0 (K + τ)))
      (fun t => if t = i0 then K - τ else K) (fun r => if r = j0 then K + τ else K) := by
  refine ⟨fun t _ ht => (maof_sing K m i0 (K - τ) t _).mpr ⟨ht, by beta_reduce; split_ifs <;> omega, rfl⟩,
    fun r _ hr => (maof_sing K n j0 (K + τ) r _).mpr ⟨hr, by beta_reduce; split_ifs <;> omega, rfl⟩, ?_⟩
  rw [res_edge1 m n K i0 j0 τ hi hj hτ]
  exact ok_edge (Ed d1 d2) (Sum.inl (⟨i0, hi⟩ : Fin m) : Fin m ⊕ Fin n) (Sum.inr (⟨j0, hj⟩ : Fin n)) hd τ (Int.natCast_nonneg _)

theorem feasP2 (i0 j0 τ : ℕ) (hi : i0 < m) (hj : j0 < n) (hτ : τ ≤ K) (d1 d2 : ℕ → ℕ → Prop)
    (hd : d2 i0 j0) :
    Feas m n K d1 d2 (MAof (singT K m i0 (K + τ))) (MAof (singT K n j0 (K - τ)))
      (fun t => if t = i0 then K + τ else K) (fun r => if r = j0 then K - τ else K) := by
  refine ⟨fun t _ ht => (maof_sing K m i0 (K + τ) t _).mpr ⟨ht, by beta_reduce; split_ifs <;> omega, rfl⟩,
    fun r _ hr => (maof_sing K n j0 (K - τ) r _).mpr ⟨hr, by beta_reduce; split_ifs <;> omega, rfl⟩, ?_⟩
  rw [res_edge2 m n K i0 j0 τ hi hj hτ]
  exact ok_edge (Ed d1 d2) (Sum.inr (⟨j0, hj⟩ : Fin n) : Fin m ⊕ Fin n) (Sum.inl (⟨i0, hi⟩ : Fin m)) hd τ (Int.natCast_nonneg _)

theorem feasN1 (i0 j0 : ℕ) (hj : j0 < n) (hK : 1 ≤ K) (d1 d2 : ℕ → ℕ → Prop)
    (hR : Reg d1 d2) (hnd : ¬ d1 i0 j0) :
    ¬ ∃ U V, Feas m n K d1 d2 (MAof (singT K m i0 (K - 1))) (MAof (singT K n j0 (K + 1))) U V := by
  rintro ⟨U, V, hA, hB, hOk⟩
  have hU : ∀ t, t < m → U t = if t = i0 then K - 1 else K :=
    fun t ht => ((maof_sing K m i0 (K - 1) t _).mp (hA t (Nat.zero_le _) ht)).2.2
  have hV : ∀ r, r < n → V r = if r = j0 then K + 1 else K :=
    fun r hr => ((maof_sing K n j0 (K + 1) r _).mp (hB r (Nat.zero_le _) hr)).2.2
  obtain ⟨q, hq1, hq2⟩ := ok_pos _ (ed_n2 hR) _ hOk (Sum.inr ⟨j0, hj⟩) (by
    rw [res0_inr, hV j0 hj, if_pos rfl]; push_cast; omega)
  obtain ⟨t, rfl, ht⟩ := ed_to_inr hq1
  rw [res0_inl, hU t.val t.isLt] at hq2
  by_cases hti : t.val = i0
  · rw [hti] at ht
    exact hnd ht
  · rw [if_neg hti] at hq2; omega

theorem feasN2 (i0 j0 : ℕ) (hi : i0 < m) (hK : 1 ≤ K) (d1 d2 : ℕ → ℕ → Prop)
    (hR : Reg d1 d2) (hnd : ¬ d2 i0 j0) :
    ¬ ∃ U V, Feas m n K d1 d2 (MAof (singT K m i0 (K + 1))) (MAof (singT K n j0 (K - 1))) U V := by
  rintro ⟨U, V, hA, hB, hOk⟩
  have hU : ∀ t, t < m → U t = if t = i0 then K + 1 else K :=
    fun t ht => ((maof_sing K m i0 (K + 1) t _).mp (hA t (Nat.zero_le _) ht)).2.2
  have hV : ∀ r, r < n → V r = if r = j0 then K - 1 else K :=
    fun r hr => ((maof_sing K n j0 (K - 1) r _).mp (hB r (Nat.zero_le _) hr)).2.2
  obtain ⟨q, hq1, hq2⟩ := ok_pos _ (ed_n2 hR) _ hOk (Sum.inl ⟨i0, hi⟩) (by
    rw [res0_inl, hU i0 hi, if_pos rfl]; push_cast; omega)
  obtain ⟨r, rfl, hr⟩ := ed_to_inl hq1
  rw [res0_inr, hV r.val r.isLt] at hq2
  by_cases hrj : r.val = j0
  · rw [hrj] at hr
    exact hnd hr
  · rw [if_neg hrj] at hq2; omega

end Inst

def plA (m n : ℕ) (i0 : Fin m) (j0 : Fin n) (ε : ℕ) (t : Fin m) : Fin (m + n) × Fin (m + n) :=
  (⟨t.val, by have := t.isLt; omega⟩,
    ⟨j0.val + t.val + (if t.val < i0.val then 0 else if t.val = i0.val then min ε 1 else 1), by
      have := t.isLt
      have := j0.isLt
      split_ifs <;> omega⟩)

def plC (m n : ℕ) (i0 : Fin m) (j0 : Fin n) (ε : ℕ) (r : Fin n) : Fin (m + n) × Fin (m + n) :=
  (⟨m + r.val, by have := r.isLt; omega⟩,
    ⟨if r.val < j0.val then r.val else if r.val = j0.val then i0.val + j0.val + (1 - min ε 1)
      else m + r.val, by
      have := r.isLt
      have := i0.isLt
      have := j0.isLt
      split_ifs <;> omega⟩)

section Pl
variable (m n : ℕ) (i0 : Fin m) (j0 : Fin n)

theorem good_pl (ε : ℕ) : GoodP (plA m n i0 j0 ε) (plC m n i0 j0 ε) := by
  have hi0 := i0.isLt
  have hj0 := j0.isLt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t t' h
    have h' := congrArg Fin.val h
    rcases t with t | t <;> rcases t' with t' | t' <;>
      simp only [Sum.elim_inl, Sum.elim_inr, plA, plC] at h'
    · exact congrArg Sum.inl (Fin.ext h')
    · exfalso; have := t.isLt; omega
    · exfalso; have := t'.isLt; omega
    · exact congrArg Sum.inr (Fin.ext (by omega))
  · intro t t' h
    have h' := congrArg Fin.val h
    rcases t with t | t <;> rcases t' with t' | t' <;>
      simp only [Sum.elim_inl, Sum.elim_inr, plA, plC] at h'
    · exact congrArg Sum.inl (Fin.ext (by split_ifs at h' <;> omega))
    · exfalso; have := t.isLt; have := t'.isLt; split_ifs at h' <;> omega
    · exfalso; have := t.isLt; have := t'.isLt; split_ifs at h' <;> omega
    · exact congrArg Sum.inr (Fin.ext (by
        have := t.isLt
        have := t'.isLt
        split_ifs at h' <;> omega))
  · intro t t' h
    have h' := Fin.lt_def.mp h
    rw [Fin.lt_def]
    simp only [plA]
    exact h'
  · intro t t' h
    have h' := Fin.lt_def.mp h
    rw [Fin.lt_def]
    simp only [plA]
    split_ifs <;> omega
  · intro t t' h
    have h' := Fin.lt_def.mp h
    rw [Fin.lt_def]
    simp only [plC]
    omega
  · intro t t' h
    have h' := Fin.lt_def.mp h
    have := t'.isLt
    rw [Fin.lt_def]
    simp only [plC]
    split_ifs <;> omega

theorem pl_bit1 : nwR (plA m n i0 j0 1 i0) (plC m n i0 j0 1 j0) := by
  have hi0 := i0.isLt
  have hj0 := j0.isLt
  constructor
  · simp only [plA, plC]; omega
  · simp only [plA, plC]; split_ifs <;> omega

theorem pl_bit0 : ¬ nwR (plA m n i0 j0 0 i0) (plC m n i0 j0 0 j0) := by
  rintro ⟨h1, h2⟩
  simp only [plA, plC] at h2
  split_ifs at h2 <;> omega

theorem pl_same (t : Fin m) (r : Fin n) (h : t ≠ i0 ∨ r ≠ j0) :
    nwR (plA m n i0 j0 1 t) (plC m n i0 j0 1 r) ↔ nwR (plA m n i0 j0 0 t) (plC m n i0 j0 0 r) := by
  have h' : t.val ≠ i0.val ∨ r.val ≠ j0.val := by
    rcases h with h | h
    · exact Or.inl (fun e => h (Fin.ext e))
    · exact Or.inr (fun e => h (Fin.ext e))
  have := t.isLt
  have := r.isLt
  have := i0.isLt
  have := j0.isLt
  simp only [nwR, plA, plC]
  split_ifs <;> omega

theorem pl_none (ε : ℕ) (t : Fin m) (r : Fin n) :
    ¬ nwR (plC m n i0 j0 ε r) (plA m n i0 j0 ε t) := by
  rintro ⟨h1, -⟩
  simp only [plA, plC] at h1
  have := t.isLt
  omega

end Pl

section Tabs
variable {m n s : ℕ}

noncomputable def T1 (a : Fin m → Fin s × Fin s) (c : Fin n → Fin s × Fin s) : Fin m → Fin n → Bool :=
  fun i j => @decide ((a i).1 < (c j).1 ∧ (c j).2 < (a i).2) (Classical.propDecidable _)

noncomputable def T2 (a : Fin m → Fin s × Fin s) (c : Fin n → Fin s × Fin s) : Fin m → Fin n → Bool :=
  fun i j => @decide ((c j).1 < (a i).1 ∧ (a i).2 < (c j).2) (Classical.propDecidable _)

theorem T1_iff (a : Fin m → Fin s × Fin s) (c : Fin n → Fin s × Fin s) (i : Fin m) (j : Fin n) :
    T1 a c i j = true ↔ nwR (a i) (c j) := by
  unfold T1; exact @decide_eq_true_iff _ (Classical.propDecidable _)

theorem T2_iff (a : Fin m → Fin s × Fin s) (c : Fin n → Fin s × Fin s) (i : Fin m) (j : Fin n) :
    T2 a c i j = true ↔ nwR (c j) (a i) := by
  unfold T2; exact @decide_eq_true_iff _ (Classical.propDecidable _)

def swp (a : Fin m → Fin s × Fin s) : Fin m → Fin s × Fin s := fun t => ((a t).2, (a t).1)

theorem good_swp (a : Fin m → Fin s × Fin s) (c : Fin n → Fin s × Fin s) (hg : GoodP a c) :
    GoodP (swp a) (swp c) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hg
  refine ⟨?_, ?_, h4, h3, h6, h5⟩
  · intro t t' h
    apply h2
    rcases t with t | t <;> rcases t' with t' | t' <;> exact h
  · intro t t' h
    apply h1
    rcases t with t | t <;> rcases t' with t' | t' <;> exact h

theorem nw_swp (u v : Fin s × Fin s) : nwR (u.2, u.1) (v.2, v.1) ↔ nwR v u :=
  ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

end Tabs

theorem decomp (k M Zz : ℕ) (hZ : 0 < Zz) (h : k < M * Zz) :
    ∃ i w, i < M ∧ w < Zz ∧ k = i * Zz + w :=
  ⟨k / Zz, k % Zz, (Nat.div_lt_iff_lt_mul hZ).mpr h, Nat.mod_lt _ hZ, (Nat.div_add_mod' k Zz).symm⟩

theorem ex_pair1 (m n : ℕ) (i0 : Fin m) (j0 : Fin n) :
    ∃ (a a' : Fin m → Fin (m + n) × Fin (m + n)) (c c' : Fin n → Fin (m + n) × Fin (m + n)),
      GoodP a c ∧ GoodP a' c' ∧ D1 a c i0.val j0.val ∧ ¬ D1 a' c' i0.val j0.val ∧
      T2 a c = T2 a' c' ∧ (∀ i j, (i ≠ i0 ∨ j ≠ j0) → T1 a c i j = T1 a' c' i j) := by
  refine ⟨plA m n i0 j0 1, plA m n i0 j0 0, plC m n i0 j0 1, plC m n i0 j0 0, good_pl m n i0 j0 1,
    good_pl m n i0 j0 0, ⟨i0.isLt, j0.isLt, pl_bit1 m n i0 j0⟩, ?_, ?_, ?_⟩
  · rintro ⟨_, _, h⟩
    exact pl_bit0 m n i0 j0 h
  · funext i j
    rw [Bool.eq_iff_iff, T2_iff, T2_iff]
    exact ⟨fun h => (pl_none m n i0 j0 1 i j h).elim, fun h => (pl_none m n i0 j0 0 i j h).elim⟩
  · intro i j h
    rw [Bool.eq_iff_iff, T1_iff, T1_iff]
    exact pl_same m n i0 j0 i j h

theorem ex_pair2 (m n : ℕ) (i0 : Fin m) (j0 : Fin n) :
    ∃ (a a' : Fin m → Fin (m + n) × Fin (m + n)) (c c' : Fin n → Fin (m + n) × Fin (m + n)),
      GoodP a c ∧ GoodP a' c' ∧ D2 a c i0.val j0.val ∧ ¬ D2 a' c' i0.val j0.val ∧
      T1 a c = T1 a' c' ∧ (∀ i j, (i ≠ i0 ∨ j ≠ j0) → T2 a c i j = T2 a' c' i j) := by
  refine ⟨swp (plA m n i0 j0 1), swp (plA m n i0 j0 0), swp (plC m n i0 j0 1),
    swp (plC m n i0 j0 0), good_swp _ _ (good_pl m n i0 j0 1), good_swp _ _ (good_pl m n i0 j0 0),
    ⟨i0.isLt, j0.isLt, (nw_swp _ _).mpr (pl_bit1 m n i0 j0)⟩, ?_, ?_, ?_⟩
  · rintro ⟨_, _, h⟩
    exact pl_bit0 m n i0 j0 ((nw_swp _ _).mp h)
  · funext i j
    rw [Bool.eq_iff_iff, T1_iff, T1_iff]
    exact ⟨fun h => (pl_none m n i0 j0 1 i j ((nw_swp _ _).mp h)).elim,
      fun h => (pl_none m n i0 j0 0 i j ((nw_swp _ _).mp h)).elim⟩
  · intro i j h
    rw [Bool.eq_iff_iff, T2_iff, T2_iff]
    exact (nw_swp _ _).trans ((pl_same m n i0 j0 i j h).trans (nw_swp _ _).symm)

theorem clr_agree {kk Z : ℕ} (T : Fin kk → Fin Z → Bool) (i0 : Fin kk) (w0 : Fin Z) :
    ∀ i w, (i ≠ i0 ∨ w ≠ w0) →
      T i w = (fun i w => if i.val = i0.val ∧ w.val = w0.val then false else T i w) i w := by
  intro i w h
  have : ¬ (i.val = i0.val ∧ w.val = w0.val) := by
    rintro ⟨h1, h2⟩
    rcases h with h | h
    · exact h (Fin.ext h1)
    · exact h (Fin.ext h2)
  show T i w = if i.val = i0.val ∧ w.val = w0.val then false else T i w
  rw [if_neg this]

theorem clr_none (K kk i0 w0 : ℕ) (hi : i0 < kk) (hw : w0 < 2 * K + 1) (X : ℕ) :
    ¬ MAof (fun (i : Fin kk) (w : Fin (2 * K + 1)) =>
      if i.val = (⟨i0, hi⟩ : Fin kk).val ∧ w.val = (⟨w0, hw⟩ : Fin (2 * K + 1)).val then false
        else singT K kk i0 w0 i w) i0 X := by
  rintro ⟨ht, hX, h⟩
  simp only [singT] at h
  by_cases hx : X = w0
  · simp [hx] at h
  · simp [hx] at h

theorem witnesses (m n K : ℕ) (hm : 0 < m) (hn : 0 < n) (hK : 1 ≤ K) (k : ℕ)
    (hk : k < 2 * m * n + (m + n) * (2 * K + 1)) :
    ∃ (a a' : Fin m → Fin (m + n) × Fin (m + n)) (c c' : Fin n → Fin (m + n) × Fin (m + n))
      (A A' : Fin m → Fin (2 * K + 1) → Bool) (B B' : Fin n → Fin (2 * K + 1) → Bool),
      GoodP a c ∧ GoodP a' c' ∧
      AgreeExc k (inp (T1 a c) (T2 a c) A B) (inp (T1 a' c') (T2 a' c') A' B') ∧
      (∃ U V, Feas m n K (D1 a c) (D2 a c) (MAof A) (MAof B) U V) ∧
      ¬ (∃ U V, Feas m n K (D1 a' c') (D2 a' c') (MAof A') (MAof B') U V) := by
  have e2 : 2 * m * n = m * n + m * n := by ring
  have e3 : (m + n) * (2 * K + 1) = m * (2 * K + 1) + n * (2 * K + 1) := by ring
  have hZ : 0 < 2 * K + 1 := by omega
  rcases Nat.lt_or_ge k (m * n) with h1 | h1
  · obtain ⟨i0, j0, hi0, hj0, rfl⟩ := decomp k m n hn h1
    obtain ⟨a, a', c, c', hg, hg', hd, hnd, hT2, hT1⟩ := ex_pair1 m n ⟨i0, hi0⟩ ⟨j0, hj0⟩
    refine ⟨a, a', c, c', singT K m i0 (K - 1), singT K m i0 (K - 1), singT K n j0 (K + 1),
      singT K n j0 (K + 1), hg, hg', ?_, ⟨_, _, feasP1 m n K i0 j0 1 hi0 hj0 hK (D1 a c) (D2 a c) hd⟩,
      feasN1 m n K i0 j0 hj0 hK _ _ (reg_of_good a' c' hg') hnd⟩
    rw [← hT2]
    exact inp_agree1 _ _ _ _ _ ⟨i0, hi0⟩ ⟨j0, hj0⟩ hT1
  rcases Nat.lt_or_ge k (2 * m * n) with h2 | h2
  · obtain ⟨q, rfl⟩ : ∃ q, k = m * n + q := ⟨k - m * n, by omega⟩
    obtain ⟨i0, j0, hi0, hj0, rfl⟩ := decomp q m n hn (by omega)
    obtain ⟨a, a', c, c', hg, hg', hd, hnd, hT1, hT2⟩ := ex_pair2 m n ⟨i0, hi0⟩ ⟨j0, hj0⟩
    refine ⟨a, a', c, c', singT K m i0 (K + 1), singT K m i0 (K + 1), singT K n j0 (K - 1),
      singT K n j0 (K - 1), hg, hg', ?_, ⟨_, _, feasP2 m n K i0 j0 1 hi0 hj0 hK (D1 a c) (D2 a c) hd⟩,
      feasN2 m n K i0 j0 hi0 hK _ _ (reg_of_good a' c' hg') hnd⟩
    rw [← hT1, ← Nat.add_assoc]
    exact inp_agree2 _ _ _ _ _ ⟨i0, hi0⟩ ⟨j0, hj0⟩ hT2
  rcases Nat.lt_or_ge k (2 * m * n + m * (2 * K + 1)) with h3 | h3
  · obtain ⟨q, rfl⟩ : ∃ q, k = 2 * m * n + q := ⟨k - 2 * m * n, by omega⟩
    obtain ⟨i0, w0, hi0, hw0, rfl⟩ := decomp q m (2 * K + 1) hZ (by omega)
    have hpos : ∃ (a : Fin m → Fin (m + n) × Fin (m + n)) (c : Fin n → Fin (m + n) × Fin (m + n)),
        GoodP a c ∧ ∃ U V, Feas m n K (D1 a c) (D2 a c) (MAof (singT K m i0 w0))
          (MAof (singT K n 0 (2 * K - w0))) U V := by
      rcases Nat.lt_or_ge K w0 with hw | hw
      · obtain ⟨a, _, c, _, hg, _, hd, _, _, _⟩ := ex_pair2 m n ⟨i0, hi0⟩ ⟨0, hn⟩
        have := feasP2 m n K i0 0 (w0 - K) hi0 hn (by omega) (D1 a c) (D2 a c) hd
        rw [show K + (w0 - K) = w0 by omega, show K - (w0 - K) = 2 * K - w0 by omega] at this
        exact ⟨a, c, hg, _, _, this⟩
      · obtain ⟨a, _, c, _, hg, _, hd, _, _, _⟩ := ex_pair1 m n ⟨i0, hi0⟩ ⟨0, hn⟩
        have := feasP1 m n K i0 0 (K - w0) hi0 hn (by omega) (D1 a c) (D2 a c) hd
        rw [show K - (K - w0) = w0 by omega, show K + (K - w0) = 2 * K - w0 by omega] at this
        exact ⟨a, c, hg, _, _, this⟩
    obtain ⟨a, c, hg, hfeas⟩ := hpos
    refine ⟨a, a, c, c, singT K m i0 w0,
      (fun (i : Fin m) (w : Fin (2 * K + 1)) =>
        if i.val = (⟨i0, hi0⟩ : Fin m).val ∧ w.val = (⟨w0, hw0⟩ : Fin (2 * K + 1)).val then false
          else singT K m i0 w0 i w), singT K n 0 (2 * K - w0), singT K n 0 (2 * K - w0),
      hg, hg, ?_, hfeas, ?_⟩
    · rw [← Nat.add_assoc]
      exact inp_agreeA _ _ _ _ _ ⟨i0, hi0⟩ ⟨w0, hw0⟩ (clr_agree _ ⟨i0, hi0⟩ ⟨w0, hw0⟩)
    · rintro ⟨U, V, hA, -, -⟩
      exact clr_none K m i0 w0 hi0 hw0 _ (hA i0 (Nat.zero_le _) hi0)
  · obtain ⟨q, rfl⟩ : ∃ q, k = 2 * m * n + m * (2 * K + 1) + q :=
      ⟨k - (2 * m * n + m * (2 * K + 1)), by omega⟩
    obtain ⟨j0, w0, hj0, hw0, rfl⟩ := decomp q n (2 * K + 1) hZ (by omega)
    have hpos : ∃ (a : Fin m → Fin (m + n) × Fin (m + n)) (c : Fin n → Fin (m + n) × Fin (m + n)),
        GoodP a c ∧ ∃ U V, Feas m n K (D1 a c) (D2 a c) (MAof (singT K m 0 (2 * K - w0)))
          (MAof (singT K n j0 w0)) U V := by
      rcases Nat.lt_or_ge w0 K with hw | hw
      · obtain ⟨a, _, c, _, hg, _, hd, _, _, _⟩ := ex_pair2 m n ⟨0, hm⟩ ⟨j0, hj0⟩
        have := feasP2 m n K 0 j0 (K - w0) hm hj0 (by omega) (D1 a c) (D2 a c) hd
        rw [show K + (K - w0) = 2 * K - w0 by omega, show K - (K - w0) = w0 by omega] at this
        exact ⟨a, c, hg, _, _, this⟩
      · obtain ⟨a, _, c, _, hg, _, hd, _, _, _⟩ := ex_pair1 m n ⟨0, hm⟩ ⟨j0, hj0⟩
        have := feasP1 m n K 0 j0 (w0 - K) hm hj0 (by omega) (D1 a c) (D2 a c) hd
        rw [show K - (w0 - K) = 2 * K - w0 by omega, show K + (w0 - K) = w0 by omega] at this
        exact ⟨a, c, hg, _, _, this⟩
    obtain ⟨a, c, hg, hfeas⟩ := hpos
    refine ⟨a, a, c, c, singT K m 0 (2 * K - w0), singT K m 0 (2 * K - w0), singT K n j0 w0,
      (fun (i : Fin n) (w : Fin (2 * K + 1)) =>
        if i.val = (⟨j0, hj0⟩ : Fin n).val ∧ w.val = (⟨w0, hw0⟩ : Fin (2 * K + 1)).val then false
          else singT K n j0 w0 i w),
      hg, hg, ?_, hfeas, ?_⟩
    · rw [← Nat.add_assoc]
      exact inp_agreeB _ _ _ _ _ ⟨j0, hj0⟩ ⟨w0, hw0⟩ (clr_agree _ ⟨j0, hj0⟩ ⟨w0, hw0⟩)
    · rintro ⟨U, V, -, hB, -⟩
      exact clr_none K n j0 w0 hj0 hw0 _ (hB j0 (Nat.zero_le _) hj0)

end PEqualNP.Outside.L_lib_2447

namespace PEqualNP.Outside.L_lib_2447

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (Monotone2)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack)

theorem ite_ci {α : Sort*} {p : Prop} [d : Decidable p] (x y : α) :
    @ite α p (Classical.propDecidable p) x y = @ite α p d x y := by
  congr

theorem runx_inp (m n K : ℕ) (a : Fin m → Fin (m + n) × Fin (m + n))
    (c : Fin n → Fin (m + n) × Fin (m + n)) (A : Fin m → Fin (2 * K + 1) → Bool)
    (B : Fin n → Fin (2 * K + 1) → Bool) :
    List.ofFn (fun k : Fin (NN m n K) => (inp (T1 a c) (T2 a c) A B).getD k.val false) =
        inp (T1 a c) (T2 a c) A B ∧
      Runx m n K (fun k : Fin (NN m n K) => (inp (T1 a c) (T2 a c) A B).getD k.val false) =
        Run m n K (D1 a c) (D2 a c) (MAof A) (MAof B) ∧
      MAx m n K (fun k : Fin (NN m n K) => (inp (T1 a c) (T2 a c) A B).getD k.val false) =
        MAof A ∧
      MBx m n K (fun k : Fin (NN m n K) => (inp (T1 a c) (T2 a c) A B).getD k.val false) =
        MAof B := by
  have hlen : (inp (T1 a c) (T2 a c) A B).length = NN m n K := inp_len _ _ _ _
  have hgx : ∀ k, k < NN m n K →
      gx (fun k : Fin (NN m n K) => (inp (T1 a c) (T2 a c) A B).getD k.val false) k =
        (inp (T1 a c) (T2 a c) A B).getD k false := by
    intro k hk
    unfold gx
    rw [dif_pos hk]
  have h1 : d1x m n (fun k : Fin (NN m n K) => (inp (T1 a c) (T2 a c) A B).getD k.val false) =
      D1 a c := by
    funext i j
    apply propext
    unfold d1x D1
    constructor
    · rintro ⟨hi, hj, hg⟩
      rw [hgx _ (k1_lt m n K hi hj), inp_get1 _ _ _ _ ⟨i, hi⟩ ⟨j, hj⟩, T1_iff] at hg
      exact ⟨hi, hj, hg⟩
    · rintro ⟨hi, hj, h⟩
      refine ⟨hi, hj, ?_⟩
      rw [hgx _ (k1_lt m n K hi hj), inp_get1 _ _ _ _ ⟨i, hi⟩ ⟨j, hj⟩, T1_iff]
      exact h
  have h2 : d2x m n (fun k : Fin (NN m n K) => (inp (T1 a c) (T2 a c) A B).getD k.val false) =
      D2 a c := by
    funext i j
    apply propext
    unfold d2x D2
    constructor
    · rintro ⟨hi, hj, hg⟩
      rw [hgx _ (k2_lt m n K hi hj), inp_get2 _ _ _ _ ⟨i, hi⟩ ⟨j, hj⟩, T2_iff] at hg
      exact ⟨hi, hj, hg⟩
    · rintro ⟨hi, hj, h⟩
      refine ⟨hi, hj, ?_⟩
      rw [hgx _ (k2_lt m n K hi hj), inp_get2 _ _ _ _ ⟨i, hi⟩ ⟨j, hj⟩, T2_iff]
      exact h
  have hA : MAx m n K (fun k : Fin (NN m n K) => (inp (T1 a c) (T2 a c) A B).getD k.val false) =
      MAof A := by
    funext t X
    apply propext
    unfold MAx MAof
    constructor
    · rintro ⟨ht, hX, hg⟩
      rw [hgx _ (kA_lt m n K ht hX), inp_getA _ _ _ _ ⟨t, ht⟩ ⟨X, hX⟩] at hg
      exact ⟨ht, hX, hg⟩
    · rintro ⟨ht, hX, h⟩
      refine ⟨ht, hX, ?_⟩
      rw [hgx _ (kA_lt m n K ht hX), inp_getA _ _ _ _ ⟨t, ht⟩ ⟨X, hX⟩]
      exact h
  have hB : MBx m n K (fun k : Fin (NN m n K) => (inp (T1 a c) (T2 a c) A B).getD k.val false) =
      MAof B := by
    funext t X
    apply propext
    unfold MBx MAof
    constructor
    · rintro ⟨ht, hX, hg⟩
      rw [hgx _ (kB_lt m n K ht hX), inp_getB _ _ _ _ ⟨t, ht⟩ ⟨X, hX⟩] at hg
      exact ⟨ht, hX, hg⟩
    · rintro ⟨ht, hX, h⟩
      refine ⟨ht, hX, ?_⟩
      rw [hgx _ (kB_lt m n K ht hX), inp_getB _ _ _ _ ⟨t, ht⟩ ⟨X, hX⟩]
      exact h
  refine ⟨?_, ?_, hA, hB⟩
  · apply List.ext_getElem
    · rw [List.length_ofFn, hlen]
    · intro i h1' h2'
      rw [List.getElem_ofFn]
      exact List.getD_eq_getElem _ _ h2'
  · show Run m n K _ _ _ _ = _
    rw [h1, h2, hA, hB]

section Core
variable (m n l : ℕ) (fits : (Fin (m + n) × Fin (m + n) → ℤ) → Prop)

def possC (a : Fin m → Fin (m + n) × Fin (m + n)) (c : Fin n → Fin (m + n) × Fin (m + n))
    (A : Fin m → Fin (2 * (2 * l / 3) + 1) → Bool) (B : Fin n → Fin (2 * (2 * l / 3) + 1) → Bool)
    (u : Fin m → Fin (2 * (2 * l / 3) + 1)) (v : Fin n → Fin (2 * (2 * l / 3) + 1)) : Prop :=
  (∀ i, A i (u i) = true) ∧ (∀ j, B j (v j) = true) ∧
    fits (fun h =>
      (∑ i, @ite ℤ (a i = h) (Classical.propDecidable _)
        (((u i).val : ℤ) - ((2 * l / 3 : ℕ) : ℤ)) 0) +
      ∑ j, @ite ℤ (c j = h) (Classical.propDecidable _)
        (((v j).val : ℤ) - ((2 * l / 3 : ℕ) : ℤ)) 0)

theorem possC_iff (a : Fin m → Fin (m + n) × Fin (m + n)) (c : Fin n → Fin (m + n) × Fin (m + n))
    (A : Fin m → Fin (2 * (2 * l / 3) + 1) → Bool) (B : Fin n → Fin (2 * (2 * l / 3) + 1) → Bool)
    (u : Fin m → Fin (2 * (2 * l / 3) + 1)) (v : Fin n → Fin (2 * (2 * l / 3) + 1)) :
    possC m n l fits a c A B u v ↔ possR l fits a c A B u v := by
  unfold possC possR
  have e : (fun h : Fin (m + n) × Fin (m + n) =>
      (∑ i, @ite ℤ (a i = h) (Classical.propDecidable _)
        (((u i).val : ℤ) - ((2 * l / 3 : ℕ) : ℤ)) 0) +
      ∑ j, @ite ℤ (c j = h) (Classical.propDecidable _)
        (((v j).val : ℤ) - ((2 * l / 3 : ℕ) : ℤ)) 0) =
      (fun h => (∑ i, if a i = h then ((u i).val : ℤ) - ((2 * l / 3 : ℕ) : ℤ) else 0) +
        ∑ j, if c j = h then ((v j).val : ℤ) - ((2 * l / 3 : ℕ) : ℤ) else 0) := by
    funext h
    congr 1 <;> exact Finset.sum_congr rfl (fun i _ => ite_ci _ _)
  rw [e]

variable (hch : ∀ w : Fin (m + n) × Fin (m + n) → ℤ,
      (∀ a h : Fin (m + n) × Fin (m + n), w a ≠ 0 → w h ≠ 0 → a ≠ h → a.1 ≠ h.1 ∧ a.2 ≠ h.2) →
      (fits w ↔ (∑ h : Fin (m + n) × Fin (m + n), w h) = 0 ∧
        (∀ h : Fin (m + n) × Fin (m + n), 3 * (w h).natAbs ≤ 2 * l) ∧
        ∀ I : Finset (Fin (m + n) × Fin (m + n)),
          (∀ h ∈ I, ∀ a : Fin (m + n) × Fin (m + n), (a.1 ≤ h.1 ∧ h.2 ≤ a.2) → a ∈ I) →
            (∑ h ∈ I, w h) ≤ 0))

include hch

theorem lift0 (a : Fin m → Fin (m + n) × Fin (m + n)) (c : Fin n → Fin (m + n) × Fin (m + n))
    (hg : GoodP a c)
    (A : Fin m → Fin (2 * (2 * l / 3) + 1) → Bool) (B : Fin n → Fin (2 * (2 * l / 3) + 1) → Bool) :
    (∃ U V, Feas m n (2 * l / 3) (D1 a c) (D2 a c) (MAof A) (MAof B) U V) ↔
      ∃ u v, possC m n l fits a c A B u v := by
  constructor
  · rintro ⟨U, V, hF⟩
    obtain ⟨u, v, hF', -, -⟩ := feas_lift (2 * l / 3) _ _ A B U V hF
    exact ⟨u, v, (possC_iff m n l fits a c A B u v).mpr
      ((poss_feas l fits hch a c hg A B u v).mpr hF')⟩
  · rintro ⟨u, v, hp⟩
    exact ⟨_, _, (poss_feas l fits hch a c hg A B u v).mp
      ((possC_iff m n l fits a c A B u v).mp hp)⟩

theorem liftA (a : Fin m → Fin (m + n) × Fin (m + n)) (c : Fin n → Fin (m + n) × Fin (m + n))
    (hg : GoodP a c)
    (A : Fin m → Fin (2 * (2 * l / 3) + 1) → Bool) (B : Fin n → Fin (2 * (2 * l / 3) + 1) → Bool)
    (i : Fin m) (w : Fin (2 * (2 * l / 3) + 1)) :
    (∃ U V, Feas m n (2 * l / 3) (D1 a c) (D2 a c) (MAof A) (MAof B) U V ∧ U i.val = w.val) ↔
      ∃ u v, possC m n l fits a c A B u v ∧ u i = w := by
  constructor
  · rintro ⟨U, V, hF, hq⟩
    obtain ⟨u, v, hF', hu, -⟩ := feas_lift (2 * l / 3) _ _ A B U V hF
    exact ⟨u, v, (possC_iff m n l fits a c A B u v).mpr
      ((poss_feas l fits hch a c hg A B u v).mpr hF'), Fin.ext ((hu i).trans hq)⟩
  · rintro ⟨u, v, hp, rfl⟩
    exact ⟨_, _, (poss_feas l fits hch a c hg A B u v).mp
      ((possC_iff m n l fits a c A B u v).mp hp), by simp only [Uof, dif_pos i.isLt]⟩

theorem liftB (a : Fin m → Fin (m + n) × Fin (m + n)) (c : Fin n → Fin (m + n) × Fin (m + n))
    (hg : GoodP a c)
    (A : Fin m → Fin (2 * (2 * l / 3) + 1) → Bool) (B : Fin n → Fin (2 * (2 * l / 3) + 1) → Bool)
    (j : Fin n) (w : Fin (2 * (2 * l / 3) + 1)) :
    (∃ U V, Feas m n (2 * l / 3) (D1 a c) (D2 a c) (MAof A) (MAof B) U V ∧ V j.val = w.val) ↔
      ∃ u v, possC m n l fits a c A B u v ∧ v j = w := by
  constructor
  · rintro ⟨U, V, hF, hq⟩
    obtain ⟨u, v, hF', -, hv⟩ := feas_lift (2 * l / 3) _ _ A B U V hF
    exact ⟨u, v, (possC_iff m n l fits a c A B u v).mpr
      ((poss_feas l fits hch a c hg A B u v).mpr hF'), Fin.ext ((hv j).trans hq)⟩
  · rintro ⟨u, v, hp, rfl⟩
    exact ⟨_, _, (poss_feas l fits hch a c hg A B u v).mp
      ((possC_iff m n l fits a c A B u v).mp hp), by simp only [Uof, dif_pos j.isLt]⟩

theorem final_core (hm : 0 < m) (hn : 0 < n) (hl : 2 ≤ l) :
    (∃ (G : Circuit) (tapA : Fin m → Fin (2 * (2 * l / 3) + 1) → ℕ)
        (tapB : Fin n → Fin (2 * (2 * l / 3) + 1) → ℕ),
      Monotone2 G ∧
      (ReadsBack (2 * m * n + (m + n) * (2 * (2 * l / 3) + 1) + 2) G ∧
        G.output < 2 * m * n + (m + n) * (2 * (2 * l / 3) + 1) + 2 + G.size) ∧
      (∀ a c, GoodP a c → ∀ A B,
        (G.wires (inp (T1 a c) (T2 a c) A B)).getD G.output false = true ↔
          ∃ u v, possC m n l fits a c A B u v) ∧
      G.size ≤ 32 * (m + 1) * (n + 1) * (2 * (2 * l / 3) + 1) ^ 2 ∧
      (∀ i w, tapA i w < 2 * m * n + (m + n) * (2 * (2 * l / 3) + 1) + 2 + G.size) ∧
      (∀ j w, tapB j w < 2 * m * n + (m + n) * (2 * (2 * l / 3) + 1) + 2 + G.size) ∧
      ∀ a c, GoodP a c → ∀ A B,
        (∀ i w, (G.wires (inp (T1 a c) (T2 a c) A B)).getD (tapA i w) false = true ↔
          ∃ u v, possC m n l fits a c A B u v ∧ u i = w) ∧
        (∀ j w, (G.wires (inp (T1 a c) (T2 a c) A B)).getD (tapB j w) false = true ↔
          ∃ u v, possC m n l fits a c A B u v ∧ v j = w)) ∧
    (∀ G, PEqualNP.MetaComplexity.FanInTwo G →
      (ReadsBack (2 * m * n + (m + n) * (2 * (2 * l / 3) + 1) + 2) G ∧
        G.output < 2 * m * n + (m + n) * (2 * (2 * l / 3) + 1) + 2 + G.size) →
      (∀ a c, GoodP a c → ∀ A B,
        (G.wires (inp (T1 a c) (T2 a c) A B)).getD G.output false = true ↔
          ∃ u v, possC m n l fits a c A B u v) →
      2 * m * n + (m + n) * (2 * (2 * l / 3) + 1) ≤ G.size + 1) := by
  constructor
  · obtain ⟨G, tapA, tapB, hM, hRB, hout, hsize, htA, htB, hsem⟩ :=
      circuit_exists m n (2 * l / 3)
    have key : ∀ (a : Fin m → Fin (m + n) × Fin (m + n)) (c : Fin n → Fin (m + n) × Fin (m + n)),
        GoodP a c → ∀ (A : Fin m → Fin (2 * (2 * l / 3) + 1) → Bool)
          (B : Fin n → Fin (2 * (2 * l / 3) + 1) → Bool),
        ((G.wires (inp (T1 a c) (T2 a c) A B)).getD G.output false = true ↔
          ∃ u v, possC m n l fits a c A B u v) ∧
        (∀ i w, (G.wires (inp (T1 a c) (T2 a c) A B)).getD (tapA i w) false = true ↔
          ∃ u v, possC m n l fits a c A B u v ∧ u i = w) ∧
        (∀ j w, (G.wires (inp (T1 a c) (T2 a c) A B)).getD (tapB j w) false = true ↔
          ∃ u v, possC m n l fits a c A B u v ∧ v j = w) := by
      intro a c hg A B
      obtain ⟨hL, hRx, hAx, hBx⟩ := runx_inp m n (2 * l / 3) a c A B
      have hs := hsem (fun k : Fin (NN m n (2 * l / 3)) =>
        (inp (T1 a c) (T2 a c) A B).getD k.val false)
      rw [hL, hRx, hAx, hBx] at hs
      have hR := reg_of_good a c hg
      have hMAb : ∀ t X, MAof A t X → X ≤ 2 * (2 * l / 3) := fun t X h => by
        have := maof_le A t X h
        omega
      have hMBb : ∀ t X, MAof B t X → X ≤ 2 * (2 * l / 3) := fun t X h => by
        have := maof_le B t X h
        omega
      refine ⟨?_, ?_, ?_⟩
      · exact hs.1.trans ((sem_out hR hMAb hMBb).trans (lift0 m n l fits hch a c hg A B))
      · intro i w
        exact (hs.2.1 i w).trans ((sem_tapA hR hMAb hMBb i.val w.val i.isLt).trans
          (liftA m n l fits hch a c hg A B i w))
      · intro j w
        exact (hs.2.2 j w).trans ((sem_tapB hR hMAb hMBb j.val w.val j.isLt).trans
          (liftB m n l fits hch a c hg A B j w))
    exact ⟨G, tapA, tapB, hM, ⟨hRB, hout⟩, fun a c hg A B => (key a c hg A B).1, hsize, htA, htB,
      fun a c hg A B => (key a c hg A B).2⟩
  · intro G hF hback hcorr
    have hK : 1 ≤ 2 * l / 3 := by omega
    have := cone_bound G (2 * m * n + (m + n) * (2 * (2 * l / 3) + 1) + 2) hF hback.1
      (Finset.range (2 * m * n + (m + n) * (2 * (2 * l / 3) + 1))) (fun k hk => by
        obtain ⟨a, a', c, c', A, A', B, B', hg, hg', hagree, hpos, hneg⟩ :=
          witnesses m n (2 * l / 3) hm hn hK k (Finset.mem_range.mp hk)
        refine ⟨_, _, inp_len _ _ _ _, hagree, ?_⟩
        have h1 := (hcorr a c hg A B).mpr ((lift0 m n l fits hch a c hg A B).mp hpos)
        intro heq
        rw [heq] at h1
        exact hneg ((lift0 m n l fits hch a' c' hg' A' B').mpr ((hcorr a' c' hg' A' B').mp h1)))
    rwa [Finset.card_range] at this

end Core

end PEqualNP.Outside.L_lib_2447

theorem PEqualNP.Outside.L_lib_2447 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ m n b l : ℕ, 0 < m → 0 < n → 0 < b → 2 ≤ l →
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
  let K := 2*l/3
  let I := Fin m
  let J := Fin n
  let nw := fun (u v : F) => u.1 < v.1 ∧ v.2 < u.2
  let good := fun (a : I → F) (c : J → F) =>
    Function.Injective (fun t : I ⊕ J => ((Sum.elim a c) t).1) ∧
    Function.Injective (fun t : I ⊕ J => ((Sum.elim a c) t).2) ∧
    StrictMono (fun i => (a i).1) ∧ StrictMono (fun i => (a i).2) ∧
    StrictMono (fun j => (c j).1) ∧ StrictMono (fun j => (c j).2)
  let realizes := fun (a : I → F) (c : J → F) (u : I → ℤ) (v : J → ℤ) =>
    fits (fun h => (∑ i, if a i = h then u i else 0) + ∑ j, if c j = h then v j else 0)
  let Z := Fin (2*K+1)
  let val := fun (w : Z) => (w.val : ℤ) - (K : ℤ)
  let possible := fun (a : I → F) (c : J → F) (A : I → Z → Bool) (B : J → Z → Bool)
      (u : I → Z) (v : J → Z) => (∀ i, A i (u i) = true) ∧ (∀ j, B j (v j) = true) ∧
        realizes a c (val ∘ u) (val ∘ v)
  let data := 2*m*n+(m+n)*(2*K+1)
  let back := fun (G : PEqualNP.CircuitLowerBounds.Circuit) =>
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (data+2) G ∧ G.output < data+2+G.size
  let ws := fun (G : PEqualNP.CircuitLowerBounds.Circuit) (a : I → F) (c : J → F)
        (A : I → Z → Bool) (B : J → Z → Bool) =>
    G.wires ((List.ofFn (fun i : I => List.ofFn (fun j : J => decide (nw (a i) (c j))))).flatten ++
      (List.ofFn (fun i : I => List.ofFn (fun j : J => decide (nw (c j) (a i))))).flatten ++
      (List.ofFn (fun i : I => List.ofFn (A i))).flatten ++
      (List.ofFn (fun j : J => List.ofFn (B j))).flatten ++ [false,true])
  let correct := fun (G : PEqualNP.CircuitLowerBounds.Circuit) =>
    ∀ a c, good a c → ∀ A B, (ws G a c A B).getD G.output false = true ↔
      ∃ u v, possible a c A B u v
  (∃ (G : PEqualNP.CircuitLowerBounds.Circuit) (tapA : I → Z → ℕ) (tapB : J → Z → ℕ),
    PEqualNP.MetaComplexity.Monotone2 G ∧ back G ∧ correct G ∧
    G.size ≤ 32*(m+1)*(n+1)*(2*K+1)^2 ∧
    (∀ i w, tapA i w < data+2+G.size) ∧ (∀ j w, tapB j w < data+2+G.size) ∧
    ∀ a c, good a c → ∀ A B,
      (∀ i w, (ws G a c A B).getD (tapA i w) false = true ↔
        ∃ u v, possible a c A B u v ∧ u i = w) ∧
      (∀ j w, (ws G a c A B).getD (tapB j w) false = true ↔
        ∃ u v, possible a c A B u v ∧ v j = w)) ∧
  (∀ G, PEqualNP.MetaComplexity.FanInTwo G → back G → correct G → data ≤ G.size+1)) := by
  intro m n b l hm hn hb hl
  intro s p D mesh C legal rim step hx vy around F V fits
  exact PEqualNP.Outside.L_lib_2447.final_core m n l fits
    (PEqualNP.Outside.L_lib_2447.fits_char (m + n) b l (by omega) hb hl) hm hn hl
