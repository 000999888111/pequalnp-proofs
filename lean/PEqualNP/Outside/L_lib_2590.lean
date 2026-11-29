import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2590.Geo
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

end PEqualNP.Outside.L_lib_2590.Geo

namespace PEqualNP.Outside.L_lib_2590.Geo.General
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

end PEqualNP.Outside.L_lib_2590.Geo.General

namespace PEqualNP.Outside.L_lib_2590.Geo.Several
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

end PEqualNP.Outside.L_lib_2590.Geo.Several

namespace PEqualNP.Outside.L_lib_2590
open PEqualNP.Outside.L_lib_2590.Geo PEqualNP.Outside.L_lib_2590.Geo.General PEqualNP.Outside.L_lib_2590.Geo.Several in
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

end PEqualNP.Outside.L_lib_2590

namespace PEqualNP.Outside.L_lib_2590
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

def ext {n : ℕ} (u : Fin n → ℤ) (x : ℕ) : ℤ := if h : x < n then u ⟨x, h⟩ else 0

def Q (n : ℕ) (u : ℕ → ℤ) (i : ℕ) : Prop := ∀ t ≤ n, ∑ k ∈ range t, u ((i + k) % n) ≤ 0

theorem mod_c (y n : ℕ) (h : y < 2 * n) : y % n = if y < n then y else y - n := by
  split_ifs with h1
  · exact Nat.mod_eq_of_lt h1
  · rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)

theorem kap1 (n c j : ℕ) (hc : c < n) (hj : j < n) :
    (j + n - c) % n < n ∧ (c + (j + n - c) % n) % n = j := by
  have h1 := mod_c (j + n - c) n (by omega)
  have h3 : (j + n - c) % n < n := Nat.mod_lt _ (by omega)
  have h2 := mod_c (c + (j + n - c) % n) n (by omega)
  generalize (j + n - c) % n = x at *
  generalize (c + x) % n = y at *
  split_ifs at h1 h2 <;> omega

theorem kap2 (n c x : ℕ) (hc : c < n) (hx : x < n) :
    (c + x) % n < n ∧ ((c + x) % n + n - c) % n = x := by
  have h1 := mod_c (c + x) n (by omega)
  have h3 : (c + x) % n < n := Nat.mod_lt _ (by omega)
  have h2 := mod_c ((c + x) % n + n - c) n (by omega)
  generalize (c + x) % n = y at *
  generalize (y + n - c) % n = z at *
  split_ifs at h1 h2 <;> omega

theorem down_range (S : Finset ℕ) (h : ∀ x ∈ S, ∀ y ≤ x, y ∈ S) : ∀ x, x ∈ S ↔ x < S.card := by
  intro x; constructor
  · intro hx
    have h1 : range (x+1) ⊆ S := fun y hy => h x hx y (by have := mem_range.1 hy; omega)
    have h2 := card_le_card h1; rw [card_range] at h2; omega
  · intro hx; by_contra hc
    have h1 : S ⊆ range x := fun y hy => mem_range.2 (by
      by_contra h2; exact hc (h y hy x (by omega)))
    have h2 := card_le_card h1; rw [card_range] at h2; omega

theorem ans_char {m s l : ℕ} (n : Fin m → ℕ) (hn : ∀ a, 2 ≤ n a)
    {fits : (Fin s × Fin s → ℤ) → Prop} (hf : FitsChar l fits)
    (off : Fin m → ℕ) (hoff : ∀ a a', a < a' → off a + n a ≤ off a')
    (hs : ∀ a, off a + n a ≤ s)
    (c : (a : Fin m) → Fin (n a)) (w : (a : Fin m) → Fin (n a) → ℤ)
    (W : Fin s × Fin s → ℤ)
    (hW : ∀ h, W h = ∑ a, ∑ j : Fin (n a),
      @ite ℤ (h.1.val = off a + (j.val + n a - (c a).val) % n a ∧
        h.2.val = off a + (n a - 1 - (j.val + n a - (c a).val) % n a))
        (Classical.propDecidable _) (w a j) 0) :
    fits W ↔ (∑ a, ∑ j, w a j) = 0 ∧ (∀ a j, 3 * (w a j).natAbs ≤ 2 * l) ∧
      ∀ a, Q (n a) (ext (w a)) (c a).val := by
  classical
  obtain ⟨κ, hκ⟩ : ∃ κ : (a : Fin m) → Fin (n a) → ℕ,
      ∀ a j, κ a j = (j.val + n a - (c a).val) % n a := ⟨_, fun _ _ => rfl⟩
  obtain ⟨nd, hnd⟩ : ∃ nd : (a : Fin m) → ℕ → Fin (n a),
      ∀ a x, (nd a x).val = ((c a).val + x) % n a :=
    ⟨fun a x => ⟨_, Nat.mod_lt _ (by have := hn a; omega)⟩, fun _ _ => rfl⟩
  have K1a : ∀ a j, κ a j < n a := fun a j => by
    rw [hκ]; exact (kap1 _ _ _ (c a).2 j.2).1
  have K1b : ∀ a j, nd a (κ a j) = j := fun a j => Fin.ext (by
    rw [hnd, hκ]; exact (kap1 _ _ _ (c a).2 j.2).2)
  have K2 : ∀ a x, x < n a → κ a (nd a x) = x := fun a x hx => by
    rw [hκ, hnd]; exact (kap2 _ _ _ (c a).2 hx).2
  have hext : ∀ a x, ext (w a) (((c a).val + x) % n a) = w a (nd a x) := by
    intro a x
    have hlt : ((c a).val + x) % n a < n a := Nat.mod_lt _ (by have := hn a; omega)
    unfold ext; rw [dif_pos hlt]; congr 1; exact Fin.ext (hnd a x).symm
  simp only [← hκ] at hW
  obtain ⟨pos, hp1, hp2⟩ : ∃ pos : (Σ a : Fin m, Fin (n a)) → Fin s × Fin s,
      (∀ a j, (pos ⟨a, j⟩).1.val = off a + κ a j) ∧
      (∀ a j, (pos ⟨a, j⟩).2.val = off a + (n a - 1 - κ a j)) :=
    ⟨fun t => (⟨off t.1 + κ t.1 t.2, by have := K1a t.1 t.2; have := hs t.1; omega⟩,
      ⟨off t.1 + (n t.1 - 1 - κ t.1 t.2), by have := hs t.1; have := hn t.1; omega⟩),
      fun _ _ => rfl, fun _ _ => rfl⟩
  have hblk : ∀ a a' (x x' : ℕ), x < n a → x' < n a' → off a + x = off a' + x' → a = a' := by
    intro a a' x x' hx hx' e
    rcases lt_trichotomy a a' with h | h | h
    · have := hoff a a' h; omega
    · exact h
    · have := hoff a' a h; omega
  have i1 : Function.Injective (fun t => (pos t).1) := by
    rintro ⟨a, j⟩ ⟨a', j'⟩ e
    have e' : off a + κ a j = off a' + κ a' j' := by
      have := congrArg Fin.val e; simp only [hp1] at this; exact this
    obtain rfl := hblk a a' _ _ (K1a a j) (K1a a' j') e'
    have h1 : κ a j = κ a j' := by omega
    have h2 : j = j' := by rw [← K1b a j, ← K1b a j', h1]
    rw [h2]
  have i2 : Function.Injective (fun t => (pos t).2) := by
    rintro ⟨a, j⟩ ⟨a', j'⟩ e
    have e' : off a + (n a - 1 - κ a j) = off a' + (n a' - 1 - κ a' j') := by
      have := congrArg Fin.val e; simp only [hp2] at this; exact this
    obtain rfl := hblk a a' _ _ (by have := hn a; omega) (by have := hn a'; omega) e'
    have h1 : κ a j = κ a j' := by have := K1a a j; have := K1a a j'; omega
    have h2 : j = j' := by rw [← K1b a j, ← K1b a j', h1]
    rw [h2]
  have hw0 : ∀ h, W h = ∑ t : (Σ a : Fin m, Fin (n a)),
      @ite ℤ (pos t = h) (Classical.propDecidable _) (w t.1 t.2) 0 := by
    intro h; rw [hW h, Fintype.sum_sigma]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun j _ => ?_))
    have e : (pos ⟨a, j⟩ = h) ↔
        (h.1.val = off a + κ a j ∧ h.2.val = off a + (n a - 1 - κ a j)) := by
      constructor
      · rintro rfl; exact ⟨hp1 a j, hp2 a j⟩
      · rintro ⟨h1, h2⟩
        exact Prod.ext (Fin.ext ((hp1 a j).trans h1.symm)) (Fin.ext ((hp2 a j).trans h2.symm))
    by_cases hh : pos ⟨a, j⟩ = h
    · rw [if_pos hh, if_pos (e.1 hh)]
    · rw [if_neg hh, if_neg (fun x => hh (e.2 x))]
  have R := real_gen hf pos (fun t => w t.1 t.2) i1 i2 W hw0
  rw [R, Fintype.sum_sigma]
  refine and_congr Iff.rfl (and_congr ⟨fun h a j => h ⟨a, j⟩, fun h t => h t.1 t.2⟩ ?_)
  constructor
  · intro H a t0 ht0
    have hinj : Set.InjOn (fun x => (⟨a, nd a x⟩ : Σ a : Fin m, Fin (n a)))
        (range t0 : Finset ℕ) := by
      intro x hx y hy e
      have hx' := Finset.mem_range.1 (Finset.mem_coe.1 hx)
      have hy' := Finset.mem_range.1 (Finset.mem_coe.1 hy)
      have e2 : nd a x = nd a y := by simpa using e
      have h1 := K2 a x (by omega)
      have h2 := K2 a y (by omega)
      rw [e2] at h1; omega
    have key := H ((range t0).image (fun x => (⟨a, nd a x⟩ : Σ a : Fin m, Fin (n a)))) (by
      intro t ht t' hb
      rw [Finset.mem_image] at ht ⊢
      obtain ⟨x, hx, rfl⟩ := ht
      obtain ⟨a', j'⟩ := t'
      have hx' := Finset.mem_range.1 hx
      have b1 : off a' + κ a' j' ≤ off a + κ a (nd a x) := by
        have := hb.1; rw [Fin.le_def, hp1, hp1] at this; exact this
      have b2 : off a + (n a - 1 - κ a (nd a x)) ≤ off a' + (n a' - 1 - κ a' j') := by
        have := hb.2; rw [Fin.le_def, hp2, hp2] at this; exact this
      rw [K2 a x (by omega)] at b1 b2
      have ha : a' = a := by
        rcases lt_trichotomy a' a with h | h | h
        · have := hoff a' a h; have := K1a a' j'; have := hn a; have := hn a'; omega
        · exact h
        · have := hoff a a' h; omega
      subst ha
      have := K1a a' j'
      refine ⟨κ a' j', Finset.mem_range.2 (by omega), ?_⟩
      rw [K1b])
    rw [Finset.sum_image hinj] at key
    refine le_of_eq_of_le ?_ key
    apply Finset.sum_congr rfl; intro x _
    exact hext a x
  · intro H T hT
    have key : ∀ a, ∃ ta ≤ n a, ∀ j : Fin (n a),
        (⟨a, j⟩ : Σ a : Fin m, Fin (n a)) ∈ T ↔ κ a j < ta := by
      intro a
      obtain ⟨S, hS0⟩ : ∃ S : Finset ℕ, ∀ x, x ∈ S ↔
          (x < n a ∧ (⟨a, nd a x⟩ : Σ a : Fin m, Fin (n a)) ∈ T) :=
        ⟨(range (n a)).filter (fun x => (⟨a, nd a x⟩ : Σ a : Fin m, Fin (n a)) ∈ T),
          fun x => by rw [mem_filter, mem_range]⟩
      have hS : ∀ x ∈ S, ∀ y ≤ x, y ∈ S := by
        intro x hx y hy
        rw [hS0] at hx ⊢
        refine ⟨by omega, hT _ hx.2 _ ?_⟩
        constructor
        · rw [Fin.le_def, hp1, hp1, K2 a x hx.1, K2 a y (by omega)]; omega
        · rw [Fin.le_def, hp2, hp2, K2 a x hx.1, K2 a y (by omega)]; omega
      have hSr := down_range S hS
      refine ⟨S.card, ?_, fun j => ?_⟩
      · have h1 : S ⊆ range (n a) := fun x hx => mem_range.2 ((hS0 x).1 hx).1
        have h2 := card_le_card h1; rw [card_range] at h2; exact h2
      · rw [← hSr, hS0, K1b]; exact ⟨fun h => ⟨K1a a j, h⟩, fun h => h.2⟩
    choose ta hta1 hta2 using key
    have hTeq : T = univ.sigma (fun a => (range (ta a)).image (nd a)) := by
      ext ⟨a, j⟩
      simp only [mem_sigma, mem_univ, true_and, mem_image, mem_range]
      rw [hta2]
      constructor
      · intro h; exact ⟨κ a j, h, K1b a j⟩
      · rintro ⟨x, hx, rfl⟩; rw [K2 a x (by have := hta1 a; omega)]; exact hx
    rw [hTeq, Finset.sum_sigma]
    apply Finset.sum_nonpos; intro a _
    rw [Finset.sum_image]
    · refine le_of_eq_of_le ?_ (H a (ta a) (hta1 a))
      apply Finset.sum_congr rfl; intro x _
      exact (hext a x).symm
    · intro x hx y hy e
      have hx' := Finset.mem_range.1 hx
      have hy' := Finset.mem_range.1 hy
      have h1 := K2 a x (by have := hta1 a; omega)
      have h2 := K2 a y (by have := hta1 a; omega)
      rw [e] at h1; omega

end PEqualNP.Outside.L_lib_2590

namespace PEqualNP.Outside.L_lib_2590
open Finset

theorem pre_succ (n : ℕ) (u : ℕ → ℤ) (i t : ℕ) :
    ∑ k ∈ range (t+1), u ((i + k) % n) = u (i % n) + ∑ k ∈ range t, u ((i + 1 + k) % n) := by
  rw [Finset.sum_range_succ', Nat.add_zero, add_comm]
  congr 1
  apply Finset.sum_congr rfl; intro k _
  congr 2; omega

theorem pre_full (n : ℕ) (u : ℕ → ℤ) (i : ℕ) :
    ∑ k ∈ range n, u ((i + 1 + k) % n) = ∑ k ∈ range n, u ((i + k) % n) := by
  have h1 := pre_succ n u i n
  rw [Finset.sum_range_succ, Nat.add_mod_right] at h1
  linarith

theorem Q_step (n : ℕ) (u : ℕ → ℤ) (i : ℕ) (h0 : u (i % n) = 0) : Q n u i ↔ Q n u (i+1) := by
  constructor
  · intro h t ht
    rcases Nat.lt_or_ge t n with h1 | h1
    · have := h (t+1) (by omega); rw [pre_succ, h0, zero_add] at this; exact this
    · obtain rfl : t = n := by omega
      rw [pre_full]; exact h t le_rfl
  · intro h t ht
    cases t with
    | zero => simp
    | succ t => rw [pre_succ, h0, zero_add]; exact h t (by omega)

theorem Q_mod (n : ℕ) (u : ℕ → ℤ) (i : ℕ) : Q n u (i % n) ↔ Q n u i := by
  unfold Q; simp only [Nat.mod_add_mod]

theorem Q_zero (n : ℕ) (u : ℕ → ℤ) (i : ℕ) (h : ∀ x, u x = 0) : Q n u i := by
  intro t _; simp [h]

theorem ext_zero {n : ℕ} (u : Fin n → ℤ) (h : ∀ j, u j = 0) (x : ℕ) : ext u x = 0 := by
  unfold ext; split_ifs
  · exact h _
  · rfl

abbrev Cut {m : ℕ} (n : Fin m → ℕ) := (a : Fin m) → Fin (n a)
abbrev Wt {m : ℕ} (n : Fin m → ℕ) := (a : Fin m) → Fin (n a) → ℤ

def Glob {m : ℕ} {n : Fin m → ℕ} (l : ℕ) (w : Wt n) : Prop :=
  (∑ a, ∑ j, w a j) = 0 ∧ ∀ a j, 3 * (w a j).natAbs ≤ 2 * l

def Model {m : ℕ} (n : Fin m → ℕ) (l : ℕ) (ans : Cut n → Wt n → Prop) : Prop :=
  ∀ c w, ans c w ↔ Glob l w ∧ ∀ a, Q (n a) (ext (w a)) (c a).val

noncomputable def pinsB {k : ℕ} (u : Fin k → ℤ) : ℕ :=
  (@Finset.filter _ (fun j => u j ≠ 0) (fun _ => Classical.propDecidable _) univ).card

noncomputable def Pins {m : ℕ} {n : Fin m → ℕ} (w : Wt n) : ℕ := ∑ a, pinsB (w a)

noncomputable def Diff {m : ℕ} {n : Fin m → ℕ} (ans : Cut n → Wt n → Prop) (q : ℕ)
    (test : Fin q → Wt n) (c h : Cut n) : ℕ :=
  (@Finset.filter _ (fun t : Fin q => ¬ (ans c (test t) ↔ ans h (test t)))
    (fun _ => Classical.propDecidable _) univ).card

def Rel {m : ℕ} {n : Fin m → ℕ} (ans : Cut n → Wt n → Prop) (q d : ℕ)
    (test : Fin q → Wt n) : Prop :=
  ∀ c h : Cut n, c ≠ h → d ≤ Diff ans q test c h

noncomputable def Chg {m : ℕ} {n : Fin m → ℕ} (q : ℕ) (test : Fin q → Wt n) : ℕ :=
  ∑ t, Pins (test t)

def Opt {m : ℕ} (n : Fin m → ℕ) (d : ℕ) : ℕ := ∑ a, (n a * d + (n a * d) % 2)

def Loc {m : ℕ} {n : Fin m → ℕ} (ans : Cut n → Wt n → Prop) (w : Wt n) : Prop :=
  ∃ a, ∀ c h : Cut n, c a = h a → (ans c w ↔ ans h w)

noncomputable def ind (P : Prop) : ℕ := @ite _ P (Classical.propDecidable _) 1 0

theorem ind_pos {P : Prop} (h : P) : ind P = 1 := if_pos h
theorem ind_neg {P : Prop} (h : ¬ P) : ind P = 0 := if_neg h

theorem card_filter_c {α : Type} (s : Finset α) (p : α → Prop) {d : DecidablePred p} :
    (@Finset.filter _ p d s).card = ∑ i ∈ s, ind (p i) := by
  rw [Finset.card_filter]; apply Finset.sum_congr rfl; intro i _
  by_cases h : p i
  · rw [if_pos h, ind_pos h]
  · rw [if_neg h, ind_neg h]

theorem mem_filter_g {α : Type} {p : α → Prop} {d : DecidablePred p} {s : Finset α} {a : α} :
    a ∈ @Finset.filter _ p d s ↔ a ∈ s ∧ p a := Finset.mem_filter

def nx {k : ℕ} (i : Fin k) : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ (by have := i.2; omega)⟩

theorem nx_ne {k : ℕ} (hk : 2 ≤ k) (i : Fin k) : i ≠ nx i := by
  intro e
  have h0 := congrArg Fin.val e
  simp only [nx] at h0
  have h1 := mod_c (i.val+1) k (by have := i.2; omega)
  rw [h1] at h0; have := i.2
  split_ifs at h0 <;> omega

theorem nx_bij {k : ℕ} : Function.Bijective (nx : Fin k → Fin k) := by
  apply Finite.injective_iff_bijective.1
  intro i j e
  have h0 := congrArg Fin.val e
  simp only [nx] at h0
  have h1 := mod_c (i.val+1) k (by have := i.2; omega)
  have h2 := mod_c (j.val+1) k (by have := j.2; omega)
  rw [h1, h2] at h0; have := i.2; have := j.2
  apply Fin.ext
  split_ifs at h0 <;> omega

theorem even_changes {k : ℕ} (A : Fin k → Prop) :
    Even (@Finset.filter _ (fun i => ¬ (A i ↔ A (nx i)))
      (fun _ => Classical.propDecidable _) univ).card := by
  have h1 : ∑ i, ind (A (nx i)) = ∑ i, ind (A i) :=
    Equiv.sum_comp (Equiv.ofBijective nx nx_bij) (fun i => ind (A i))
  have h2 : ∀ i : Fin k, ind (¬ (A i ↔ A (nx i))) + 2 * ind (A i ∧ A (nx i))
      = ind (A i) + ind (A (nx i)) := by
    intro i
    by_cases a1 : A i <;> by_cases a2 : A (nx i)
    · rw [ind_neg (by tauto), ind_pos (⟨a1, a2⟩), ind_pos a1, ind_pos a2]
    · rw [ind_pos (by tauto), ind_neg (by tauto), ind_pos a1, ind_neg a2]
    · rw [ind_pos (by tauto), ind_neg (by tauto), ind_neg a1, ind_pos a2]
    · rw [ind_neg (by tauto), ind_neg (by tauto), ind_neg a1, ind_neg a2]
  have h3 := Finset.sum_congr (rfl : (univ : Finset (Fin k)) = univ) (fun i _ => h2 i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h1] at h3
  rw [card_filter_c]
  exact ⟨(∑ i, ind (A i)) - ∑ i, ind (A i ∧ A (nx i)), by omega⟩

theorem upd_ans {m l : ℕ} {n : Fin m → ℕ} {ans : Cut n → Wt n → Prop} (hA : Model n l ans)
    (c0 : Cut n) (a : Fin m) (w : Wt n) (i : Fin (n a)) :
    ans (Function.update c0 a i) w ↔
      (Glob l w ∧ ∀ a', a' ≠ a → Q (n a') (ext (w a')) (c0 a').val) ∧
        Q (n a) (ext (w a)) i.val := by
  rw [hA]
  constructor
  · rintro ⟨g, h⟩
    refine ⟨⟨g, fun a' ha' => ?_⟩, ?_⟩
    · have := h a'; rw [Function.update_of_ne ha'] at this; exact this
    · have := h a; rw [Function.update_self] at this; exact this
  · rintro ⟨⟨g, h⟩, h2⟩
    refine ⟨g, fun a' => ?_⟩
    by_cases e : a' = a
    · subst e; rw [Function.update_self]; exact h2
    · rw [Function.update_of_ne e]; exact h a' e

noncomputable def chg {m : ℕ} {n : Fin m → ℕ} (ans : Cut n → Wt n → Prop) (w : Wt n)
    (a : Fin m) (c0 : Cut n) : ℕ :=
  (@Finset.filter _ (fun i : Fin (n a) => ¬ (ans (Function.update c0 a i) w ↔
      ans (Function.update c0 a (nx i)) w)) (fun _ => Classical.propDecidable _) univ).card

theorem ch_pin {m l : ℕ} {n : Fin m → ℕ} {ans : Cut n → Wt n → Prop} (hA : Model n l ans)
    (c0 : Cut n) (a : Fin m) (w : Wt n) (i : Fin (n a))
    (h : ¬ (ans (Function.update c0 a i) w ↔ ans (Function.update c0 a (nx i)) w)) :
    w a i ≠ 0 := by
  intro h0; apply h
  rw [upd_ans hA, upd_ans hA]
  apply and_congr Iff.rfl
  show Q _ _ i.val ↔ Q _ _ ((i.val+1) % n a)
  rw [Q_mod]; apply Q_step
  rw [Nat.mod_eq_of_lt i.2]; unfold ext; rw [dif_pos i.2]; exact h0

theorem block_lower {m l : ℕ} {n : Fin m → ℕ} {ans : Cut n → Wt n → Prop} (hA : Model n l ans)
    (hn : ∀ a, 2 ≤ n a) (q d : ℕ) (test : Fin q → Wt n) (hr : Rel ans q d test)
    (a : Fin m) (c0 : Cut n) :
    n a * d + (n a * d) % 2 ≤ ∑ t, chg ans (test t) a c0 ∧
      ∀ t, chg ans (test t) a c0 ≤ pinsB (test t a) := by
  constructor
  · have hev : Even (∑ t, chg ans (test t) a c0) :=
      Finset.even_sum _ (fun t _ => even_changes _)
    have hge : n a * d ≤ ∑ t, chg ans (test t) a c0 := by
      have e1 : ∀ t, chg ans (test t) a c0 = ∑ i : Fin (n a),
          ind (¬ (ans (Function.update c0 a i) (test t) ↔
            ans (Function.update c0 a (nx i)) (test t))) := fun t => card_filter_c _ _
      simp only [e1]; rw [Finset.sum_comm]
      have e2 : ∀ i : Fin (n a), d ≤ ∑ t : Fin q,
          ind (¬ (ans (Function.update c0 a i) (test t) ↔
            ans (Function.update c0 a (nx i)) (test t))) := by
        intro i
        have hne : Function.update c0 a i ≠ Function.update c0 a (nx i) := by
          intro e; have := congrFun e a
          rw [Function.update_self, Function.update_self] at this
          exact nx_ne (hn a) i this
        exact le_of_le_of_eq (hr _ _ hne) (card_filter_c _ _)
      calc n a * d = ∑ _i : Fin (n a), d := by simp
        _ ≤ _ := Finset.sum_le_sum (fun i _ => e2 i)
    obtain ⟨r, hr⟩ := hev; omega
  · intro t
    apply Finset.card_le_card
    intro i hi
    rw [mem_filter_g] at hi ⊢
    exact ⟨hi.1, ch_pin hA c0 a _ i hi.2⟩

theorem lower {m l : ℕ} {n : Fin m → ℕ} {ans : Cut n → Wt n → Prop} (hA : Model n l ans)
    (hn : ∀ a, 2 ≤ n a) (q d : ℕ) (test : Fin q → Wt n) (hr : Rel ans q d test) :
    Opt n d ≤ Chg q test := by
  have c0 : Cut n := fun a => ⟨0, by have := hn a; omega⟩
  show (∑ a, (n a * d + (n a * d) % 2)) ≤ ∑ t, ∑ a, pinsB (test t a)
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum; intro a _
  have h1 := block_lower hA hn q d test hr a c0
  exact h1.1.trans (Finset.sum_le_sum (fun t _ => h1.2 t))

theorem eq_local {m l : ℕ} {n : Fin m → ℕ} {ans : Cut n → Wt n → Prop} (hA : Model n l ans)
    (hn : ∀ a, 2 ≤ n a) (hm : 0 < m) (q d : ℕ) (test : Fin q → Wt n) (hr : Rel ans q d test)
    (he : Chg q test = Opt n d) (t : Fin q) : Loc ans (test t) := by
  classical
  have c00 : Cut n := fun a => ⟨0, by have := hn a; omega⟩
  have hsum : ∀ a, ∑ t, pinsB (test t a) = n a * d + (n a * d) % 2 := by
    have h1 : ∀ a ∈ (univ : Finset (Fin m)),
        n a * d + (n a * d) % 2 ≤ ∑ t, pinsB (test t a) := fun a _ =>
      (block_lower hA hn q d test hr a c00).1.trans
        (Finset.sum_le_sum (fun t _ => (block_lower hA hn q d test hr a c00).2 t))
    have h2 : ∑ a, (n a * d + (n a * d) % 2) = ∑ a, ∑ t, pinsB (test t a) := by
      rw [Finset.sum_comm]; exact he.symm
    intro a; exact ((Finset.sum_eq_sum_iff_of_le h1).1 h2 a (mem_univ a)).symm
  have hterm : ∀ a c0 t, chg ans (test t) a c0 = pinsB (test t a) := by
    intro a c0
    have h1 := block_lower hA hn q d test hr a c0
    have h2 : ∑ t, chg ans (test t) a c0 = ∑ t, pinsB (test t a) :=
      le_antisymm (Finset.sum_le_sum fun t _ => h1.2 t) (by rw [hsum]; exact h1.1)
    intro t
    exact (Finset.sum_eq_sum_iff_of_le (fun t _ => h1.2 t)).1 h2 t (mem_univ t)
  by_cases hz : ∃ a, pinsB (test t a) ≠ 0
  · obtain ⟨a, ha⟩ := hz
    refine ⟨a, ?_⟩
    have hgood : ∀ c0 : Cut n, Glob l (test t) ∧
        ∀ a', a' ≠ a → Q (n a') (ext (test t a')) (c0 a').val := by
      intro c0
      have h1 : chg ans (test t) a c0 ≠ 0 := by rw [hterm]; exact ha
      obtain ⟨i, hi⟩ := Finset.card_ne_zero.1 h1
      rw [mem_filter_g] at hi
      by_contra hc
      apply hi.2; rw [upd_ans hA, upd_ans hA]
      constructor <;> (intro h; exact absurd h.1 hc)
    intro c h hch
    rw [hA, hA]
    have g1 := hgood c; have g2 := hgood h
    constructor
    · rintro ⟨g, hq⟩; refine ⟨g, fun a' => ?_⟩
      by_cases e : a' = a
      · subst e; rw [← hch]; exact hq a'
      · exact g2.2 a' e
    · rintro ⟨g, hq⟩; refine ⟨g, fun a' => ?_⟩
      by_cases e : a' = a
      · subst e; rw [hch]; exact hq a'
      · exact g1.2 a' e
  · push Not at hz
    refine ⟨⟨0, hm⟩, fun c h _ => ?_⟩
    have hz' : ∀ a j, test t a j = 0 := by
      intro a j; by_contra hne
      have h1 := hz a
      unfold pinsB at h1; rw [Finset.card_eq_zero] at h1
      have hj : j ∈ @Finset.filter _ (fun j => test t a j ≠ 0)
          (fun _ => Classical.propDecidable _) univ :=
        mem_filter_g.2 ⟨mem_univ _, hne⟩
      rw [h1] at hj; exact absurd hj (Finset.notMem_empty _)
    rw [hA, hA]; apply and_congr Iff.rfl
    constructor <;> (intro _ a; exact Q_zero _ _ _ (fun x => ext_zero _ (hz' a) x))

theorem bits_of {m l : ℕ} {n : Fin m → ℕ} {ans : Cut n → Wt n → Prop} (hA : Model n l ans)
    (hn : ∀ a, 2 ≤ n a) (hm : 0 < m) (q : ℕ) (test : Fin q → Wt n) (hr : Rel ans q 1 test)
    (he : Chg q test = Opt n 1) :
    ∃ bits : Fin m → ℕ, (∑ a, bits a) ≤ q ∧ ∀ a, n a ≤ 2 ^ bits a := by
  classical
  have hl := fun t => eq_local hA hn hm q 1 test hr he t
  choose f hf using hl
  refine ⟨fun a => (univ.filter (fun t => f t = a)).card, ?_, fun a => ?_⟩
  · have h1 := Finset.card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ)
      (fun t _ => mem_univ _)
    rw [card_univ, Fintype.card_fin] at h1
    exact h1.symm.le
  · obtain ⟨S, hS⟩ : ∃ S : Finset (Fin q), S = univ.filter (fun t => f t = a) := ⟨_, rfl⟩
    show n a ≤ 2 ^ (Finset.card (univ.filter (fun t => f t = a)))
    rw [← hS]
    have c0 : Cut n := fun a => ⟨0, by have := hn a; omega⟩
    have h1 : (univ : Finset (Fin (n a))).card ≤ S.powerset.card :=
      Finset.card_le_card_of_injOn
        (fun i => S.filter (fun t => ans (Function.update c0 a i) (test t)))
        (fun i _ => Finset.mem_coe.2 (Finset.mem_powerset.2 (Finset.filter_subset _ _))) (by
        intro i _ i' _ e
        by_contra hne
        have hne' : Function.update c0 a i ≠ Function.update c0 a i' := by
          intro e2; have := congrFun e2 a
          rw [Function.update_self, Function.update_self] at this
          exact hne this
        have h1 := hr _ _ hne'
        obtain ⟨t, ht⟩ := Finset.card_pos.1 h1
        rw [mem_filter_g] at ht
        by_cases hft : f t = a
        · have h2 := congrArg (fun X => t ∈ X) e
          simp only [Finset.mem_filter, hS, mem_univ, true_and, hft] at h2
          exact ht.2 (by rw [h2])
        · exact ht.2 (hf t _ _ (by
            rw [Function.update_of_ne hft, Function.update_of_ne hft])))
    rw [card_univ, Fintype.card_fin, Finset.card_powerset] at h1
    exact h1

end PEqualNP.Outside.L_lib_2590

namespace PEqualNP.Outside.L_lib_2590
open Finset

def pat (k : ℕ) (g : ℕ → Bool) : Fin k → ℤ :=
  fun i => (if g ((i.val + 1) % k) then 1 else 0) - (if g i.val then 1 else 0)

def chgB (k : ℕ) (g : ℕ → Bool) : ℕ :=
  (univ.filter (fun i : Fin k => g ((i.val + 1) % k) ≠ g i.val)).card

theorem pat_ext (k : ℕ) (g : ℕ → Bool) (y : ℕ) (hk : 0 < k) :
    ext (pat k g) (y % k) =
      (if g ((y+1) % k) then (1:ℤ) else 0) - (if g (y % k) then 1 else 0) := by
  unfold ext; rw [dif_pos (Nat.mod_lt _ hk)]
  show (if g ((y % k + 1) % k) then (1:ℤ) else 0) - (if g (y % k) then 1 else 0) = _
  rw [Nat.mod_add_mod]

theorem pat_pre (k : ℕ) (g : ℕ → Bool) (hk : 0 < k) (i t : ℕ) :
    ∑ x ∈ range t, ext (pat k g) ((i + x) % k) =
      (if g ((i + t) % k) then (1:ℤ) else 0) - (if g (i % k) then 1 else 0) := by
  have h := Finset.sum_range_sub (fun x => (if g ((i + x) % k) then (1:ℤ) else 0)) t
  simp only [Nat.add_zero] at h
  rw [← h]
  apply Finset.sum_congr rfl; intro x _
  rw [pat_ext k g _ hk]; rfl

theorem pat_Q (k : ℕ) (g : ℕ → Bool) (hk : 0 < k) (i : ℕ) (hi : i < k) :
    Q k (ext (pat k g)) i ↔ (g i = true ∨ ∀ x, x < k → g x = false) := by
  unfold Q
  simp only [pat_pre k g hk, Nat.mod_eq_of_lt hi]
  constructor
  · intro h
    by_cases gi : g i = true
    · exact Or.inl gi
    · right; intro x hx
      have h1 := h (if i ≤ x then x - i else x + k - i) (by split_ifs <;> omega)
      have h2 : (i + (if i ≤ x then x - i else x + k - i)) % k = x := by
        split_ifs with hc
        · rw [show i + (x - i) = x by omega]; exact Nat.mod_eq_of_lt hx
        · rw [show i + (x + k - i) = x + k by omega, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt hx
      rw [h2, if_neg gi] at h1
      by_contra hgx
      rw [if_pos (by simpa using hgx)] at h1
      omega
  · rintro (gi | hall) t ht
    · rw [if_pos gi]; split_ifs <;> omega
    · have h1 : g ((i + t) % k) = false := hall _ (Nat.mod_lt _ hk)
      rw [if_neg (by rw [h1]; exact Bool.false_ne_true)]; split_ifs <;> omega

theorem pat_sum (k : ℕ) (g : ℕ → Bool) (hk : 0 < k) : ∑ j : Fin k, pat k g j = 0 := by
  have h1 : ∑ j : Fin k, pat k g j = ∑ x ∈ range k, ext (pat k g) ((0 + x) % k) := by
    rw [← Fin.sum_univ_eq_sum_range (fun x => ext (pat k g) ((0 + x) % k)) k]
    apply Finset.sum_congr rfl; intro j _
    rw [Nat.zero_add, Nat.mod_eq_of_lt j.2]; unfold ext; rw [dif_pos j.2]
  rw [h1, pat_pre k g hk, Nat.zero_add, Nat.mod_self, Nat.zero_mod]; simp

theorem pat_mag (k : ℕ) (g : ℕ → Bool) (j : Fin k) : (pat k g j).natAbs ≤ 1 := by
  unfold pat; split_ifs <;> decide

theorem pat_pins (k : ℕ) (g : ℕ → Bool) : pinsB (pat k g) = chgB k g := by
  unfold pinsB chgB
  apply congrArg Finset.card
  ext i
  rw [mem_filter_g, mem_filter_g]
  apply and_congr Iff.rfl
  show ((if g ((i.val+1) % k) then (1:ℤ) else 0) - (if g i.val then 1 else 0) ≠ 0) ↔
    g ((i.val+1) % k) ≠ g i.val
  cases h1 : g ((i.val + 1) % k) <;> cases h2 : g i.val <;> simp

theorem pinsB_zero {k : ℕ} (u : Fin k → ℤ) (h : ∀ j, u j = 0) : pinsB u = 0 := by
  unfold pinsB; rw [Finset.card_eq_zero]; ext j; rw [mem_filter_g]; simp [h]

theorem assemble {m l : ℕ} {n : Fin m → ℕ} {ans : Cut n → Wt n → Prop} (hA : Model n l ans)
    (hl : 2 ≤ l) (hn : ∀ a, 2 ≤ n a) (r : Fin m → ℕ) (g : (a : Fin m) → ℕ → ℕ → Bool)
    (d q : ℕ) (e : (Σ a : Fin m, Fin (r a)) → Fin q) (he : Function.Injective e)
    (hd : ∀ a, ∀ i i', i < n a → i' < n a → i ≠ i' →
      d ≤ (univ.filter (fun j : Fin (r a) => g a j.val i ≠ g a j.val i')).card) :
    ∃ test : Fin q → Wt n, Rel ans q d test ∧
      Chg q test = ∑ a, ∑ j : Fin (r a), chgB (n a) (g a j.val) := by
  obtain ⟨test, ht1, ht2⟩ : ∃ test : Fin q → Wt n,
      (∀ a j, test (e ⟨a, j⟩) a = pat (n a) (g a j.val)) ∧
      (∀ t a, (∀ j, e ⟨a, j⟩ ≠ t) → test t a = 0) := by
    classical
    refine ⟨fun t a => if h : ∃ j : Fin (r a), e ⟨a, j⟩ = t then
      pat (n a) (g a (Classical.choose h).val) else 0, ?_, ?_⟩
    · intro a j
      have h : ∃ j' : Fin (r a), e ⟨a, j'⟩ = e ⟨a, j⟩ := ⟨j, rfl⟩
      have hc := Classical.choose_spec h
      have h3 : Classical.choose h = j := by
        have := he hc; simpa using this
      show (if h : ∃ j' : Fin (r a), e ⟨a, j'⟩ = e ⟨a, j⟩ then
        pat (n a) (g a (Classical.choose h).val) else 0) = _
      rw [dif_pos h, h3]
    · intro t a hne
      show (if h : ∃ j : Fin (r a), e ⟨a, j⟩ = t then
        pat (n a) (g a (Classical.choose h).val) else 0) = 0
      exact dif_neg (fun ⟨j, hj⟩ => hne j hj)
  have ht3 : ∀ a (j : Fin (r a)) a', a' ≠ a → test (e ⟨a, j⟩) a' = 0 := by
    intro a j a' hne
    apply ht2; intro j' e2
    have := he e2
    exact hne (congrArg Sigma.fst this)
  have hans : ∀ a (j : Fin (r a)) (c : Cut n), ans c (test (e ⟨a, j⟩)) ↔
      (g a j.val (c a).val = true ∨ ∀ x, x < n a → g a j.val x = false) := by
    intro a j c
    rw [hA, ← pat_Q (n a) (g a j.val) (by have := hn a; omega) _ (c a).2]
    constructor
    · rintro ⟨-, h⟩; have := h a; rw [ht1] at this; exact this
    · intro h
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · apply Finset.sum_eq_zero; intro a' _
        by_cases e2 : a' = a
        · subst e2; rw [ht1]; exact pat_sum _ _ (by have := hn a'; omega)
        · rw [ht3 a j a' e2]; simp
      · intro a' j'
        by_cases e2 : a' = a
        · subst e2; rw [ht1]; have := pat_mag (n a') (g a' j.val) j'; omega
        · rw [ht3 a j a' e2]; simp
      · intro a'
        by_cases e2 : a' = a
        · subst e2; rw [ht1]; exact h
        · rw [ht3 a j a' e2]; exact Q_zero _ _ _ (fun x => ext_zero _ (fun _ => rfl) x)
  refine ⟨test, ?_, ?_⟩
  · intro c h hne
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hne
    have hv : (c a).val ≠ (h a).val := fun e2 => ha (Fin.ext e2)
    refine (hd a _ _ (c a).2 (h a).2 hv).trans ?_
    apply Finset.card_le_card_of_injOn (fun j => e ⟨a, j⟩)
    · intro j hj
      have hj2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).2
      apply Finset.mem_coe.2
      rw [mem_filter_g]
      refine ⟨mem_univ _, ?_⟩
      rw [hans, hans]
      intro hiff
      apply hj2
      by_cases h1 : g a j.val (c a).val = true
      · rcases hiff.1 (Or.inl h1) with h3 | h3
        · rw [h1, h3]
        · have := h3 _ (c a).2; rw [h1] at this; exact absurd this (by simp)
      · by_cases h2 : g a j.val (h a).val = true
        · rcases hiff.2 (Or.inl h2) with h3 | h3
          · exact absurd h3 h1
          · have := h3 _ (h a).2; rw [h2] at this; exact absurd this (by simp)
        · rw [Bool.not_eq_true] at h1 h2; rw [h1, h2]
    · intro j _ j' _ e2
      have := he e2
      simpa using this
  · show ∑ t, ∑ a, pinsB (test t a) = _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    have h1 : ∑ t, pinsB (test t a) =
        ∑ t ∈ (univ : Finset (Fin (r a))).image (fun j => e ⟨a, j⟩), pinsB (test t a) := by
      symm; apply Finset.sum_subset (Finset.subset_univ _)
      intro t _ ht
      apply pinsB_zero; intro j'
      rw [ht2 t a (fun j hj => ht (Finset.mem_image.2 ⟨j, mem_univ _, hj⟩))]; rfl
    rw [h1, Finset.sum_image]
    · apply Finset.sum_congr rfl; intro j _; rw [ht1, pat_pins]
    · intro j _ j' _ e2; have := he e2; simpa using this

theorem sing_cost (k : ℕ) (j : ℕ) (hj : j < k) : chgB k (fun i => decide (i = j)) ≤ 2 := by
  unfold chgB
  refine le_trans (Finset.card_le_card (t := {⟨j, hj⟩,
    (Equiv.ofBijective (nx : Fin k → Fin k) nx_bij).symm ⟨j, hj⟩}) ?_) Finset.card_le_two
  intro i hi
  rw [Finset.mem_filter] at hi
  rw [Finset.mem_insert, Finset.mem_singleton]
  by_cases h1 : i.val = j
  · left; exact Fin.ext h1
  · right
    rw [Equiv.eq_symm_apply]
    apply Fin.ext
    show (i.val + 1) % k = j
    by_contra h2
    apply hi.2
    simp [h1, h2]

theorem sing_dist (k : ℕ) (i i' : ℕ) (hi : i < k) (hi' : i' < k) (hne : i ≠ i') :
    2 ≤ (univ.filter (fun j : Fin k => (decide (i = j.val)) ≠ decide (i' = j.val))).card := by
  apply Finset.one_lt_card.2
  refine ⟨⟨i, hi⟩, ?_, ⟨i', hi'⟩, ?_, ?_⟩
  · rw [Finset.mem_filter]; refine ⟨mem_univ _, ?_⟩; simp [Ne.symm hne]
  · rw [Finset.mem_filter]; refine ⟨mem_univ _, ?_⟩; simp [hne]
  · intro e; exact hne (congrArg Fin.val e)

def Code {m : ℕ} {n : Fin m → ℕ} (ans : Cut n → Wt n → Prop) (d B : ℕ) : Prop :=
  ∃ q : ℕ, ∃ test : Fin q → Wt n, Rel ans q d test ∧ Chg q test ≤ B

theorem sing_code {m l : ℕ} {n : Fin m → ℕ} {ans : Cut n → Wt n → Prop} (hA : Model n l ans)
    (hl : 2 ≤ l) (hn : ∀ a, 2 ≤ n a) : Code ans 2 (∑ a, 2 * n a) := by
  obtain ⟨test, h1, h2⟩ := assemble hA hl hn n (fun _ j i => decide (i = j)) 2 _
    (Fintype.equivFin (Σ a : Fin m, Fin (n a))) (Fintype.equivFin _).injective
    (fun a i i' hi hi' hne => sing_dist (n a) i i' hi hi' hne)
  refine ⟨_, test, h1, ?_⟩
  rw [h2]; apply Finset.sum_le_sum; intro a _
  calc ∑ j : Fin (n a), chgB (n a) (fun i => decide (i = j.val))
      ≤ ∑ _j : Fin (n a), 2 := Finset.sum_le_sum (fun j _ => sing_cost (n a) j.val j.2)
    _ = 2 * n a := by simp [mul_comm]

def G : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | (b+1), i, j =>
    if j = b then decide (2^b ≤ i) else G b (if i < 2^b then i else 2^(b+1) - 1 - i) j

theorem G_succ (b i j : ℕ) : G (b+1) i j =
    if j = b then decide (2^b ≤ i) else G b (if i < 2^b then i else 2^(b+1) - 1 - i) j := rfl

theorem G_inj : ∀ b i i', i < 2^b → i' < 2^b → (∀ j, j < b → G b i j = G b i' j) → i = i' := by
  intro b; induction b with
  | zero => intro i i' hi hi' _; rw [pow_zero] at hi hi'; omega
  | succ b ih =>
    intro i i' hi hi' h
    have hp : 2^(b+1) = 2 * 2^b := by ring
    have hb : decide (2^b ≤ i) = decide (2^b ≤ i') := by
      have := h b (by omega); rw [G_succ, G_succ, if_pos rfl, if_pos rfl] at this; exact this
    have hb' := decide_eq_decide.1 hb
    have key : (if i < 2^b then i else 2^(b+1) - 1 - i) =
        (if i' < 2^b then i' else 2^(b+1) - 1 - i') := by
      apply ih
      · split_ifs <;> omega
      · split_ifs <;> omega
      · intro j hj
        have := h j (by omega)
        rw [G_succ, G_succ, if_neg (show j ≠ b by omega), if_neg (show j ≠ b by omega)] at this
        exact this
    split_ifs at key <;> omega

theorem G_adj : ∀ b i, i + 1 < 2^b → ∃ j0, ∀ j, j ≠ j0 → G b i j = G b (i+1) j := by
  intro b; induction b with
  | zero => intro i hi; rw [pow_zero] at hi; omega
  | succ b ih =>
    intro i hi
    have hp : 2^(b+1) = 2 * 2^b := by ring
    rcases lt_trichotomy (i+1) (2^b) with h | h | h
    · obtain ⟨j0, hj0⟩ := ih i h
      refine ⟨j0, fun j hj => ?_⟩
      rw [G_succ, G_succ]
      by_cases e : j = b
      · rw [if_pos e, if_pos e]; apply decide_eq_decide.2; constructor <;> intro <;> omega
      · rw [if_neg e, if_neg e, if_pos (show i < 2^b by omega), if_pos h]; exact hj0 j hj
    · refine ⟨b, fun j hj => ?_⟩
      rw [G_succ, G_succ, if_neg hj, if_neg hj, if_pos (show i < 2^b by omega),
        if_neg (show ¬ (i + 1 < 2^b) by omega)]
      congr 1; omega
    · obtain ⟨j0, hj0⟩ := ih (2^(b+1) - 1 - (i+1)) (by omega)
      refine ⟨j0, fun j hj => ?_⟩
      rw [G_succ, G_succ]
      by_cases e : j = b
      · rw [if_pos e, if_pos e]; apply decide_eq_decide.2; constructor <;> intro <;> omega
      · rw [if_neg e, if_neg e, if_neg (show ¬ (i < 2^b) by omega),
          if_neg (show ¬ (i + 1 < 2^b) by omega)]
        have := hj0 j hj
        rw [show 2^(b+1) - 1 - (i+1) + 1 = 2^(b+1) - 1 - i by omega] at this
        exact this.symm

def cw (k b : ℕ) (j i : ℕ) : Bool :=
  if j = b then decide ((k+1)/2 ≤ i)
  else G b (if i < (k+1)/2 then i else 2*((k+1)/2) - 1 - i) j

theorem cw_inj (k b : ℕ) (hk : k ≤ 2^(b+1)) (i i' : ℕ) (hi : i < k) (hi' : i' < k)
    (hne : i ≠ i') : ∃ j, j < b+1 ∧ cw k b j i ≠ cw k b j i' := by
  by_contra hc
  push Not at hc
  have hp : 2^(b+1) = 2 * 2^b := by ring
  have hb := hc b (by omega)
  unfold cw at hb; rw [if_pos rfl, if_pos rfl] at hb
  have hb' := decide_eq_decide.1 hb
  have key : (if i < (k+1)/2 then i else 2*((k+1)/2) - 1 - i) =
      (if i' < (k+1)/2 then i' else 2*((k+1)/2) - 1 - i') := by
    apply G_inj b
    · split_ifs <;> omega
    · split_ifs <;> omega
    · intro j hj
      have := hc j (by omega)
      unfold cw at this
      rw [if_neg (show j ≠ b by omega), if_neg (show j ≠ b by omega)] at this
      exact this
  split_ifs at key <;> omega

theorem card_le_of_vals {B : ℕ} (p : Fin B → Prop) [DecidablePred p] (T : Finset ℕ)
    (h : ∀ j : Fin B, p j → j.val ∈ T) : (univ.filter p).card ≤ T.card := by
  rw [← Finset.card_image_of_injective _ Fin.val_injective]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
  exact h j (Finset.mem_filter.1 hj).2

theorem cw_ham (k b : ℕ) (hk2 : 2 ≤ k) (hk : k ≤ 2^(b+1)) (i : ℕ) (hi : i < k) :
    (univ.filter (fun j : Fin (b+1) => cw k b j.val ((i + 1) % k) ≠ cw k b j.val i)).card
      ≤ 1 + (if i + 1 = k then k % 2 else 0) := by
  have hp : 2^(b+1) = 2 * 2^b := by ring
  have hm := mod_c (i+1) k (by omega)
  rw [hm]
  by_cases h1 : i + 1 = k
  · rw [if_neg (show ¬ (i + 1 < k) by omega), if_pos h1, show i + 1 - k = 0 by omega]
    rcases Nat.mod_two_eq_zero_or_one k with h2 | h2
    · rw [h2]
      refine le_trans (card_le_of_vals _ {b} ?_) (by simp)
      intro j hj
      rw [Finset.mem_singleton]
      by_contra hjb
      apply hj
      unfold cw
      rw [if_neg hjb, if_neg hjb, if_pos (show 0 < (k+1)/2 by omega),
        if_neg (show ¬ (i < (k+1)/2) by omega)]
      congr 1; omega
    · rw [h2]
      obtain ⟨j0, hj0⟩ := G_adj b 0 (by omega)
      refine le_trans (card_le_of_vals _ {j0, b} ?_) (Finset.card_le_two.trans (by omega))
      intro j hj
      rw [Finset.mem_insert, Finset.mem_singleton]
      by_contra hjb
      push Not at hjb
      apply hj
      unfold cw
      rw [if_neg hjb.2, if_neg hjb.2, if_pos (show 0 < (k+1)/2 by omega),
        if_neg (show ¬ (i < (k+1)/2) by omega)]
      rw [show 2*((k+1)/2) - 1 - i = 0 + 1 by omega]
      exact hj0 j hjb.1
  · rw [if_pos (show i + 1 < k by omega), if_neg h1]
    rcases lt_trichotomy (i+1) ((k+1)/2) with h | h | h
    · obtain ⟨j0, hj0⟩ := G_adj b i (by omega)
      refine le_trans (card_le_of_vals _ {j0} ?_) (by simp)
      intro j hj; rw [Finset.mem_singleton]; by_contra hjb; apply hj
      unfold cw
      by_cases e : j.val = b
      · rw [if_pos e, if_pos e]; apply decide_eq_decide.2; constructor <;> intro <;> omega
      · rw [if_neg e, if_neg e, if_pos h, if_pos (show i < (k+1)/2 by omega)]
        exact (hj0 j hjb).symm
    · refine le_trans (card_le_of_vals _ {b} ?_) (by simp)
      intro j hj; rw [Finset.mem_singleton]; by_contra hjb; apply hj
      unfold cw
      rw [if_neg hjb, if_neg hjb, if_neg (show ¬ (i + 1 < (k+1)/2) by omega),
        if_pos (show i < (k+1)/2 by omega)]
      congr 1; omega
    · obtain ⟨j0, hj0⟩ := G_adj b (2*((k+1)/2) - 1 - (i+1)) (by omega)
      refine le_trans (card_le_of_vals _ {j0} ?_) (by simp)
      intro j hj; rw [Finset.mem_singleton]; by_contra hjb; apply hj
      unfold cw
      by_cases e : j.val = b
      · rw [if_pos e, if_pos e]; apply decide_eq_decide.2; constructor <;> intro <;> omega
      · rw [if_neg e, if_neg e, if_neg (show ¬ (i+1 < (k+1)/2) by omega),
          if_neg (show ¬ (i < (k+1)/2) by omega)]
        have := hj0 j hjb
        rw [show 2*((k+1)/2) - 1 - (i+1) + 1 = 2*((k+1)/2) - 1 - i by omega] at this
        exact this

theorem cw_cost (k b : ℕ) (hk2 : 2 ≤ k) (hk : k ≤ 2^(b+1)) :
    ∑ j ∈ range (b+1), chgB k (cw k b j) ≤ k + k % 2 := by
  have h0 : ∑ j ∈ range (b+1), chgB k (cw k b j) = ∑ j : Fin (b+1), chgB k (cw k b j.val) :=
    (Fin.sum_univ_eq_sum_range (fun j => chgB k (cw k b j)) (b+1)).symm
  have h1 : ∑ j : Fin (b+1), chgB k (cw k b j.val) = ∑ i : Fin k,
      (univ.filter (fun j : Fin (b+1) =>
        cw k b j.val ((i.val + 1) % k) ≠ cw k b j.val i.val)).card := by
    simp only [chgB, Finset.card_filter]
    rw [Finset.sum_comm]
  rw [h0, h1]
  refine le_trans (Finset.sum_le_sum (fun i _ => cw_ham k b hk2 hk i.val i.2)) ?_
  rw [Finset.sum_add_distrib]
  have h2 : ∑ i : Fin k, (if i.val + 1 = k then k % 2 else 0) = k % 2 := by
    rw [Finset.sum_eq_single (⟨k-1, by omega⟩ : Fin k)]
    · rw [if_pos]; show k - 1 + 1 = k; omega
    · intro i _ hi; rw [if_neg]; intro e; apply hi; apply Fin.ext; show i.val = k - 1; omega
    · intro h; exact absurd (mem_univ _) h
  rw [h2]; simp

theorem gray_asm {m l : ℕ} {n : Fin m → ℕ} {ans : Cut n → Wt n → Prop} (hA : Model n l ans)
    (hl : 2 ≤ l) (hn : ∀ a, 2 ≤ n a) (bits : Fin m → ℕ) (hb : ∀ a, n a ≤ 2^bits a) (q : ℕ)
    (e : (Σ a : Fin m, Fin (bits a)) → Fin q) (he : Function.Injective e) :
    ∃ test : Fin q → Wt n, Rel ans q 1 test ∧ Chg q test ≤ Opt n 1 := by
  have hb1 : ∀ a, bits a - 1 + 1 = bits a := by
    intro a; by_contra h
    have h0 : bits a = 0 := by omega
    have := hb a; rw [h0, pow_zero] at this; have := hn a; omega
  obtain ⟨test, h1, h2⟩ := assemble hA hl hn bits (fun a => cw (n a) (bits a - 1)) 1 q e he (by
    intro a i i' hi hi' hne
    obtain ⟨j, hj, hjne⟩ := cw_inj (n a) (bits a - 1) (by rw [hb1 a]; exact hb a) i i' hi hi' hne
    apply Finset.card_pos.2
    exact ⟨⟨j, by have := hb1 a; omega⟩, Finset.mem_filter.2 ⟨mem_univ _, hjne⟩⟩)
  refine ⟨test, h1, ?_⟩
  rw [h2]; apply Finset.sum_le_sum; intro a _
  have e1 : ∑ j : Fin (bits a), chgB (n a) (cw (n a) (bits a - 1) j.val) =
      ∑ j ∈ range (bits a), chgB (n a) (cw (n a) (bits a - 1) j) :=
    Fin.sum_univ_eq_sum_range (fun j => chgB (n a) (cw (n a) (bits a - 1) j)) (bits a)
  have h3 := cw_cost (n a) (bits a - 1) (hn a) (by rw [hb1 a]; exact hb a)
  rw [hb1 a] at h3
  rw [Nat.mul_one]
  exact e1.le.trans h3

theorem diff_append {m : ℕ} {n : Fin m → ℕ} {ans : Cut n → Wt n → Prop} (q1 q2 : ℕ)
    (t1 : Fin q1 → Wt n) (t2 : Fin q2 → Wt n) (c h : Cut n) :
    Diff ans (q1+q2) (Fin.append t1 t2) c h = Diff ans q1 t1 c h + Diff ans q2 t2 c h := by
  unfold Diff
  rw [card_filter_c, card_filter_c, card_filter_c, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

theorem code_add {m : ℕ} {n : Fin m → ℕ} {ans : Cut n → Wt n → Prop} {d1 B1 d2 B2 : ℕ}
    (h1 : Code ans d1 B1) (h2 : Code ans d2 B2) : Code ans (d1+d2) (B1+B2) := by
  obtain ⟨q1, t1, r1, c1⟩ := h1
  obtain ⟨q2, t2, r2, c2⟩ := h2
  refine ⟨q1+q2, Fin.append t1 t2, ?_, ?_⟩
  · intro c h hne; rw [diff_append]; exact Nat.add_le_add (r1 c h hne) (r2 c h hne)
  · have h3 : Chg (q1+q2) (Fin.append t1 t2) = Chg q1 t1 + Chg q2 t2 := by
      unfold Chg; rw [Fin.sum_univ_add]; simp only [Fin.append_left, Fin.append_right]
    omega

theorem code_zero {m : ℕ} {n : Fin m → ℕ} {ans : Cut n → Wt n → Prop} : Code ans 0 0 :=
  ⟨0, fun t => Fin.elim0 t, fun _ _ _ => Nat.zero_le _, by simp [Chg]⟩

theorem code_mul {m : ℕ} {n : Fin m → ℕ} {ans : Cut n → Wt n → Prop} {d B : ℕ}
    (h : Code ans d B) : ∀ e, Code ans (e*d) (e*B)
  | 0 => by rw [Nat.zero_mul, Nat.zero_mul]; exact code_zero
  | (e+1) => by rw [Nat.succ_mul, Nat.succ_mul]; exact code_add (code_mul h e) h

theorem arith (k d : ℕ) : d/2 * (2*k) + d % 2 * (k*1 + (k*1) % 2) ≤ k*d + (k*d) % 2 := by
  rcases Nat.mod_two_eq_zero_or_one d with h | h
  · rw [h]; obtain ⟨e, rfl⟩ : ∃ e, d = 2*e := ⟨d/2, by omega⟩
    have h1 : 2*e/2 = e := by omega
    have h2 : k*(2*e) = e*(2*k) := by ring
    rw [h1, h2]; generalize e*(2*k) = y; omega
  · rw [h]; obtain ⟨e, rfl⟩ : ∃ e, d = 2*e+1 := ⟨d/2, by omega⟩
    have h1 : (2*e+1)/2 = e := by omega
    have h2 : k*(2*e+1) = 2*(e*k) + k := by ring
    have h3 : e*(2*k) = 2*(e*k) := by ring
    rw [h1, h2, h3]; generalize e*k = x; omega

theorem upper {m l : ℕ} {n : Fin m → ℕ} {ans : Cut n → Wt n → Prop} (hA : Model n l ans)
    (hl : 2 ≤ l) (hn : ∀ a, 2 ≤ n a) (d : ℕ) : Code ans d (Opt n d) := by
  have h2 := code_mul (sing_code hA hl hn) (d/2)
  obtain ⟨test, r1, c1⟩ := gray_asm hA hl hn n (fun a => le_of_lt Nat.lt_two_pow_self) _
    (Fintype.equivFin (Σ a : Fin m, Fin (n a))) (Fintype.equivFin _).injective
  have h1 : Code ans 1 (Opt n 1) := ⟨_, test, r1, c1⟩
  obtain ⟨q, t, r, c⟩ := code_add h2 (code_mul h1 (d % 2))
  have e : d/2*2 + d % 2*1 = d := by omega
  rw [e] at r
  refine ⟨q, t, r, c.trans ?_⟩
  unfold Opt
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro a _
  exact arith (n a) d

theorem core {m l : ℕ} (hm : 0 < m) (hl : 2 ≤ l) (n : Fin m → ℕ) (hn : ∀ a, 2 ≤ n a)
    (ans : Cut n → Wt n → Prop) (hA : Model n l ans) :
    (∀ d B : ℕ, (∃ q : ℕ, ∃ test : Fin q → Wt n, Rel ans q d test ∧ Chg q test ≤ B) ↔
      Opt n d ≤ B) ∧
    (∀ (q d : ℕ) (test : Fin q → Wt n), Rel ans q d test → Chg q test = Opt n d →
      ∀ t, Loc ans (test t)) ∧
    ∀ q : ℕ, (∃ test : Fin q → Wt n, Rel ans q 1 test ∧ Chg q test = Opt n 1) ↔
      ∃ bits : Fin m → ℕ, (∑ a, bits a) ≤ q ∧ ∀ a, n a ≤ 2^(bits a) := by
  refine ⟨fun d B => ⟨?_, ?_⟩, fun q d test hr he t => eq_local hA hn hm q d test hr he t,
    fun q => ⟨?_, ?_⟩⟩
  · rintro ⟨q, test, hr, hc⟩; exact (lower hA hn q d test hr).trans hc
  · intro h; obtain ⟨q, test, hr, hc⟩ := upper hA hl hn d; exact ⟨q, test, hr, hc.trans h⟩
  · rintro ⟨test, hr, he⟩; exact bits_of hA hn hm q test hr he
  · rintro ⟨bits, hq, hb⟩
    have hcard : Fintype.card (Σ a : Fin m, Fin (bits a)) ≤ Fintype.card (Fin q) := by
      rw [Fintype.card_sigma, Fintype.card_fin]; simpa using hq
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
    obtain ⟨test, hr, hc⟩ := gray_asm hA hl hn bits hb q e e.injective
    exact ⟨test, hr, le_antisymm hc (lower hA hn q 1 test hr)⟩

theorem off_mono {m : ℕ} (n : Fin m → ℕ) (a a' : Fin m) (h : a < a')
    {d1 : DecidablePred (fun t : Fin m => t < a)} {d2 : DecidablePred (fun t : Fin m => t < a')} :
    (∑ i ∈ @Finset.filter _ (fun t => t < a) d1 univ, n i) + n a ≤
      ∑ i ∈ @Finset.filter _ (fun t => t < a') d2 univ, n i := by
  classical
  have h1 : a ∉ @Finset.filter _ (fun t => t < a) d1 univ := by
    rw [mem_filter_g]; exact fun h => lt_irrefl _ h.2
  rw [add_comm, ← Finset.sum_insert h1]
  apply Finset.sum_le_sum_of_subset
  intro t ht
  rw [Finset.mem_insert, mem_filter_g] at ht
  rw [mem_filter_g]
  rcases ht with rfl | ht
  · exact ⟨mem_univ _, h⟩
  · exact ⟨mem_univ _, lt_trans ht.2 h⟩

theorem off_top {m : ℕ} (n : Fin m → ℕ) (a : Fin m)
    {d1 : DecidablePred (fun t : Fin m => t < a)} :
    (∑ i ∈ @Finset.filter _ (fun t => t < a) d1 univ, n i) + n a ≤ ∑ i, n i := by
  classical
  have h1 : a ∉ @Finset.filter _ (fun t => t < a) d1 univ := by
    rw [mem_filter_g]; exact fun h => lt_irrefl _ h.2
  rw [add_comm, ← Finset.sum_insert h1]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

end PEqualNP.Outside.L_lib_2590

theorem PEqualNP.Outside.L_lib_2590 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ m b l : ℕ, 0 < m → 0 < b → 2 ≤ l →
  let I := Fin m
  ∀ n : I → ℕ, (∀ a, 2 ≤ n a) →
  let s := ∑ a : I, n a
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
  let offset := fun (a : I) => ∑ i ∈ (Finset.univ.filter (fun t : I => t < a)), n i
  let Cut := (a : I) → Fin (n a)
  let W := (a : I) → Fin (n a) → ℤ
  let answers := fun (c : Cut) (w : W) => fits (fun h =>
    ∑ a : I, ∑ j : Fin (n a),
      let k := (j.val + n a - (c a).val) % n a
      if h.1.val = offset a + k ∧ h.2.val = offset a + (n a - 1 - k) then w a j else 0)
  let pins := fun (w : W) => ∑ a : I, (Finset.univ.filter (fun j : Fin (n a) => w a j ≠ 0)).card
  let reliable := fun (q d : ℕ) (test : Fin q → W) =>
    ∀ c h : Cut, c ≠ h → d ≤
      (Finset.univ.filter (fun t : Fin q => ¬ (answers c (test t) ↔ answers h (test t)))).card
  let charge := fun (q : ℕ) (test : Fin q → W) => ∑ t, pins (test t)
  let opt := fun (d : ℕ) => ∑ a : I, (n a*d + (n a*d)%2)
  let localTest := fun (w : W) => ∃ a : I, ∀ c h : Cut,
    c a = h a → (answers c w ↔ answers h w)
  (∀ d B : ℕ, (∃ q : ℕ, ∃ test : Fin q → W, reliable q d test ∧ charge q test ≤ B) ↔ opt d ≤ B) ∧
    (∀ (q d : ℕ) (test : Fin q → W), reliable q d test → charge q test = opt d →
      ∀ t, localTest (test t)) ∧
    ∀ q : ℕ, (∃ test : Fin q → W, reliable q 1 test ∧ charge q test = opt 1) ↔
      ∃ bits : I → ℕ, (∑ a, bits a) ≤ q ∧ ∀ a, n a ≤ 2^(bits a)) := by
  intro m b l hm hb hl I n hn s p D mesh C legal rim step hx vy around F V fits offset Cut W answers pins reliable charge opt localTest
  have hs : 0 < s := by
    have h1 := PEqualNP.Outside.L_lib_2590.off_top n ⟨0, hm⟩
      (d1 := fun t => Classical.propDecidable (t < (⟨0, hm⟩ : Fin m)))
    have h2 := hn ⟨0, hm⟩
    exact lt_of_lt_of_le (by omega) h1
  have hf : PEqualNP.Outside.L_lib_2590.FitsChar l fits :=
    PEqualNP.Outside.L_lib_2590.fits_char s b l hs hb hl
  have hA : PEqualNP.Outside.L_lib_2590.Model n l answers := fun c w =>
    (PEqualNP.Outside.L_lib_2590.ans_char n hn hf offset
      (fun a a' h => PEqualNP.Outside.L_lib_2590.off_mono n a a' h)
      (fun a => PEqualNP.Outside.L_lib_2590.off_top n a) c w _ (fun h => rfl)).trans
      ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
  exact PEqualNP.Outside.L_lib_2590.core hm hl n hn answers hA
