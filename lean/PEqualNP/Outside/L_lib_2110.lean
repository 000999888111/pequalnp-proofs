import PEqualNP.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

namespace PEqualNP.Outside.L_lib_2110
open Finset

def triplePairEquiv : (Fin 5 × Fin 5 × Fin 5 × Fin 5) ≃ (Fin 4 → Fin 5) :=
  ⟨fun entries => ![entries.1, entries.2.1, entries.2.2.1, entries.2.2.2],
    fun columns => (columns 0, columns 1, columns 2, columns 3),
    fun _ => rfl, fun columns => by ext index; fin_cases index <;> rfl⟩

theorem triplePairEquiv_injective (first second third fourth : Fin 5) :
    Function.Injective (triplePairEquiv (first, second, third, fourth)) ↔
      first ≠ second ∧ first ≠ third ∧ first ≠ fourth ∧
        second ≠ third ∧ second ≠ fourth ∧ third ≠ fourth := by
  refine ⟨fun hinj => ?_, fun ⟨h12, h13, h14, h23, h24, h34⟩ left right heq => ?_⟩
  · have distinct (left right : Fin 4) (hne : left ≠ right := by decide) :
        triplePairEquiv (first, second, third, fourth) left ≠
          triplePairEquiv (first, second, third, fourth) right := fun heq => hne (hinj heq)
    exact ⟨distinct 0 1, distinct 0 2, distinct 0 3, distinct 1 2, distinct 1 3, distinct 2 3⟩
  · change ![first, second, third, fourth] left = ![first, second, third, fourth] right at heq
    fin_cases left <;> fin_cases right <;> simp_all [Ne.symm]

theorem sum_injections (term : (Fin 4 → Fin 5) → ℂ) :
    (∑ f : Fin 4 ↪ Fin 5, term f) =
      ∑ first : Fin 5, ∑ second : Fin 5, ∑ third : Fin 5, ∑ fourth : Fin 5,
        if first ≠ second ∧ first ≠ third ∧ first ≠ fourth ∧
            second ≠ third ∧ second ≠ fourth ∧ third ≠ fourth then
          term ![first, second, third, fourth] else 0 := by
  classical
  calc
    _ = ∑ columns : Fin 4 → Fin 5, if Function.Injective columns then term columns else 0 := by
      rw [← (Equiv.subtypeInjectiveEquivEmbedding (Fin 4) (Fin 5)).sum_comp,
        ← sum_filter (p := Function.Injective)]
      exact (sum_subtype _ (fun _ => by simp) term).symm
    _ = _ := by
      rw [← triplePairEquiv.sum_comp]
      simp only [Fintype.sum_prod_type, triplePairEquiv_injective]
      rfl

abbrev Mat := Fin 4 × Fin 5 → ℂ
abbrev Word := Fin 4 → ℂ
abbrev assignment := Fin 4 ↪ Fin 5
def vals (M : Mat) (f : Fin 4 → Fin 5) : Word := fun i => M (i, f i)

def one (x : Word) := x 0 + x 1 + x 2 + x 3
def two (x : Word) := x 0*x 1 + x 0*x 2 + x 0*x 3 + x 1*x 2 + x 1*x 3 + x 2*x 3
def three (x : Word) := x 0*x 1*x 2 + x 0*x 1*x 3 + x 0*x 2*x 3 + x 1*x 2*x 3
def four (x : Word) := x 0*x 1*x 2*x 3
noncomputable def moment (q : Word → ℂ) (M : Mat) := ∑ f : assignment, q (vals M f)
noncomputable def perm (M : Mat) := ∑ f : assignment, ∏ i, (1 + M (i,f i))
def level (L : Submodule ℂ Mat) := ∀ M ∈ L, perm M = 120

theorem expansion (M : Mat) (t : ℂ) : perm (t • M) =
    (∑ _ : assignment, (1 : ℂ)) + t*moment one M + t^2*moment two M +
      t^3*moment three M + t^4*moment four M := by
  simp only [perm,moment,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro f _
  simp only [Fin.prod_univ_four,Pi.smul_apply,smul_eq_mul,one,two,three,four,vals]
  ring

theorem zero_moments {L : Submodule ℂ Mat} (flat : level L) {M : Mat} (hm : M ∈ L) :
    moment two M = 0 ∧ moment four M = 0 := by
  have h (t : ℂ) := (expansion M t).symm.trans (flat _ (L.smul_mem t hm))
  constructor
  · linear_combination (16*h 1 + 16*h (-1) - h 2 - h (-2) - 30*h 0)/24
  · linear_combination (h 2 + h (-2) - 4*h 1 - 4*h (-1) + 6*h 0)/24

def mix (x y : Word) := two (x+y) - two x - two y
noncomputable def qmix (X Y : Mat) := ∑ f : assignment, mix (vals X f) (vals Y f)

theorem zero_qmix {L : Submodule ℂ Mat} (flat : level L) {X Y : Mat}
    (hx : X ∈ L) (hy : Y ∈ L) : qmix X Y = 0 := by
  have eq : qmix X Y = moment two (X+Y) - moment two X - moment two Y := by
    simp only [qmix,mix,moment,Finset.sum_sub_distrib]
    rfl
  rw [eq,(zero_moments flat (L.add_mem hx hy)).1,(zero_moments flat hx).1,
    (zero_moments flat hy).1]
  ring

def cterm (x y : Word) (i : Nat) : ℂ := match i with
  | 1 => y 0 * (x 1*y 2*y 3 + y 1*x 2*y 3 + y 1*y 2*x 3)
  | 2 => y 0 * (y 1*x 2*x 3 + x 1*y 2*x 3 + x 1*x 2*y 3)
  | 3 => y 0 * x 1*x 2*x 3
  | _ => four y

noncomputable def polar (X Y : Mat) (i : Nat) := ∑ f : assignment, cterm (vals X f) (vals Y f) i

theorem expand_four {X : Mat} (Z : ∀ j, X (0,j) = 0) (Y : Mat) (t : ℂ) :
    moment four (t • X+Y) = polar X Y 0 + t*polar X Y 1 +
      t^2*polar X Y 2 + t^3*polar X Y 3 := by
  simp only [moment,polar,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro f _
  simp only [cterm,four,vals,Pi.smul_apply,Pi.add_apply,smul_eq_mul,Z,mul_zero,zero_add]
  ring

theorem zero_polar {L : Submodule ℂ Mat} (flat : level L) {X Y : Mat}
    (hx : X ∈ L) (hy : Y ∈ L) (Z : ∀ j, X (0,j) = 0) :
    polar X Y 2 = 0 ∧ polar X Y 3 = 0 := by
  have h (t : ℂ) := (expand_four Z Y t).symm.trans
    (zero_moments flat (L.add_mem (L.smul_mem t hx) hy)).2
  constructor
  · linear_combination (h 1 + h (-1) - 2*h 0)/2
  · linear_combination (h 2 - h (-2) - 2*h 1 + 2*h (-1))/12

def block (A B : Word) : Mat := fun ij => ![A ij.1, -A ij.1, B ij.1, -B ij.1, 0] ij.2
def rowvec (s t : ℂ) : Fin 5 → ℂ := ![s, -s, t, -t, 0]
def mixed (A B : Word) := A 1*B 2*B 3 + B 1*A 2*B 3 + B 1*B 2*A 3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem top_cubic (A B : Word) (Y : Mat) (s t : ℂ)
    (hz : ∀ j, Y (0,j) = rowvec s t j) :
    polar (block A B) Y 3 = 4 * (s * mixed A B + t * mixed B A) := by
  unfold polar
  rw [sum_injections (fun f => cterm (vals (block A B) f) (vals Y f) 3)]
  simp (config := {decide := true}) only [Fin.sum_univ_five, cterm, vals, block, hz, rowvec,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, ne_eq, and_true,
    and_false, ite_true, ite_false, zero_mul, mul_zero, zero_add, add_zero, mixed]
  ring

def mode (a r : ℂ) : Word := ![0, a, a*r, a*(-1-r)]
def shape (a c r : ℂ) : Mat := block (mode a r) (![0,c,c*(-1-r),c*r])
def liftRows (z u v : Fin 5 → ℂ) : Mat :=
  fun ij => (![z, u, v, fun j => -(z j + u j + v j)] : Fin 4 → Fin 5 → ℂ) ij.1 ij.2

theorem liftRows_eq {Y : Mat} (z : Fin 5 → ℂ) (top : ∀ j, Y (0,j) = z j)
    (center : ∀ j, (∑ i, Y (i,j)) = 0) :
    Y = liftRows z (fun j => Y (1,j)) (fun j => Y (2,j)) := by
  funext ⟨i,j⟩
  fin_cases i
  · exact top j
  · rfl
  · rfl
  · change Y (3,j) = -(z j + Y (1,j) + Y (2,j))
    have h := center j
    rw [Fin.sum_univ_four,top] at h
    linear_combination h

theorem mix_cross (x y : Word) : mix x y =
    x 0*(y 1+y 2+y 3) + x 1*(y 0+y 2+y 3) +
    x 2*(y 0+y 1+y 3) + x 3*(y 0+y 1+y 2) := by
  simp only [mix,two,Pi.add_apply]
  ring

def dot (X Y : Mat) := ∑ i : Fin 4, ∑ j : Fin 5, X (i,j)*Y (i,j)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem q_shape (a c r : ℂ) (Y : Mat) :
    qmix (shape a c r) Y = 6*dot (shape a c r) Y := by
  unfold qmix
  rw [sum_injections (fun f => mix (vals (shape a c r) f) (vals Y f))]
  simp (config := {decide := true}) only [dot, Fin.sum_univ_four, Fin.sum_univ_five, mix_cross,
    vals, shape, block, mode, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, ne_eq,
    and_true, and_false, ite_true, ite_false, zero_mul, zero_add, add_zero, neg_zero]
  ring

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem quartic_shape (a c r : ℂ) (hr : r^2+r+1=0) (u v : Fin 5 → ℂ) :
    let Y := liftRows (rowvec (a^3) (c^3)) u v
    polar (shape a c r) Y 2 = 2*a^2*c^2*dot (shape a c r) Y + 8*a^4*c^4 := by
  dsimp only
  have hr2 : r^2 = -1-r := by linear_combination hr
  unfold polar
  rw [sum_injections (fun f => cterm (vals (shape a c r) f)
    (vals (liftRows (rowvec (a^3) (c^3)) u v) f) 2)]
  simp (config := {decide := true}) only [dot, Fin.sum_univ_four, Fin.sum_univ_five, cterm,
    vals, shape, block, mode, liftRows, rowvec, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
    Matrix.tail_cons, ne_eq, and_true, and_false, ite_true, ite_false, zero_mul,
    mul_zero, zero_add, add_zero, neg_zero]
  ring_nf
  simp only [hr2]
  ring

theorem det_nonzero {A B : Word} (az : A 0=0) (bz : B 0=0)
    (ha : A 3 = -(A 1+A 2)) (hb : B 3 = -(B 1+B 2))
    (ind : ∀ s t : ℂ, (∀ i, s*A i+t*B i=0) → s=0 ∧ t=0) :
    A 1*B 2-A 2*B 1 ≠ 0 := by
  intro hd
  obtain ⟨b1,na1⟩ := ind (B 1) (-(A 1)) (by
    intro i
    fin_cases i
    · simp [az,bz]
    · change B 1*A 1 + -A 1*B 1 = 0
      ring
    · change B 1*A 2 + -A 1*B 2 = 0
      linear_combination -hd
    · change B 1*A 3 + -A 1*B 3 = 0
      rw [ha,hb]
      linear_combination hd)
  have a1 : A 1=0 := neg_eq_zero.mp na1
  obtain ⟨_,na2⟩ := ind (B 2) (-(A 2)) (by
    intro i
    fin_cases i
    · simp [az,bz]
    · simp [a1,b1]
    · change B 2*A 2 + -A 2*B 2 = 0
      ring
    · change B 2*A 3 + -A 2*B 3 = 0
      rw [ha,hb,a1,b1]
      ring)
  have a2 : A 2=0 := neg_eq_zero.mp na2
  have a3 : A 3=0 := by simp [ha,a1,a2]
  have contra := (ind 1 0 (by intro i; fin_cases i <;> simp [az,a1,a2,a3])).1
  exact one_ne_zero contra

theorem discriminant (A B : Word) (ha : A 3 = -(A 1+A 2)) (hb : B 3 = -(B 1+B 2)) :
    (mixed B A)^2-3*(A 1*A 2*A 3)*mixed A B =
      (A 1*B 2-A 2*B 1)^2*((A 1)^2+A 1*A 2+(A 2)^2) := by
  simp only [mixed,ha,hb]
  ring

theorem first_mode {A B : Word} (ha : A 3 = -(A 1+A 2)) (hb : B 3 = -(B 1+B 2))
    (d : A 1*B 2-A 2*B 1 ≠ 0) (h1 : mixed A B=0) (h2 : mixed B A=0) :
    (A 1)^2+A 1*A 2+(A 2)^2=0 := by
  have h := (discriminant A B ha hb).symm
  rw [h1,h2] at h
  exact (mul_eq_zero.mp (h.trans (by ring))).resolve_left (pow_ne_zero _ d)

theorem modes {A B : Word} (az : A 0=0) (bz : B 0=0)
    (ha : A 3 = -(A 1+A 2)) (hb : B 3 = -(B 1+B 2))
    (d : A 1*B 2-A 2*B 1 ≠ 0) (h1 : mixed A B=0) (h2 : mixed B A=0) :
    A 1≠0 ∧ B 1≠0 ∧ ∃ r : ℂ, r^2+r+1=0 ∧ block A B = shape (A 1) (B 1) r := by
  have qa := first_mode ha hb d h1 h2
  have rev : B 1*A 2-B 2*A 1≠0 := by intro h; apply d; linear_combination -h
  have qb := first_mode hb ha rev h2 h1
  have an : A 1 ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : 2 ≠ 0),zero_mul,zero_add,zero_add] at qa
    apply d
    simp [h, pow_eq_zero_iff (by decide : 2≠0) |>.mp qa]
  have cn : B 1 ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : 2 ≠ 0),zero_mul,zero_add,zero_add] at qb
    apply d
    simp [h, pow_eq_zero_iff (by decide : 2≠0) |>.mp qb]
  let r := A 2 / A 1
  have br : A 2=A 1*r := by dsimp [r]; field_simp
  have hr : r^2+r+1=0 := by
    dsimp [r]
    field_simp
    linear_combination qa
  have prod : (B 2-B 1*r)*(B 2+B 1*(1+r))=0 := by
    linear_combination qb - (B 1)^2*hr
  have leftn : B 2-B 1*r≠0 := by
    intro bad
    apply d
    rw [br]
    linear_combination A 1*bad
  have er : B 2=B 1*(-1-r) := by
    linear_combination (mul_eq_zero.mp prod).resolve_left leftn
  have av : A = mode (A 1) r := by
    funext i
    fin_cases i
    · exact az
    · rfl
    · exact br
    · change A 3=A 1*(-1-r)
      rw [ha,br]
      ring
  have bv : B = (![0,B 1,B 1*(-1-r),B 1*r] : Word) := by
    funext i
    fin_cases i
    · exact bz
    · rfl
    · exact er
    · change B 3=B 1*r
      rw [hb,er]
      ring
  exact ⟨an,cn,r,hr,congrArg₂ block av bv⟩

def realized (L : Submodule ℂ Mat) (z : Fin 5 → ℂ) := ∃ Y ∈ L, ∀ j, Y (0,j) = z j

theorem three_rows {A B : Word} (az : A 0=0) (bz : B 0=0)
    (ind : ∀ s t : ℂ, (∀ i, s*A i+t*B i=0) → s=0 ∧ t=0)
    (L : Submodule ℂ Mat) (hx : block A B ∈ L)
    (col : ∀ Y ∈ L, ∀ j, (∑ i, Y (i,j)) = 0) (flat : level L) :
    ¬realized L (rowvec 1 0) ∨ ¬realized L (rowvec 0 1) ∨
      ¬realized L (rowvec ((A 1)^3) ((B 1)^3)) := by
  classical
  by_cases p : realized L (rowvec 1 0)
  · right
    by_cases q : realized L (rowvec 0 1)
    · right
      rintro ⟨Y,hy,top⟩
      have za (j : Fin 5) : block A B (0,j)=0 := by fin_cases j <;> simp [block,az,bz]
      have mixed_at {s t : ℂ} (real : realized L (rowvec s t)) :
          4*(s*mixed A B+t*mixed B A)=0 := by
        obtain ⟨U,hu,hz⟩ := real
        rw [← top_cubic A B U s t hz]
        exact (zero_polar flat hx hu za).2
      have h1 : mixed A B=0 := by linear_combination (mixed_at p)/4
      have h2 : mixed B A=0 := by linear_combination (mixed_at q)/4
      have ca := col _ hx 0
      have cb := col _ hx 2
      simp only [Fin.sum_univ_four,block, Matrix.cons_val_zero, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons,az,bz,zero_add] at ca cb
      have ha : A 3= -(A 1+A 2) := by linear_combination ca
      have hb : B 3= -(B 1+B 2) := by linear_combination cb
      obtain ⟨an,cn,r,hr,hs⟩ := modes az bz ha hb (det_nonzero az bz ha hb ind) h1 h2
      have dz := zero_qmix flat hx hy
      have hp := (zero_polar flat hx hy za).1
      rw [hs,q_shape] at dz
      rw [hs] at hp
      have hY := liftRows_eq _ top (col _ hy)
      have hq := quartic_shape (A 1) (B 1) r hr (fun j => Y (1,j)) (fun j => Y (2,j))
      dsimp only at hq
      rw [← hY] at hq
      have bad : (A 1)^4*(B 1)^4=0 := by
        linear_combination (hp - hq)/8 - (A 1)^2*(B 1)^2*dz/24
      exact (mul_ne_zero (pow_ne_zero _ an) (pow_ne_zero _ cn)) bad
    · exact Or.inl q
  · exact Or.inl p

theorem missing_row {A B : Word} (az : A 0=0) (bz : B 0=0)
    (ind : ∀ s t : ℂ, (∀ i, s*A i+t*B i=0) → s=0 ∧ t=0)
    (L : Submodule ℂ Mat) (hx : block A B ∈ L)
    (col : ∀ Y ∈ L, ∀ j, (∑ i, Y (i,j)) = 0) (flat : level L) :
    ∃ z : Fin 5 → ℂ, (∑ j, z j)=0 ∧ ¬ realized L z := by
  have zero (s t : ℂ) : (∑ j, rowvec s t j) = 0 := by simp [rowvec,Fin.sum_univ_five]
  rcases three_rows az bz ind L hx col flat with h | h | h
  · exact ⟨_,zero _ _,h⟩
  · exact ⟨_,zero _ _,h⟩
  · exact ⟨_,zero _ _,h⟩

end PEqualNP.Outside.L_lib_2110

theorem PEqualNP.Outside.L_lib_2110 : (∀ A B : Fin 4 → ℂ, A 0 = 0 → B 0 = 0 →
  (∀ s t : ℂ, (∀ i, s * A i + t * B i = 0) → s = 0 ∧ t = 0) →
  let X := fun ij : Fin 4 × Fin 5 =>
    (![A ij.1, -(A ij.1), B ij.1, -(B ij.1), 0] : Fin 5 → ℂ) ij.2
  ∀ L : Submodule ℂ (Fin 4 × Fin 5 → ℂ), X ∈ L →
    (∀ Y ∈ L, (∀ i, (∑ j, Y (i,j)) = 0) ∧ (∀ j, (∑ i, Y (i,j)) = 0) ∧
      (∑ f : Fin 4 ↪ Fin 5, ∏ i : Fin 4, (1 + Y (i,f i))) = 120) →
    ∃ z : Fin 5 → ℂ, (∑ j, z j) = 0 ∧ ¬ ∃ Y ∈ L, ∀ j, Y (0,j) = z j) := by
  intro A B az bz ind
  dsimp only
  intro L hx h
  exact PEqualNP.Outside.L_lib_2110.missing_row az bz ind L hx
    (fun Y hy => (h Y hy).2.1) (fun Y hy => (h Y hy).2.2)
