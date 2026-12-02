import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Dist
import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_630_aux
abbrev Rect (n nh : Nat) := Fin (n+2) × Fin (nh+1)
theorem word_card (n nh : Nat) : Fintype.card (Rect n nh) = (n+2)*(nh+1) := by simp [Rect]
noncomputable section

namespace PositiveHeight

def proper {V : Type} (E : V → V → Prop) (A : V → Int) : Prop :=
  ∀ v w, E v w → |A v - A w| = 1

def count {V : Type} [Fintype V] (A B : V → Int) : Nat :=
  ∑ v, ((B v-A v)/2).toNat

theorem reach {V : Type} [Fintype V] [DecidableEq V] (E : V → V → Prop)
    (esymm : ∀ v w, E v w → E w v) (B : V → Int) (pB : proper E B)
    (A : V → Int) (pA : proper E A) (hab : ∀ v, A v ≤ B v)
    (hp : ∀ v, A v % 2 = B v % 2) :
    ∃ f : Nat → V → Int, f 0 = A ∧ f (count A B) = B ∧
      (∀ j, proper E (f j) ∧ ∀ v, A v ≤ f j v ∧ f j v ≤ B v) ∧
      ∀ j < count A B, ∃ v, f (j+1) v = f j v + 2 ∧ ∀ w, w ≠ v → f (j+1) w = f j w := by
  classical
  generalize hn : count A B = n
  induction n using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    by_cases eq : A = B
    · subst A
      have hn0 : n = 0 := by simpa [count] using hn.symm
      subst n
      exact ⟨fun _ => B,rfl,rfl,fun _ => ⟨pB,fun _ => ⟨le_rfl,le_rfl⟩⟩,by omega⟩
    · let S := Finset.univ.filter fun v => A v < B v
      have hS : S.Nonempty := by
        by_contra hnS
        apply eq
        funext v
        have := hab v
        have h := fun (hh : A v < B v) =>
          hnS ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ v,hh⟩⟩
        exact le_antisymm (hab v) (le_of_not_gt h)
      obtain ⟨v,hv,hmin⟩ := S.exists_min_image A hS
      have hstrict := (Finset.mem_filter.mp hv).2
      have hgap : A v + 2 ≤ B v := by have := hp v; omega
      have hnbr (z : V) (hz : E v z) : A z = A v+1 := by
        have h₁ := pA v z hz
        have h₂ := pB v z hz
        by_contra bad
        have az : A z = A v-1 := by rw [abs_eq (by decide : (0:Int) ≤ 1)] at h₁; omega
        have bz : A z < B z := by rw [abs_eq (by decide : (0:Int) ≤ 1)] at h₂; omega
        have hminz := hmin z (Finset.mem_filter.mpr ⟨Finset.mem_univ z,bz⟩)
        omega
      let A' := Function.update A v (A v+2)
      have ne' (z : V) (hz : z ≠ v) : A' z = A z := Function.update_of_ne hz ..
      have ev : A' v = A v+2 := Function.update_self ..
      have proper' : proper E A' := by
        intro x y e
        by_cases xv : x = v
        · subst x
          have h := hnbr y e
          by_cases yv : y = v
          · subst y; omega
          rw [ev,ne' y yv,h,abs_of_nonneg (by omega)]; omega
        · by_cases yv : y = v
          · subst y
            have h := hnbr x (esymm x v e)
            rw [ev,ne' x xv,h,abs_of_nonpos (by omega)]; omega
          · rw [ne' x xv,ne' y yv]; exact pA x y e
      have between : ∀ z, A z ≤ A' z ∧ A' z ≤ B z := by
        intro z; by_cases zv : z = v
        · subst z; rw [ev]; omega
        · rw [ne' z zv]; exact ⟨le_rfl,hab z⟩
      have hp' : ∀ z, A' z % 2 = B z % 2 := by
        intro z; by_cases zv : z = v
        · subst z; rw [ev]; have := hp v; omega
        · rw [ne' z zv]; exact hp z
      have hcnt : count A' B + 1 = count A B := by
        unfold count
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v),
            ← Finset.sum_erase_add _ (fun z => ((B z-A z)/2).toNat) (Finset.mem_univ v)]
        have heq : ∀ z ∈ Finset.univ.erase v, ((B z-A' z)/2).toNat = ((B z-A z)/2).toNat := by
          intro z hz; rw [ne' z (Finset.mem_erase.mp hz).1]
        rw [Finset.sum_congr rfl heq,ev]; omega
      obtain ⟨g,hg0,hgB,hgood,hstep⟩ := ih (count A' B) (by omega) A'
        proper' (fun z => (between z).2) hp' rfl
      refine ⟨fun j => Nat.casesOn j A g,rfl,?_,?_,?_⟩
      · have he : n = count A' B + 1 := by omega
        rw [he]; exact hgB
      · intro j; cases j with
        | zero => exact ⟨pA,fun z => ⟨le_rfl,hab z⟩⟩
        | succ j => exact ⟨(hgood j).1,fun z => ⟨(between z).1.trans ((hgood j).2 z).1,((hgood j).2 z).2⟩⟩
      · intro j hj; cases j with
        | zero => exact ⟨v,by change g 0 v = A v + 2; rw [hg0]; exact ev,
                           fun z hz => by change g 0 z = A z; rw [hg0]; exact ne' z hz⟩
        | succ j => exact hstep j (by omega)

end PositiveHeight

namespace KingCone
noncomputable section

variable {n nh k : Nat} {G : SimpleGraph (Rect n nh)} {p : Fin (k+1) → Rect n nh}
  {A : Rect n nh → Int} {Z : Fin (k+1) → Int}

def cone (G : SimpleGraph (Rect n nh)) (p : Fin (k+1) → Rect n nh) (A : Rect n nh → Int)
    (Z : Fin (k+1) → Int) (v : Rect n nh) : Int :=
  max (A v) (Finset.univ.sup' Finset.univ_nonempty (fun i => Z i - (G.dist (p i) v : Int)))

theorem le_iff {v : Rect n nh} {z : Int} : cone G p A Z v ≤ z ↔
    A v ≤ z ∧ ∀ i, Z i - (G.dist (p i) v : Int) ≤ z := by
  simp [cone, max_le_iff, Finset.sup'_le_iff]

theorem above (v : Rect n nh) : A v ≤ cone G p A Z v := (le_iff.mp le_rfl).1
theorem term (i : Fin (k+1)) (v : Rect n nh) :
    Z i - (G.dist (p i) v : Int) ≤ cone G p A Z v := (le_iff.mp le_rfl).2 i

theorem walk_bounds (unit : ∀ v w, G.Adj v w → |A v-A w|=1)
    {x y : Rect n nh} (w : G.Walk x y) :
    -(w.length:Int) ≤ A x-A y ∧ A x-A y ≤ w.length ∧
      (A x-A y) % 2 = (w.length:Int) % 2 := by
  induction w with
  | nil => simp
  | @cons x y z hxy w ih =>
    have a := unit _ _ hxy
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    rcases le_total (A x-A y) 0 with hn|hn
    · rw [abs_of_nonpos hn] at a; omega
    · rw [abs_of_nonneg hn] at a; omega

theorem dist_bounds (conn : G.Connected) (unit : ∀ v w, G.Adj v w → |A v-A w|=1)
    (x y : Rect n nh) : -(G.dist x y:Int) ≤ A x-A y ∧ A x-A y ≤ (G.dist x y:Int) ∧
      (A x-A y) % 2 = (G.dist x y:Int) % 2 := by
  obtain ⟨w,hw⟩ := conn.exists_walk_length_eq_dist x y
  simpa only [hw] using walk_bounds unit w

theorem spec (conn : G.Connected) (unit : ∀ v w, G.Adj v w → |A v-A w|=1)
    (parity : ∀ i, Z i % 2 = A (p i) % 2) :
    (∀ v w, G.Adj v w → |cone G p A Z v-cone G p A Z w|=1) ∧
    (∀ v, cone G p A Z v%2=A v%2) ∧
    (∀ v, A v ≤ cone G p A Z v) ∧ (∀ i, Z i ≤ cone G p A Z (p i)) := by
  classical
  have modEq (v : Rect n nh) : cone G p A Z v % 2 = A v % 2 := by
    obtain ⟨i, _, e⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => Z i - (G.dist (p i) v:Int))
    have hv := (dist_bounds conn unit (p i) v).2.2
    have hi := parity i
    unfold cone
    rw [e]
    omega
  have lip (v w : Rect n nh) (vw : G.Adj v w) : cone G p A Z v ≤ cone G p A Z w + 1 := by
    apply le_iff.mpr
    constructor
    · have hh := unit v w vw
      have b := above (G:=G) (p:=p) (A:=A) (Z:=Z) w
      rw [abs_eq (by decide : (0:Int) ≤ 1)] at hh
      omega
    · intro i
      have d := conn.dist_triangle (u:=p i) (v:=v) (w:=w)
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr vw] at d
      have h := term (G:=G) (p:=p) (A:=A) (Z:=Z) i w
      omega
  refine ⟨?_,modEq,above,fun i => ?_⟩
  · intro v w e
    have l := lip v w e
    have r := lip w v e.symm
    have pv := modEq v
    have pw := modEq w
    have h := unit v w e
    rw [abs_eq (by decide : (0:Int) ≤ 1)] at h ⊢
    omega
  · simpa using term (G:=G) (p:=p) (A:=A) (Z:=Z) i (p i)

theorem at_port (i : Fin (k+1)) (base : A (p i) ≤ Z i)
    (fit : ∀ j, Z j - Z i ≤ (G.dist (p j) (p i):Int)) :
    cone G p A Z (p i) = Z i := by
  apply le_antisymm (le_iff.mpr ⟨base,fun j => by have := fit j; omega⟩)
  simpa using term (G:=G) (p:=p) (A:=A) (Z:=Z) i (p i)

end
end KingCone

namespace PhysicalTest

def tone (z : Int) : Fin 3 := Fin.ofNat 3 ((z%3).toNat)

theorem tone_iff {a b : Int} : tone a = tone b ↔ a%3 = b%3 := by
  rw [Fin.ext_iff]
  simp only [tone,Fin.val_ofNat]
  omega

theorem tone_add (a : Int) (j : Nat) :
    tone (a+j) = Fin.ofNat 3 ((tone a).val + j) := by
  apply Fin.ext
  simp only [tone,Fin.val_ofNat]
  omega

theorem tone_adj {a b : Int} (h : |a-b| = 1) : tone a ≠ tone b := by
  rw [abs_eq (by decide : (0:Int)≤1)] at h
  intro he
  have he' := tone_iff.mp he
  omega

theorem tone_pick (a : Int) (c : Fin 3) (hne : tone a ≠ c) :
    ∃ d : Int, (d = 2 ∨ d = -2) ∧ tone (a+d) = c ∧
      ∀ b : Int, |a-b| = 1 → tone b ≠ c → |a+d-b| = 1 := by
  have c3 : c.val < 3 := c.isLt
  have hc : a % 3 ≠ (c.val : Int) := by
    intro h
    apply hne
    apply Fin.ext
    simp only [tone, Fin.val_ofNat]; omega
  have prop (d : Int) (hd : d = 2 ∨ d = -2) (h : (a+d)%3 = (c.val : Int)) :
      tone (a+d)=c ∧ ∀ b : Int, |a-b| = 1 → tone b ≠ c → |a+d-b|=1 := by
    have eq : tone (a+d)=c := by apply Fin.ext; simp only [tone,Fin.val_ofNat]; omega
    refine ⟨eq,fun b hb hh => ?_⟩
    rw [← eq, ne_eq,tone_iff] at hh
    rw [abs_eq (by decide : (0:Int) ≤ 1)] at hb ⊢
    omega
  by_cases h : (a+2)%3 = (c.val : Int)
  · exact ⟨2,Or.inl rfl,prop _ (Or.inl rfl) h⟩
  · exact ⟨-2,Or.inr rfl,prop _ (Or.inr rfl) (by omega)⟩

theorem lipstep {a b c : Int} (h : b = a+2 ∨ b = a-2) :
    ((b-c)/2).natAbs ≤ ((a-c)/2).natAbs + 1 := by
  omega

noncomputable def distCount {V : Type} [Fintype V] (A C : V → Int) : Nat :=
  ∑ v, ((C v-A v)/2).natAbs

theorem liftMoves {V : Type} [Fintype V] [DecidableEq V]
    (E : V → V → Prop) (sym : ∀ v w,E v w → E w v)
    (K : V → Prop) (A : V → Int) (f : Nat → V → Fin 3) (t : Nat)
    (pA : ∀ v w, E v w → |A v-A w|=1)
    (ini : ∀ v, f 0 v = tone (A v))
    (ok : ∀ j ≤ t, ∀ v w, E v w → f j v ≠ f j w)
    (fixcol : ∀ j ≤ t, ∀ v, K v → f j v = f 0 v)
    (move : ∀ j < t, ∃ v, f j v ≠ f (j+1) v ∧ ∀ w, w≠v → f j w=f (j+1) w) :
    ∃ C : V → Int, (∀ v, tone (C v) = f t v) ∧
      (∀ v w, E v w → |C v-C w|=1) ∧ (∀ v, K v → C v=A v) ∧
      (∀ v, C v%2=A v%2) ∧ distCount A C ≤ t := by
  classical
  induction t with
  | zero => exact ⟨A,fun v => (ini v).symm,pA,fun _ _ => rfl,fun _ => rfl,by simp [distCount]⟩
  | succ t ih =>
    obtain ⟨C,colC,pC,fixC,parC,costC⟩ := ih
      (fun j hj => ok j (by omega)) (fun j hj => fixcol j (by omega)) (fun j hj => move j (by omega))
    obtain ⟨v,hv,rest⟩ := move t (by omega)
    obtain ⟨d,hd,hc,he⟩ := tone_pick (C v) (f (t+1) v) (by simpa [colC] using hv)
    let C' := Function.update C v (C v+d)
    have same (w) (hw : w≠v) : C' w=C w := Function.update_of_ne hw ..
    have diff : C' v=C v+d := Function.update_self ..
    have adj (w) (hw : E v w) : |C' v-C' w|=1 := by
      have hwv : w ≠ v := by intro h; subst w; have := pC v v hw; simp at this
      rw [diff,same _ hwv]
      exact he _ (pC _ _ hw) (by rw [colC,rest _ hwv]; exact (ok _ (by omega) _ _ hw).symm)
    refine ⟨C',?_,?_,?_,?_,?_⟩
    · intro w
      by_cases h : w=v
      · subst w; simpa [diff] using hc
      · rw [same _ h,colC,rest _ h]
    · intro x y h
      by_cases hx : x=v
      · subst x; exact adj _ h
      by_cases hy : y=v
      · subst y; rw [abs_sub_comm]; exact adj _ (sym _ _ h)
      · rw [same _ hx,same _ hy]; exact pC _ _ h
    · intro w hw
      have h : w ≠ v := by
        intro h; subst w; exact hv ((fixcol _ (by omega) v hw).trans (fixcol _ (by omega) v hw).symm)
      rw [same _ h,fixC _ hw]
    · intro w
      by_cases h : w=v
      · subst w; rw [diff,←parC]; omega
      · rw [same _ h,parC]
    · have hsum : distCount A C' ≤ distCount A C + 1 := by
        unfold distCount
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v),
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)]
        have hh : ∑ w ∈ Finset.univ.erase v, ((C' w-A w)/2).natAbs =
            ∑ w ∈ Finset.univ.erase v, ((C w-A w)/2).natAbs := by
          apply Finset.sum_congr rfl
          intro w hw
          rw [same _ (Finset.mem_erase.mp hw).1]
        rw [hh,diff]
        have ha := lipstep (a:=C v) (b:=C v+d) (c:=A v) (by omega)
        omega
      omega

end PhysicalTest

namespace PhysicalTest
variable {n nh k M : Nat}
abbrev T (n nh k M : Nat) := Sum (Rect n nh) (Sum (Fin (k+1) × Fin M) (Fin 3))
def site (p : Fin (k+1) → Rect n nh) (i : Fin (k+1)) (j : Fin (M+1)) : T n nh k M :=
  Fin.cases (motive := fun _ => T n nh k M) (.inl (p i)) (fun z => .inr (.inl (i,z))) j
def pal (c : Fin 3) : T n nh k M := .inr (.inr c)
def tint (c : Fin 3) (j : Nat) := Fin.ofNat 3 (c.val+j)
def edge (G : SimpleGraph (Rect n nh)) (p : Fin (k+1) → Rect n nh) (x y : T n nh k M) : Prop :=
  (∃ v w, G.Adj v w ∧ x=.inl v ∧ y=.inl w) ∨
  ∃ i, ∃ j : Fin M, (x=site p i j.castSucc ∧ y=site p i j.succ) ∨ (y=site p i j.castSucc ∧ x=site p i j.succ)
theorem edge_symm (G : SimpleGraph (Rect n nh)) (p : Fin (k+1) → Rect n nh) (x y : T n nh k M)
    (h : edge G p x y) : edge G p y x := by
  rcases h with ⟨v,w,g,rfl,rfl⟩ | ⟨i,j,h⟩
  · exact Or.inl ⟨w,v,g.symm,rfl,rfl⟩
  · exact Or.inr ⟨i,j,h.symm⟩

def Good (G : SimpleGraph (Rect n nh)) (p : Fin (k+1) → Rect n nh) (F : Rect n nh → Fin 3) (f : T n nh k M → Fin 3) :=
  (∀ v w, G.Adj v w → f (.inl v) ≠ f (.inl w)) ∧
  (∀ i (j : Fin M), f (site p i j.castSucc) ≠ f (site p i j.succ)) ∧
  (∀ a b : Fin 3, a ≠ b → f (pal a) ≠ f (pal b)) ∧
  ∀ i a, a ≠ tint (F (p i)) M → f (site p i (Fin.last M)) ≠ f (pal a)

def Test (M : Nat) (G : SimpleGraph (Rect n nh)) (p : Fin (k+1) → Rect n nh)
    (F : Rect n nh → Fin 3) (s : Fin (k+1) → Nat) (B : Nat) :=
  ∃ t ≤ B, ∃ f : Nat → T n nh k M → Fin 3,
    (∀ v, f 0 (.inl v) = F v) ∧ (∀ a, f 0 (pal a) = a ∧ f t (pal a)=a) ∧
    (∀ i j, f 0 (site p i j) = tint (F (p i)) j.val ∧
      f t (site p i j) = tint (F (p i)) (j.val+2*(s i-j.val))) ∧
    (∀ l ≤ t, Good G p F (f l)) ∧
    ∀ l<t, ∃ v, f l v≠f (l+1) v ∧ ∀ z,z≠v → f l z=f (l+1) z

theorem palette_fixed {t : Nat} {f : Nat → T n nh k M → Fin 3} {G : SimpleGraph (Rect n nh)}
    {p : Fin (k+1) → Rect n nh} {F : Rect n nh → Fin 3}
    (p0 : ∀ a, f 0 (pal a)=a) (good : ∀ l ≤ t, Good G p F (f l))
    (mv : ∀ l<t, ∃ v, f l v≠f (l+1) v ∧ ∀ z,z≠v → f l z=f (l+1) z) :
    ∀ l ≤ t, (∀ a, f l (pal a)=a) ∧ ∀ i, f l (site p i (Fin.last M))=tint (F (p i)) M := by
  have pin (l : Nat) (hl:l≤t) (h : ∀ a, f l (pal a)=a) (i) :
      f l (site p i (Fin.last M))=tint (F (p i)) M := by
    let c := f l (site p i (Fin.last M))
    by_contra hne
    exact (good _ hl).2.2.2 i c hne (h c).symm
  intro l hl
  induction l with
  | zero => exact ⟨p0,pin _ hl p0⟩
  | succ l ih =>
    obtain ⟨pr,_⟩ := ih (by omega)
    obtain ⟨v,_,rest⟩ := mv l (by omega)
    have pr' (a) : f (l+1) (pal a)=a := by
      by_cases eq : pal a=v
      · let b := f (l+1) (pal a)
        by_contra bad
        have ne : (pal b : T n nh k M) ≠ v := by rw [← eq]; simpa [pal,b] using bad
        have h := (good (l+1) hl).2.2.1 b a bad
        apply h
        rw [←rest _ ne,pr]
      · rw [←rest _ eq,pr]
    exact ⟨pr',pin _ hl pr'⟩

def glue (C : Rect n nh → Int) (g : Fin (k+1) → Nat → Int) : T n nh k M → Int
  | .inl x => C x
  | .inr (.inl (i,j)) => g i (j.val+1)
  | .inr (.inr c) => c.val

theorem glue_site (p : Fin (k+1) → Rect n nh) (C : Rect n nh → Int)
    (g : Fin (k+1) → Nat → Int) (hg : ∀ i,C (p i)=g i 0) (i) (j : Fin (M+1)) :
    glue C g (site p i j) = g i j.val := by
  refine Fin.cases ?_ (fun z => ?_) j
  · exact hg i
  · rfl

theorem glue_proper (G : SimpleGraph (Rect n nh)) (p : Fin (k+1) → Rect n nh) (C : Rect n nh → Int)
    (g : Fin (k+1) → Nat → Int) (hg : ∀ i,C (p i)=g i 0)
    (pg : ∀ v z, G.Adj v z → |C v-C z|=1)
    (pc : ∀ i (j : Fin M), |g i j.val-g i (j.val+1)|=1) :
    ∀ x y : T n nh k M, edge G p x y → |glue C g x-glue C g y|=1 := by
  rintro x y (⟨a,b,h,rfl,rfl⟩ | ⟨i,j,h⟩)
  · exact pg _ _ h
  · rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simpa only [glue_site p C g hg,Fin.val_castSucc,Fin.val_succ] using pc i j
    · rw [abs_sub_comm]; simpa only [glue_site p C g hg,Fin.val_castSucc,Fin.val_succ] using pc i j

def initPath (h : Int) (j : Nat) := h + j
def endPath (h : Int) (s j : Nat) : Int := h + j + 2*(↑(s-j) : Int)

theorem end_unit (h : Int) (s j : Nat) : |endPath h s j - endPath h s (j+1)|=1 := by
  unfold endPath; rw [abs_eq (by decide : (0:Int)≤1)]; omega

theorem end_tint (h : Int) (s j : Nat) : tone (endPath h s j) = tint (tone h) (j+2*(s-j)) := by
  unfold endPath tint; rw [← tone_add]; congr 1; omega

theorem along_from_tip {m : Nat} (A B : Fin (m+1) → Int)
    (hA : ∀ j : Fin m, |A j.castSucc - A j.succ|=1)
    (hB : ∀ j : Fin m, |B j.castSucc - B j.succ|=1)
    (hc : ∀ j, tone (A j)=tone (B j))
    (he : A (Fin.last m)=B (Fin.last m)) : ∀ j,A j=B j := by
  intro j
  induction j using Fin.reverseInduction with
  | last => exact he
  | cast i ih =>
    have ha := hA i
    have hb := hB i
    have hh := tone_iff.mp (hc i.castSucc)
    rw [abs_eq (by decide : (0:Int)≤1)] at ha hb
    omega

end PhysicalTest

namespace PhysicalTest
variable {n nh k M : Nat}

theorem triSum (M s : Nat) (hs : s ≤ M) :
    (∑ j : Fin M, (s - (j.val+1))) = s*(s-1)/2 := by
  induction M generalizing s with
  | zero =>
    have h : s=0 := by omega
    subst s
    simp
  | succ M ih =>
    rw [Fin.sum_univ_succ]
    cases s with
    | zero => simp
    | succ s =>
      have h := ih s (by omega)
      simp only [Fin.val_zero, Fin.val_succ, Nat.zero_add, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      rw [h]
      cases s with
      | zero => rfl
      | succ s => simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]; ring_nf; omega

def tailCost (s : Fin (k+1) → Nat) : Nat := ∑ i, s i*(s i-1)/2

theorem cost_decomp (C : T n nh k M → Int) (H : Rect n nh → Int) (p : Fin (k+1) → Rect n nh)
    (s : Fin (k+1) → Nat) (hs : ∀ i,s i≤M)
    (hp : ∀ c,C (pal c)=↑c.val)
    (ht : ∀ i (j : Fin M), C (.inr (.inl (i,j)))=endPath (H (p i)) (s i) (j.val+1)) :
    distCount (glue H (fun i => initPath (H (p i)))) C =
      (∑ v, ((C (.inl v)-H v)/2).natAbs) + tailCost s := by
  unfold distCount
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp_rw [Fintype.sum_prod_type]
  have HP : (∑ c : Fin 3, ((C (.inr (.inr c)) - glue (M:=M) H (fun i => initPath (H (p i))) (.inr (.inr c)))/2).natAbs) = 0 := by
    apply Finset.sum_eq_zero
    intro c _
    change ((C (pal c) - c.val)/2).natAbs = 0
    rw [hp]; simp
  simp only [HP, add_zero]
  congr 1
  unfold tailCost
  apply Finset.sum_congr rfl
  intro i _
  rw [← triSum M (s i) (hs i)]
  apply Finset.sum_congr rfl
  intro j _
  rw [ht]
  change ((endPath (H (p i)) (s i) (j.val+1) - initPath (H (p i)) (j.val+1))/2).natAbs = _
  simp only [endPath,initPath]
  omega

theorem testNec {G : SimpleGraph (Rect n nh)} (p : Fin (k+1) → Rect n nh) {H : Rect n nh → Int}
    (pH : ∀ v z,G.Adj v z → |H v - H z| = 1)
    (s : Fin (k+1) → Nat) (hs : ∀ i,s i≤M) (B : Nat)
    (hex : Test M G p (fun v => tone (H v)) s B) :
    ∃ C : Rect n nh → Int, (∀ v z,G.Adj v z → |C v-C z|=1) ∧
      (∀ i,C (p i)=H (p i)+2*(s i : Int)) ∧ (∀ v,C v%2=H v%2) ∧
      (∑ v, ((C v-H v)/2).natAbs) + tailCost s ≤ B := by
  classical
  obtain ⟨t,ht,f,init,p0,ps,good,mv⟩ := hex
  let A : T n nh k M → Int := glue H (fun i => initPath (H (p i)))
  have atSite (i) (j : Fin (M+1)) : A (site p i j)=initPath (H (p i)) j.val :=
    glue_site _ _ _ (by simp [initPath]) _ _
  have pA : ∀ v z, edge G p v z → |A v - A z|=1 := by
    apply glue_proper G p _ _ (by simp [initPath]) pH
    intro i j; simp [initPath]
  have ini : ∀ v, f 0 v = tone (A v) := by
    rintro (v | (⟨i,j⟩ | c))
    · exact init v
    · have h := (ps i j.succ).1
      change f 0 (site p i j.succ) = _
      rw [h]; exact (tone_add _ _).symm
    · change f 0 (pal c)= tone (c.val : Int)
      rw [(p0 c).1]; apply Fin.ext; simp only [tone,Fin.val_ofNat]; omega
  have pfix := palette_fixed (fun a => (p0 a).1) good mv
  let K : T n nh k M → Prop := fun x => (∃ c, x=pal c) ∨ (∃ i,x=site p i (Fin.last M))
  obtain ⟨C,hcol,hp,hfix,hpar,hcost⟩ := liftMoves (edge G p) (edge_symm G p) K A f t pA ini
    (by
      intro l hl v z h; rcases h with ⟨_,_,h,rfl,rfl⟩ | ⟨i,j,h⟩
      · exact (good _ hl).1 _ _ h
      · rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact (good _ hl).2.1 _ _
        · exact ((good _ hl).2.1 _ _).symm)
    (by
      intro l hl x hx; rcases hx with ⟨c,rfl⟩ | ⟨i,rfl⟩
      · rw [(pfix _ hl).1, (p0 c).1]
      · rw [(pfix _ hl).2, (pfix 0 (by omega)).2]) mv
  have endEq (i) (j : Fin (M+1)) :
      C (site p i j) = endPath (H (p i)) (s i) j.val := by
    apply along_from_tip (fun j => C (site p i j)) (fun j => endPath (H (p i)) (s i) j.val)
    · intro l; exact hp _ _ (Or.inr ⟨i,l,Or.inl ⟨rfl,rfl⟩⟩)
    · intro l; exact end_unit ..
    · intro l; rw [hcol,(ps i l).2,end_tint]
    · rw [hfix _ (Or.inr ⟨_,rfl⟩),atSite]
      simp [initPath,endPath,Nat.sub_eq_zero_of_le (hs i)]
  refine ⟨fun x => C (.inl x),fun x y h => hp _ _ (Or.inl ⟨x,y,h,rfl,rfl⟩),?_,
    fun x => hpar (.inl x),?_⟩
  · intro i; simpa only [site,Fin.cases_zero,endPath,Fin.val_zero,Nat.cast_zero,Int.add_zero,Nat.sub_zero] using endEq i 0
  · have eq := cost_decomp C H p s hs (fun c => hfix _ (Or.inl ⟨_,rfl⟩))
      (fun i j => endEq i j.succ)
    exact (eq ▸ hcost).trans ht

end PhysicalTest

namespace PhysicalTest
variable {n nh k M : Nat}

theorem testSuff {G : SimpleGraph (Rect n nh)} (p : Fin (k+1) → Rect n nh) {H C : Rect n nh → Int}
    (pH : ∀ v z,G.Adj v z → |H v - H z| = 1)
    (s : Fin (k+1) → Nat) (hs : ∀ i,s i≤M) (B : Nat)
    (pC : ∀ v z,G.Adj v z → |C v - C z| = 1) (he : ∀ i,C (p i)=H (p i)+2*(s i : Int))
    (hpar : ∀ v,C v%2=H v%2) (hup : ∀ v,H v≤C v)
    (hB : (∑ v, ((C v-H v)/2).natAbs) + tailCost s ≤ B) :
    Test M G p (fun v => tone (H v)) s B := by
  classical
  let A : T n nh k M → Int := glue H (fun i => initPath (H (p i)))
  let D : T n nh k M → Int := glue C (fun i => endPath (H (p i)) (s i))
  have a0 : ∀ i,H (p i) = initPath (H (p i)) 0 := by simp [initPath]
  have d0 : ∀ i,C (p i) = endPath (H (p i)) (s i) 0 := by simpa [endPath] using he
  have aSite (i) (j : Fin (M+1)) : A (site p i j)=initPath (H (p i)) j.val := glue_site _ _ _ a0 _ _
  have dSite (i) (j : Fin (M+1)) : D (site p i j)=endPath (H (p i)) (s i) j.val := glue_site _ _ _ d0 _ _
  have pa : PositiveHeight.proper (edge G p) A :=
    glue_proper _ _ _ _ a0 pH (by intro i j; simp [initPath])
  have pd : PositiveHeight.proper (edge G p) D :=
    glue_proper _ _ _ _ d0 pC (fun _ _ => end_unit ..)
  have ad (v) : A v ≤ D v := by
    rcases v with (v | (⟨i,j⟩ | c))
    · exact hup v
    · change initPath _ _ ≤ endPath _ _ _
      simp [initPath,endPath]
    · exact le_rfl
  obtain ⟨g,g0,gt,gp,mv⟩ := PositiveHeight.reach (edge G p) (edge_symm G p) D pd A pa ad
    (by rintro (v | (⟨i,j⟩ | c)); exact (hpar _).symm
        · change (initPath _ _)%2=(endPath _ _ _)%2; simp [initPath,endPath]
        · rfl)
  let t := PositiveHeight.count A D
  have tEq : t = distCount A D := by
    apply Finset.sum_congr rfl
    intro z _
    have := ad z
    change ((D z-A z)/2).toNat=((D z-A z)/2).natAbs
    omega
  have tB : t ≤ B := by
    rw [tEq, cost_decomp D H p s hs (fun _=>rfl) (fun _ _ =>rfl)]
    exact hB
  have pin (l) (v) (h : A v=D v) : g l v=A v :=
    le_antisymm (by rw [h]; exact ((gp l).2 v).2) ((gp l).2 v).1
  have palTint (c : Fin 3) : tone (c.val : Int)=c := by
    apply Fin.ext; simp only [tone,Fin.val_ofNat]; omega
  have colPal (l) (c : Fin 3) : tone (g l (pal c))=c := by rw [pin _ _ rfl]; exact palTint c
  refine ⟨t,tB,fun l z => tone (g l z),?_,?_,?_,?_,?_⟩
  · intro v; change tone (g 0 (.inl v))=tone (H v); rw [g0]; rfl
  · intro c; exact ⟨colPal _ _, colPal _ _⟩
  · intro i j
    change tone (g 0 _)=_ ∧ tone (g (PositiveHeight.count A D) _)=_
    rw [g0,gt,aSite,dSite]
    exact ⟨tone_add _ _,end_tint ..⟩
  · intro l hl
    refine ⟨fun v z e => tone_adj ((gp l).1 _ _ (Or.inl ⟨_,_,e,rfl,rfl⟩)),
      fun i j => tone_adj ((gp l).1 _ _ (Or.inr ⟨i,j,Or.inl ⟨rfl,rfl⟩⟩)),?_,?_⟩
    · intro c d h; simpa only [colPal] using h
    · intro i a ha
      have tip : A (site p i (Fin.last M))=D (site p i (Fin.last M)) := by
        rw [aSite,dSite]; simp [initPath,endPath,Nat.sub_eq_zero_of_le (hs i)]
      change tone (g l (site p i (Fin.last M))) ≠ tone (g l (pal a))
      rw [colPal,pin _ _ tip,aSite]
      exact fun e => ha ((tone_add _ _).symm.trans e).symm
  · intro l hl
    obtain ⟨v,hv,rest⟩ := mv l hl
    refine ⟨v,?_,fun z hz => congrArg tone (rest _ hz).symm⟩
    change tone (g l v)≠ tone (g (l+1) v)
    rw [hv,ne_eq,tone_iff]; omega

end PhysicalTest

namespace King631

variable {n nh k : Nat}
abbrev V (n nh : Nat) := Rect n nh
abbrev P (k : Nat) := Fin (k+1)
def zdist (G : SimpleGraph (V n nh)) (x y : V n nh) : Int := G.dist x y
def Height (G : SimpleGraph (V n nh)) (p : P k → V n nh) (H : V n nh → Int) :=
  H (p 0) = 0 ∧ ∀ v w, G.Adj v w → |H v-H w|=1
def gap (G : SimpleGraph (V n nh)) (p : P k → V n nh) (x : V n nh) (i : P k) :=
  zdist G (p i) x - zdist G (p 0) x
def Chain (G : SimpleGraph (V n nh)) (p : P k → V n nh) :=
  ∀ u v, (∀ i, gap G p u i = gap G p v i) →
    Nat.dist (G.dist (p 0) u) (G.dist (p 0) v) = G.dist u v
def slack (G : SimpleGraph (V n nh)) (p : P k → V n nh) (H : V n nh → Int) (x : V n nh) (i : P k) :=
  zdist G (p i) x + H x - H (p i)
def Match (G : SimpleGraph (V n nh)) (p : P k → V n nh) (H J : V n nh → Int) :=
  ∃ σ : Equiv.Perm (V n nh), ∀ x i, slack G p H x i = slack G p J (σ x) i

theorem walk_bounds {G : SimpleGraph (V n nh)} {p : P k → V n nh} {H : V n nh → Int}
    (h : Height G p H) {x y : V n nh} (w : G.Walk x y) :
    -(w.length:Int) ≤ H x-H y ∧ H x-H y ≤ w.length ∧
      (H x-H y) % 2 = (w.length:Int) % 2 := by
  induction w with
  | nil => simp
  | @cons x y z hxy w ih =>
    have a := h.2 _ _ hxy
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    rcases le_total (H x-H y) 0 with hn|hn
    · rw [abs_of_nonpos hn] at a; omega
    · rw [abs_of_nonneg hn] at a; omega

theorem dist_bounds {G : SimpleGraph (V n nh)} {p : P k → V n nh} {H : V n nh → Int}
    (conn : G.Connected) (h : Height G p H) (x y : V n nh) :
    -zdist G x y ≤ H x-H y ∧ H x-H y ≤ zdist G x y ∧
      (H x-H y) % 2 = (zdist G x y) % 2 := by
  obtain ⟨w,hw⟩ := conn.exists_walk_length_eq_dist x y
  simpa only [zdist,hw] using walk_bounds h w

theorem mono_fiber {G : SimpleGraph (V n nh)} {p : P k → V n nh} {H : V n nh → Int}
    (conn : G.Connected) (hc : Chain G p) (h : Height G p H) (x y : V n nh)
    (he : ∀ i, gap G p x i = gap G p y i)
    (hr : zdist G (p 0) x ≤ zdist G (p 0) y) :
    zdist G (p 0) x+H x ≤ zdist G (p 0) y+H y := by
  have hg := hc x y he
  have hb := (dist_bounds conn h x y).2.1
  unfold zdist at *
  simp only [Nat.dist] at hg
  omega

theorem chain_le {G : SimpleGraph (V n nh)} {p : P k → V n nh} {H J : V n nh → Int}
    (conn : G.Connected) (hc : Chain G p) (h : Height G p H) (hj : Height G p J)
    (ports : ∀ i, H (p i)=J (p i)) (mt : Match G p H J) : ∀ v, J v ≤ H v := by
  classical
  obtain ⟨σ,hσ⟩ := mt
  have base (x : V n nh) : zdist G (p 0) x+H x = zdist G (p 0) (σ x)+J (σ x) := by
    have hi := hσ x 0; simp only [slack,ports] at hi; omega
  have sig (x : V n nh) (i : P k) : gap G p x i = gap G p (σ x) i := by
    have hi := hσ x i; have h0 := base x; unfold slack gap at *; rw [ports] at hi; omega
  intro v
  by_contra hh
  let S := Finset.univ.filter (fun x => (∀ i, gap G p x i = gap G p v i) ∧ zdist G (p 0) x ≤ zdist G (p 0) v)
  have hv : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ => rfl,le_rfl⟩
  have hmap (x : V n nh) (hx : x ∈ S) : σ x ∈ S.erase v := by
    obtain ⟨he,hr⟩ := (Finset.mem_filter.mp hx).2
    have hse : ∀ i, gap G p (σ x) i = gap G p v i := fun i => (sig x i).symm.trans (he i)
    have hlt : zdist G (p 0) (σ x) < zdist G (p 0) v := by
      by_contra hge
      have hH := mono_fiber conn hc h x v he hr
      have hJ := mono_fiber conn hc hj v (σ x) (fun i => (hse i).symm) (by omega)
      have e := base x
      omega
    exact Finset.mem_erase.mpr ⟨fun e => (lt_irrefl _ <| e ▸ hlt),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hse,hlt.le⟩⟩
  have hs : S.card ≤ (S.erase v).card := Finset.card_le_card_of_injOn σ hmap (fun _ _ _ _ heq => σ.injective heq)
  have hlt := Finset.card_erase_lt_of_mem hv
  omega

theorem chain_unique {G : SimpleGraph (V n nh)} {p : P k → V n nh} {H J : V n nh → Int}
    (conn : G.Connected) (hc : Chain G p) (h : Height G p H) (hj : Height G p J)
    (ports : ∀ i, H (p i)=J (p i)) (mt : Match G p H J) : H=J := by
  have b := chain_le conn hc h hj ports mt
  have rev : Match G p J H := by
    obtain ⟨σ,e⟩ := mt
    exact ⟨σ.symm,fun x i => by simpa using (e (σ.symm x) i).symm⟩
  exact funext fun x => le_antisymm (chain_le conn hc hj h (fun i => (ports i).symm) rev x) (b x)

theorem sideHeight {G : SimpleGraph (V n nh)} (p : P k → V n nh)
    (s : V n nh → Bool) (hs : ∀ v w, G.Adj v w → s v ≠ s w) :
    Height G p (fun x => if s x = s (p 0) then 0 else 1) := by
  refine ⟨by simp, ?_⟩
  intro u v ha
  have hx := hs u v ha
  cases e : s (p 0) <;> cases f : s u <;> cases g : s v <;> simp_all

theorem ztri {G : SimpleGraph (V n nh)} (conn : G.Connected) (u v w : V n nh) :
    zdist G u w ≤ zdist G u v + zdist G v w := by
  unfold zdist
  exact_mod_cast (conn.dist_triangle (u:=u) (v:=v) (w:=w))

theorem zsym (G : SimpleGraph (V n nh)) (u v : V n nh) : zdist G u v = zdist G v u := by
  unfold zdist; rw [G.dist_comm]

theorem zzero (G : SimpleGraph (V n nh)) (u : V n nh) : zdist G u u = 0 := by simp [zdist]

theorem zadj {G : SimpleGraph (V n nh)} {u v : V n nh} (h : G.Adj u v) : zdist G u v = 1 := by
  unfold zdist; rw [SimpleGraph.dist_eq_one_iff_adj.mpr h]; rfl

def well (G : SimpleGraph (V n nh)) (p : P k → V n nh) (u v x : V n nh) :=
  min (zdist G u x - zdist G (p 0) u) (zdist G v x - zdist G (p 0) v)

theorem well_at_root (G : SimpleGraph (V n nh)) (p : P k → V n nh) (u v : V n nh) :
    well G p u v (p 0) = 0 := by
  simp only [well, zsym G u (p 0), zsym G v (p 0), sub_self, min_self]

theorem well_height {G : SimpleGraph (V n nh)} (p : P k → V n nh) (conn : G.Connected)
    {Q : V n nh → Int} (hq : Height G p Q) (u v : V n nh) : Height G p (well G p u v) := by
  refine ⟨well_at_root _ _ _ _, ?_⟩
  intro x y hxy
  have p1 (a x : V n nh) : (zdist G a x - zdist G (p 0) a)%2 = (Q x - Q (p 0))%2 := by
    have h1 := (dist_bounds conn hq a x).2.2
    have h2 := (dist_bounds conn hq (p 0) a).2.2
    omega
  have pk (x : V n nh) : well G p u v x % 2 = (Q x-Q (p 0))%2 := by
    unfold well; rw [min_def]; split <;> exact p1 _ _
  have pp := pk x
  have pq := pk y
  have pr := hq.2 _ _ hxy
  have hxy1 := zadj hxy
  have hyx1 := zadj hxy.symm
  have hxlo (z : V n nh) := ztri conn z y x
  have hxhi (z : V n nh) := ztri conn z x y
  have u1 := hxlo u; have u2 := hxhi u
  have v1 := hxlo v; have v2 := hxhi v
  have hw : -(1:Int) ≤ well G p u v x - well G p u v y ∧
      well G p u v x - well G p u v y ≤ 1 := by
    unfold well; omega
  rw [abs_eq (by decide : (0:Int) ≤ 1)] at pr ⊢
  omega

def raised (Q : V n nh → Int) (u x : V n nh) := if x=u then Q x+2 else Q x

theorem raise_min {G : SimpleGraph (V n nh)} {p : P k → V n nh} {Q : V n nh → Int}
    (hq : Height G p Q) {u : V n nh} (hu : u ≠ p 0)
    (hloc : ∀ x, G.Adj u x → Q x = Q u+1) : Height G p (raised Q u) := by
  refine ⟨by simp [raised, Ne.symm hu, hq.1], ?_⟩
  intro x y hxy
  by_cases hx : x=u
  · subst x
    have hy := hxy.ne
    have hz := hloc y hxy
    simp [raised,Ne.symm hy,hz]
  by_cases hy : y=u
  · subst y
    have hz := hloc x hxy.symm
    simp [raised,hx,hz]
  simpa [raised,hx,hy] using hq.2 x y hxy

theorem nonchain {G : SimpleGraph (V n nh)} {p : P k → V n nh} (conn : G.Connected)
    (bip : ∃ s : V n nh → Bool, ∀ v w, G.Adj v w → s v ≠ s w) (hc : ¬ Chain G p) :
    ∃ H J, Height G p H ∧ Height G p J ∧ (∀ i, H (p i)=J (p i)) ∧ Match G p H J ∧
      ∃ u v : V n nh, u ≠ v ∧ H u=J u+2 ∧ J v=H v+2 ∧
        ∀ x, x ≠ u → x ≠ v → H x=J x := by
  classical
  unfold Chain at hc
  push Not at hc
  obtain ⟨u,v,sg,hne⟩ := hc
  obtain ⟨s,hs⟩ := bip
  let Q (x : V n nh) : Int := if s x = s (p 0) then 0 else 1
  have hq : Height G p Q := sideHeight p s hs
  have uv : u ≠ v := by rintro rfl; simp at hne
  have duv := zsym G u v
  have lt1 : zdist G (p 0) u - zdist G (p 0) v + 2 ≤ zdist G u v ∧
             zdist G (p 0) v - zdist G (p 0) u + 2 ≤ zdist G u v := by
    have t1 := ztri conn (p 0) v u
    have t2 := ztri conn (p 0) u v
    have e1 := (dist_bounds conn hq (p 0) u).2.2
    have e2 := (dist_bounds conn hq (p 0) v).2.2
    have e3 := (dist_bounds conn hq u v).2.2
    unfold zdist at *
    simp only [Nat.dist] at hne
    omega
  have npu (i : P k) : p i ≠ u := by
    intro e; have eq := sg i; unfold gap at eq
    rw [e,zzero] at eq; omega
  have npv (i : P k) : p i ≠ v := by
    intro e; have eq := sg i; unfold gap at eq
    rw [e,zzero] at eq; omega
  let K := well G p u v
  have Ku : K u = -zdist G (p 0) u := by dsimp [K,well]; rw [zzero]; omega
  have Kv : K v = -zdist G (p 0) v := by dsimp [K,well]; rw [zzero]; omega
  have Lu (x : V n nh) (h : G.Adj u x) : K x = K u+1 := by
    have ha := zadj h; have he := zadj h.symm
    have tr := ztri conn v x u
    rw [Ku]; dsimp [K,well]; omega
  have Lv (x : V n nh) (h : G.Adj v x) : K x = K v+1 := by
    have ha := zadj h; have he := zadj h.symm
    have tr := ztri conn u x v
    rw [Kv]; dsimp [K,well]; omega
  have hk : Height G p K := well_height p conn hq u v
  refine ⟨raised K u,raised K v,raise_min hk (Ne.symm (npu 0)) Lu,
    raise_min hk (Ne.symm (npv 0)) Lv, ?_, ?_, u,v, uv, ?_, ?_, ?_⟩
  · intro i; simp [raised,npu i,npv i]
  · refine ⟨Equiv.swap u v, ?_⟩
    intro x i
    have e := sg i
    unfold gap at e
    by_cases hx : x=u
    · subst x
      simp only [slack,raised,Equiv.swap_apply_left,ite_true,eq_self,if_neg (npu i),if_neg (npv i),Ku,Kv]
      omega
    by_cases hy : x=v
    · subst x
      simp only [slack,raised,Equiv.swap_apply_right,if_neg uv,if_neg (Ne.symm uv),
        if_neg (npu i),if_neg (npv i),Ku,Kv]
      omega
    simp only [slack,Equiv.swap_apply_of_ne_of_ne hx hy,raised,if_neg hx,if_neg hy,if_neg (npu i),if_neg (npv i)]
  · simp [raised,uv]
  · simp [raised,Ne.symm uv]
  · intro x hx hy; simp [raised,hx,hy]
end King631

namespace KingProbeN

variable {n nh k : Nat}
abbrev V (n nh : Nat) := Rect n nh
abbrev P (k : Nat) := Fin (k+1)
abbrev Bank (n nh k : Nat) := P k → V n nh → Nat

def fit (p : P k → V n nh) (A : Bank n nh k) (s : P k → Nat) :=
  ∀ i j, s i ≤ s j + A i (p j)
def height (A : Bank n nh k) (s : P k → Nat) (x : V n nh) :=
  Finset.univ.sup (fun i => s i - A i x)
def camp (A : Bank n nh k) (s : P k → Nat) := ∑ x, height A s x
def tails (s : P k → Nat) := ∑ i, s i*(s i-1)/2
def pays (p : P k → V n nh) (A : Bank n nh k) (s : P k → Nat) (B : Nat) :=
  fit p A s ∧ camp A s + tails s ≤ B
def capacity (n nh k M : Nat) := ((n+2)*(nh+1))*M+(k+1)*(M*(M-1)/2)
def Obs (p : P k → V n nh) (A D : Bank n nh k) (M : Nat) :=
  ∀ s, (∀ i, s i ≤ M) → ∀ B ≤ capacity n nh k M, (pays p A s B ↔ pays p D s B)
def Ax (p : P k → V n nh) (A : Bank n nh k) (M : Nat) :=
  (∀ i, A i (p i)=0) ∧ (∀ i j v, A i v ≤ A i (p j)+A j v) ∧ (∀ i v, A i v < M)

theorem fullBound (A : Bank n nh k) {s : P k → Nat} {M : Nat} (hs : ∀ i, s i ≤ M) :
    camp A s + tails s ≤ capacity n nh k M := by
  have h1 : camp A s ≤ ∑ _x : V n nh, M :=
    Finset.sum_le_sum fun x _ => Finset.sup_le (fun i _ => by have := hs i; omega)
  have h2 : tails s ≤ ∑ _i : P k, M*(M-1)/2 := Finset.sum_le_sum fun i _ => by
    exact Nat.div_le_div_right (Nat.mul_le_mul (hs i) (Nat.sub_le_sub_right (hs i) 1))
  simpa only [capacity, Finset.sum_const, Finset.card_univ, word_card,Fintype.card_fin, smul_eq_mul]
    using Nat.add_le_add h1 h2

theorem fit_same (p : P k → V n nh) {A D : Bank n nh k} {M : Nat} (ho : Obs p A D M)
    (s : P k → Nat) (hs : ∀ i, s i ≤ M) : fit p A s ↔ fit p D s := by
  simpa only [pays, fullBound A hs,fullBound D hs,and_true] using ho s hs _ le_rfl

theorem port_same (p : P k → V n nh) {A D : Bank n nh k} {M : Nat} (ha : Ax p A M)
    (hd : Ax p D M) (ho : Obs p A D M) : ∀ i j, A i (p j) = D i (p j) := by
  have one (A D : Bank n nh k) (ha : Ax p A M) (he : ∀ s : P k → Nat, (∀ i, s i ≤ M) →
      fit p A s → fit p D s) (i j : P k) : A i (p j) ≤ D i (p j) := by
    let s := fun t => A t (p j)
    have hf : fit p A s := by
      intro i j'; have h := ha.2.1 i j' (p j); dsimp [s]; omega
    have hg := he s (fun i => (ha.2.2 i _).le) hf i j
    simpa [s,ha.1 j] using hg
  intro i j
  exact Nat.le_antisymm (one A D ha (fun s hs => (fit_same p ho s hs).mp) i j)
    (one D A hd (fun s hs => (fit_same p ho s hs).mpr) i j)

theorem camp_same_fit (p : P k → V n nh) {A D : Bank n nh k} {M : Nat} (ho : Obs p A D M)
    (s : P k → Nat) (hs : ∀ i, s i ≤ M) (hf : fit p A s) :
    camp A s = camp D s := by
  have hg := (fit_same p ho s hs).mp hf
  have h1 := ((ho s hs _ (fullBound A hs)).mp ⟨hf,le_rfl⟩).2
  have h2 := ((ho s hs _ (fullBound D hs)).mpr ⟨hg,le_rfl⟩).2
  omega

def hull (p : P k → V n nh) (A : Bank n nh k) (s : P k → Nat) (i : P k) :=
  height A s (p i)

theorem height_le (A : Bank n nh k) (s : P k → Nat) (x : V n nh) (t : Nat) :
    height A s x ≤ t ↔ ∀ i, s i ≤ t+A i x := by
  simp only [height,Finset.sup_le_iff,Finset.mem_univ,true_implies]
  exact forall_congr' fun i => by omega

theorem sh_le_height (A : Bank n nh k) (s : P k → Nat) (x : V n nh) (i : P k) :
    s i ≤ height A s x + A i x := (height_le A s x _).mp le_rfl i

theorem hull_spec {p : P k → V n nh} {A : Bank n nh k} {M : Nat} (ha : Ax p A M)
    (s : P k → Nat) (hs : ∀ i, s i ≤ M) :
    (∀ i, hull p A s i ≤ M) ∧ fit p A (hull p A s) ∧
    (∀ x, height A (hull p A s) x = height A s x) := by
  refine ⟨fun i => (height_le _ _ _ _).mpr fun j => by have := hs j; omega,?_,?_⟩
  · intro i j
    apply (height_le _ _ _ _).mpr
    intro l
    have e := ha.2.1 l i (p j)
    have f := sh_le_height A s (p j) l
    dsimp [hull] at *

    have g := ha.2.1 l i (p j)
    omega
  · intro x
    apply Nat.le_antisymm
    · apply (height_le _ _ _ _).mpr
      intro i
      apply (height_le _ _ _ _).mpr
      intro j
      have g := ha.2.1 j i x
      have h := sh_le_height A s x j
      omega
    · apply (height_le _ _ _ _).mpr
      intro i
      have hi : s i ≤ hull p A s i := by simpa [hull,ha.1 i] using sh_le_height A s (p i) i
      have h := sh_le_height A (hull p A s) x i
      omega

theorem camp_same {p : P k → V n nh} {A D : Bank n nh k} {M : Nat} (ha : Ax p A M)
    (hd : Ax p D M) (ho : Obs p A D M) (s : P k → Nat) (hs : ∀ i, s i ≤ M) :
    camp A s = camp D s := by
  have hp := port_same p ha hd ho
  have hul : hull p A s = hull p D s := by
    funext i
    simp only [hull,height,hp]
  obtain ⟨hs',hf,he⟩ := hull_spec ha s hs
  obtain ⟨_,_,hd'⟩ := hull_spec hd s hs
  have h1 : camp A (hull p A s) = camp A s := Finset.sum_congr rfl (fun x _ => he x)
  have h2 : camp D (hull p D s) = camp D s := Finset.sum_congr rfl (fun x _ => hd' x)
  have eq := camp_same_fit p ho (hull p A s) hs' hf
  rw [h1,hul,h2] at eq
  exact eq

def cell (A : Bank n nh k) (I : Finset (P k)) (s : P k → Nat) (x : V n nh) : Prop :=
  (∀ i, s i ≤ A i x) ∧ ∀ i ∈ I, s i = A i x
noncomputable def num (A : Bank n nh k) (I : Finset (P k)) (s : P k → Nat) : Nat := by
  classical exact ∑ x, if cell A I s x then 1 else 0

theorem tail_identity (A : Bank n nh k) (s : P k → Nat) :
    camp A s + num A ∅ s = camp A (fun i => s i-1) + ((n+2)*(nh+1)) := by
  classical
  let t (i : P k) := s i-1
  have point (x : V n nh) : height A s x+(if cell A ∅ s x then 1 else 0) = height A t x+1 := by
    by_cases he : cell A ∅ s x
    · have hs : height A s x ≤ 0 := (height_le _ _ _ _).mpr (by simpa using he.1)
      have ht : height A t x ≤ 0 := (height_le _ _ _ _).mpr fun i => by
        have := he.1 i; dsimp [t]; omega
      simp [he]; omega
    · have hp : 0 < height A s x := by
        by_contra hn
        have hh := (height_le A s x 0).mp (by omega)
        exact he ⟨by simpa using hh,by simp⟩
      have h1 : height A t x ≤ height A s x-1 := (height_le _ _ _ _).mpr fun i => by
        have := sh_le_height A s x i; dsimp [t]; omega
      have h2 : height A s x ≤ height A t x+1 := (height_le _ _ _ _).mpr fun i => by
        have := sh_le_height A t x i; dsimp [t] at *; omega
      simp [he]; omega
  have ht := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => point x)
  simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,word_card,Fintype.card_fin,
     smul_eq_mul,mul_one, camp, num,t] using ht

theorem tail_same {p : P k → V n nh} {A D : Bank n nh k} {M : Nat} (ha : Ax p A M)
    (hd : Ax p D M) (ho : Obs p A D M) (s : P k → Nat) : num A ∅ s = num D ∅ s := by
  classical
  by_cases hs : ∀ i, s i ≤ M
  · have h1 := camp_same ha hd ho s hs
    have h2 := camp_same ha hd ho (fun i => s i-1) (fun i => by have := hs i; omega)
    have h3 := tail_identity A s
    have h4 := tail_identity D s
    omega
  · push Not at hs
    obtain ⟨i,hi⟩ := hs
    have zero (A : Bank n nh k) (h : Ax p A M) : num A ∅ s = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      have hx : ¬cell A ∅ s x := by intro hx; have h1 := hx.1 i; have h2 := h.2.2 i x; omega
      simp [hx]
    rw [zero A ha,zero D hd]

theorem split_num (A : Bank n nh k) (I : Finset (P k)) (i : P k) (hi : i ∉ I) (s : P k → Nat) :
    num A (insert i I) s + num A I (fun j => if j=i then s j + 1 else s j) = num A I s := by
  classical
  let t (j : P k) := if j=i then s j+1 else s j
  have point (x : V n nh) :
      (if cell A (insert i I) s x then 1 else 0)+(if cell A I t x then 1 else 0) =
        (if cell A I s x then (1:Nat) else 0) := by
    have hi1 : cell A (insert i I) s x ↔ cell A I s x ∧ s i=A i x := by
      simp only [cell,Finset.forall_mem_insert]; tauto
    have hi2 : cell A I t x ↔ cell A I s x ∧ s i<A i x := by
      constructor
      · rintro ⟨hl,he⟩
        have h0 := hl i
        have h1 : s i < A i x := by simpa [t,Nat.succ_le_iff] using h0
        refine ⟨⟨?_,?_⟩,h1⟩
        · intro j; by_cases e : j=i
          · subst j; omega
          · simpa [t,e] using hl j
        · intro j hj; have e : j ≠ i := fun eq => hi (eq ▸ hj)
          simpa [t,e] using he j hj
      · rintro ⟨⟨hl,he⟩,hI⟩
        constructor
        · intro j; by_cases e : j=i
          · subst j; simpa [t] using (Nat.succ_le_iff.mpr hI)
          · simpa [t,e] using hl j
        · intro j hj; have e : j ≠ i := fun eq => hi (eq ▸ hj)
          simpa [t,e] using he j hj
    simp only [hi1,hi2]
    by_cases hbase : cell A I s x
    · have hx := hbase.1 i
      rcases eq_or_lt_of_le hx with eq|lt
      · simp [hbase,eq]
      · simp [hbase,lt, lt.ne]
    · simp [hbase]
  have ht := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => point x)
  simpa only [num,Finset.sum_add_distrib,t] using ht

theorem num_same {p : P k → V n nh} {A D : Bank n nh k} {M : Nat} (ha : Ax p A M)
    (hd : Ax p D M) (ho : Obs p A D M) (I : Finset (P k)) :
    ∀ s : P k → Nat, num A I s = num D I s := by
  classical
  induction I using Finset.induction_on with
  | empty => exact tail_same ha hd ho
  | @insert i I hi ih =>
    intro s
    have a := split_num A I i hi s
    have b := split_num D I i hi s
    have c := ih s
    have d := ih (fun j => if j=i then s j + 1 else s j)
    omega

theorem fiber_num (A : Bank n nh k) (s : P k → Nat) :
    num A Finset.univ s = Fintype.card { x : V n nh // (fun i => A i x) = s } := by
  classical
  unfold num
  rw [Fintype.card_subtype,Finset.sum_boole]
  apply congrArg Finset.card
  ext x
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,cell, true_implies,funext_iff]
  constructor
  · exact fun h i => (h.2 i).symm
  · exact fun h => ⟨fun i => (h i).symm.le,fun i => (h i).symm⟩

theorem nat_match {p : P k → V n nh} {A D : Bank n nh k} {M : Nat} (ha : Ax p A M)
    (hd : Ax p D M) (ho : Obs p A D M) :
    ∃ σ : Equiv.Perm (V n nh), ∀ x i, A i x = D i (σ x) := by
  classical
  let f (x : V n nh) := fun i => A i x
  let g (x : V n nh) := fun i => D i x
  have hc (s : P k → Nat) : Fintype.card { x // f x=s } = Fintype.card {x // g x=s} := by
    rw [← fiber_num A s,← fiber_num D s]
    exact num_same ha hd ho _ s
  let e (s : P k → Nat) := Fintype.equivOfCardEq (hc s)
  let σ := (Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv g))
  refine ⟨σ,fun x i => ?_⟩
  exact congrFun (e (f x) ⟨x,rfl⟩).property.symm i

theorem obs_of_match {p : P k → V n nh} {A D : Bank n nh k} {M : Nat}
    (hp : ∀ i j, A i (p j) = D i (p j))
    (mt : ∃ σ : Equiv.Perm (V n nh), ∀ x i, A i x = D i (σ x)) : Obs p A D M := by
  obtain ⟨σ,hσ⟩ := mt
  intro s _ B _
  have hf : fit p A s ↔ fit p D s := by simp only [fit,hp]
  have hc : camp A s = camp D s := by
    have h (x : V n nh) : height A s x = height D s (σ x) := by simp only [height,hσ]
    change (∑ x, height A s x) = ∑ x, height D s x
    simp_rw [h]
    exact Equiv.sum_comp σ (height D s)
  simp only [pays,hf,hc]

end KingProbeN

namespace King631
noncomputable section
variable {n nh k : Nat}
def bank (G : SimpleGraph (V n nh)) (p : P k → V n nh) (H : V n nh → Int) : KingProbeN.Bank n nh k :=
  fun i v => (slack G p H v i / 2).toNat

theorem bank_double {G : SimpleGraph (V n nh)} {p : P k → V n nh} {H : V n nh → Int}
    (cn : G.Connected) (hh : Height G p H) (i : P k) (v : V n nh) :
    2*(bank G p H i v : Int) = slack G p H v i := by
  have hx := dist_bounds cn hh (p i) v
  unfold bank slack
  omega

theorem bank_ax {G : SimpleGraph (V n nh)} {p : P k → V n nh} {H : V n nh → Int} {M : Nat}
    (cn : G.Connected) (hh : Height G p H) (hm : ∀ i v, G.dist (p i) v < M) :
    KingProbeN.Ax p (bank G p H) M := by
  refine ⟨?_,?_,?_⟩
  · intro i; have hu := bank_double cn hh i (p i)
    simp [slack,zdist] at hu; omega
  · intro i j v
    have h1 := bank_double cn hh i v
    have h2 := bank_double cn hh i (p j)
    have h3 := bank_double cn hh j v
    have t := ztri cn (p i) (p j) v
    unfold slack at *
    omega
  · intro i v
    have h1 := bank_double cn hh i v
    have h2 := (dist_bounds cn hh (p i) v).1
    have h3 := hm i v
    unfold slack zdist at *
    omega

theorem fit_bank {G : SimpleGraph (V n nh)} {p : P k → V n nh} {H : V n nh → Int}
    (cn : G.Connected) (hh : Height G p H) (s : P k → Nat) :
    KingProbeN.fit p (bank G p H) s ↔ ∀ i j,
      |(H (p i)+2*(s i:Int)) - (H (p j)+2*(s j:Int))| ≤ zdist G (p i) (p j) := by
  constructor
  · intro h i j
    have h1 := h i j; have h2 := h j i
    have u1 := bank_double cn hh i (p j)
    have u2 := bank_double cn hh j (p i)
    have e := zsym G (p i) (p j)
    unfold slack at *
    rw [abs_le]
    omega
  · intro h i j
    have h1 := (abs_le.mp (h i j)).2
    have u1 := bank_double cn hh i (p j)
    unfold slack at *
    omega

theorem obs_iff_match {G : SimpleGraph (V n nh)} {p : P k → V n nh} {H J : V n nh → Int} {M : Nat}
    (cn : G.Connected) (hh : Height G p H) (hj : Height G p J)
    (hm : ∀ i v, G.dist (p i) v < M) :
    KingProbeN.Obs p (bank G p H) (bank G p J) M ↔
      (∀ i,H (p i)=J (p i)) ∧ Match G p H J := by
  constructor
  · intro ho
    have ha := bank_ax cn hh hm
    have hb := bank_ax cn hj hm
    refine ⟨?_,?_⟩
    · intro i
      have hp := KingProbeN.port_same p ha hb ho 0 i
      have e1 := bank_double cn hh 0 (p i)
      have e2 := bank_double cn hj 0 (p i)
      unfold slack at *
      rw [hh.1] at e1
      rw [hj.1] at e2
      omega
    · obtain ⟨σ,e⟩ := KingProbeN.nat_match ha hb ho
      refine ⟨σ,fun x i => ?_⟩
      rw [← bank_double cn hh, ← bank_double cn hj, e]
  · rintro ⟨hp,σ,e⟩
    apply KingProbeN.obs_of_match
    · intro i j
      have hu := bank_double cn hh i (p j)
      have hv := bank_double cn hj i (p j)
      simp only [slack,hp] at hu hv
      omega
    · refine ⟨σ,fun x i => ?_⟩
      simp only [bank,e]
end
end King631

namespace Kernel631
variable {k M n nh : Nat} {G : SimpleGraph (Rect n nh)} {p : Fin (k+1) → Rect n nh} {H : Rect n nh → Int}

theorem bank_exact (cn : G.Connected) (pH : ∀v z,G.Adj v z → |H v-H z|=1) (i : Fin (k+1)) (v : Rect n nh) :
    2*(King631.bank G p H i v:Int)=(G.dist (p i) v:Int)+H v-H (p i) := by
  have h := KingCone.dist_bounds cn pH (p i) v
  unfold King631.bank King631.slack King631.zdist
  omega

theorem test_iff_pays (cn : G.Connected) (pH : ∀v z,G.Adj v z → |H v-H z|=1)
    (s : Fin (k+1)→Nat) (hs : ∀i,s i≤M) (B : Nat) :
    PhysicalTest.Test M G p (fun v=>PhysicalTest.tone (H v)) s B ↔
    KingProbeN.pays p (King631.bank G p H) s B := by
  classical
  let A := King631.bank G p H
  let Z (i : Fin (k+1)) := H (p i)+2*(s i:Int)
  let C := KingCone.cone G p H Z
  have ha (i v) : 2*(A i v:Int)=(G.dist (p i) v:Int)+H v-H (p i) := bank_exact cn pH i v
  constructor
  · intro ht
    obtain ⟨J,hJ,he,hpar,hB⟩ := PhysicalTest.testNec p pH s hs B ht
    refine ⟨?_,?_⟩
    · intro i j
      have hg := (KingCone.dist_bounds cn hJ (p i) (p j)).2.1
      rw [he,he] at hg
      have eq := ha i (p j)
      change s i ≤ s j+A i (p j)
      omega
    · have hx (v : Rect n nh) : KingProbeN.height A s v ≤ ((J v-H v)/2).natAbs := by
        apply (KingProbeN.height_le ..).mpr
        intro i
        have hg := (KingCone.dist_bounds cn hJ (p i) v).2.1
        rw [he] at hg
        have eq := ha i v
        omega
      exact (Nat.add_le_add_right (Finset.sum_le_sum (fun v _ => hx v)) _).trans hB
  · rintro ⟨fit,hB⟩
    have spec := KingCone.spec (p:=p) (Z:=Z) cn pH (fun i=>by dsimp [Z]; omega)
    have he (i : Fin (k+1)) : C (p i)=Z i := by
      apply KingCone.at_port i (by dsimp [Z]; omega)
      intro j
      have h := fit j i
      have eq := ha j (p i)
      change s j ≤ s i+A j (p i) at h
      dsimp [Z]; omega
    have cost (v : Rect n nh) : ((C v-H v)/2).natAbs = KingProbeN.height A s v := by
      have h0 : H v≤C v := spec.2.2.1 v
      have top (i : Fin (k+1)) := KingProbeN.sh_le_height A s v i
      have cu : C v ≤ H v+2*(KingProbeN.height A s v:Int) := by
        apply KingCone.le_iff.mpr
        refine ⟨by omega,fun i=>?_⟩
        have eq := ha i v
        have h := top i
        dsimp [Z]; omega
      apply Nat.le_antisymm (by omega)
      apply (KingProbeN.height_le ..).mpr
      intro i
      have h := KingCone.term (G:=G) (p:=p) (A:=H) (Z:=Z) i v
      change Z i-(G.dist (p i) v:Int)≤C v at h
      dsimp [Z] at h
      have eq := ha i v
      omega
    apply PhysicalTest.testSuff p pH s hs B spec.1 he spec.2.1 spec.2.2.1
    change (∑ v, ((C v-H v)/2).natAbs) + PhysicalTest.tailCost s ≤ B
    rw [Finset.sum_congr rfl (fun v _ => cost v)]
    exact hB
end Kernel631

namespace King631
variable {n nh k M : Nat}
noncomputable section

def sameTest (G : SimpleGraph (V n nh)) (p : P k → V n nh) (M : Nat) (H J : V n nh → Int) :=
  (∀ i, PhysicalTest.tone (H (p i)) = PhysicalTest.tone (J (p i))) ∧
    ∀ s, (∀ i, s i ≤ M) → ∀ B ≤ KingProbeN.capacity n nh k M,
      (PhysicalTest.Test M G p (fun v => PhysicalTest.tone (H v)) s B ↔
        PhysicalTest.Test M G p (fun v => PhysicalTest.tone (J v)) s B)

theorem same_iff {G : SimpleGraph (V n nh)} {p : P k → V n nh} {H J : V n nh → Int}
    (cn : G.Connected) (hh : Height G p H) (hj : Height G p J)
    (hm : ∀ i v, G.dist (p i) v < M)
    (phys : ∀ (U : V n nh → Int), Height G p U → ∀ s, (∀ i, s i ≤ M) → ∀ B,
      PhysicalTest.Test M G p (fun v => PhysicalTest.tone (U v)) s B ↔
        KingProbeN.pays p (bank G p U) s B) :
    sameTest G p M H J ↔ (∀ i, H (p i) = J (p i)) ∧ Match G p H J := by
  rw [← obs_iff_match cn hh hj hm]
  constructor
  · intro h s hs B hb
    exact (phys H hh s hs B).symm.trans ((h.2 s hs B hb).trans (phys J hj s hs B))
  · intro ho
    have hp := ((obs_iff_match cn hh hj hm).mp ho).1
    exact ⟨fun i => congrArg PhysicalTest.tone (hp i), fun s hs B hb =>
      (phys H hh s hs B).trans ((ho s hs B hb).trans (phys J hj s hs B).symm)⟩

theorem finish {G : SimpleGraph (V n nh)} {p : P k → V n nh}
    (cn : G.Connected) (hm : ∀ i v, G.dist (p i) v < M)
    (bip : ∃ side : V n nh → Bool, ∀ x y, G.Adj x y → side x ≠ side y)
    (phys : ∀ (U : V n nh → Int), Height G p U → ∀ s, (∀ i, s i ≤ M) → ∀ B,
      PhysicalTest.Test M G p (fun v => PhysicalTest.tone (U v)) s B ↔
        KingProbeN.pays p (bank G p U) s B) :
    (Chain G p ↔ ∀ H J, Height G p H → Height G p J → sameTest G p M H J → H=J) ∧
    (¬ Chain G p → ∃ H J, Height G p H ∧ Height G p J ∧ sameTest G p M H J ∧
      ∃ u v : V n nh, u ≠ v ∧ H u = J u + 2 ∧ J v = H v + 2 ∧
        (∀ i, H (p i) = J (p i)) ∧ ∀ w, w≠u → w≠v → H w=J w) := by
  have ex (hn : ¬Chain G p) := nonchain cn bip hn
  constructor
  · constructor
    · intro hc H J hh hj hsame
      obtain ⟨hp,mt⟩ := (same_iff cn hh hj hm phys).mp hsame
      exact chain_unique cn hc hh hj hp mt
    · intro unique
      by_contra hn
      obtain ⟨H,J,hh,hj,hp,mt,u,v,hu,hn1,_⟩ := ex hn
      have eq := unique H J hh hj ((same_iff cn hh hj hm phys).mpr ⟨hp,mt⟩)
      rw [eq] at hn1
      omega
  · intro hn
    obtain ⟨H,J,hh,hj,hp,mt,u,v,hu,hu1,hv1,hrest⟩ := ex hn
    exact ⟨H,J,hh,hj,(same_iff cn hh hj hm phys).mpr ⟨hp,mt⟩,u,v,hu,hu1,hv1,hp,hrest⟩
end
end King631

end


variable {w h : ℕ}
def md (a b : Rect w h) := Nat.dist a.1.val b.1.val + Nat.dist a.2.val b.2.val
def grid (w h : ℕ) : SimpleGraph (Rect w h) where
  Adj a b := md a b = 1
  symm := ⟨fun a b e => by simpa [md,Nat.dist_comm] using e⟩
  loopless := ⟨fun a => by simp [md]⟩
private theorem axisStep {n} (a b : Fin n) (ne : a ≠ b) : ∃ c : Fin n,
    Nat.dist a.val c.val = 1 ∧ Nat.dist c.val b.val + 1 = Nat.dist a.val b.val := by
  have hn : a.val ≠ b.val := fun e => ne (Fin.ext e)
  by_cases lt : a.val < b.val
  · refine ⟨⟨a.val+1,by omega⟩,?_,?_⟩ <;> simp only [Nat.dist] <;> omega
  · refine ⟨⟨a.val-1,by omega⟩,?_,?_⟩ <;> simp only [Nat.dist] <;> omega
private theorem route (a b : Rect w h) : ∃ q : (grid w h).Walk a b, q.length = md a b := by
  by_cases hx : a.1 = b.1
  · by_cases hy : a.2 = b.2
    · obtain rfl := Prod.ext hx hy
      exact ⟨.nil,by simp [md]⟩
    · obtain ⟨z,e,l⟩ := axisStep a.2 b.2 hy
      let c : Rect w h := (a.1,z)
      have step : md c b + 1 = md a b := by dsimp [md,c]; omega
      have adj : (grid w h).Adj a c := by change md a c = 1; simp [md,c,e]
      obtain ⟨q,hq⟩ := route c b
      exact ⟨.cons adj q,by rw [SimpleGraph.Walk.length_cons,hq,step]⟩
  · obtain ⟨z,e,l⟩ := axisStep a.1 b.1 hx
    let c : Rect w h := (z,a.2)
    have step : md c b + 1 = md a b := by dsimp [md,c]; omega
    have adj : (grid w h).Adj a c := by change md a c = 1; simp [md,c,e]
    obtain ⟨q,hq⟩ := route c b
    exact ⟨.cons adj q,by rw [SimpleGraph.Walk.length_cons,hq,step]⟩
termination_by md a b
decreasing_by all_goals simp_all only [md,Nat.dist]; all_goals omega
theorem gridConn : (grid w h).Connected := ⟨fun a b => ⟨(route a b).choose⟩⟩
theorem gridDist (a b : Rect w h) : (grid w h).dist a b = md a b := by
  obtain ⟨p,hp⟩ := route a b
  refine le_antisymm (hp ▸ (grid w h).dist_le p) ?_
  obtain ⟨q,hq⟩ := gridConn.exists_walk_length_eq_dist a b
  rw [← hq]
  clear hq p hp
  induction q with
  | nil => simp [md]
  | @cons a c b adj q ih =>
    change md a c = 1 at adj
    change md a b ≤ q.length + 1
    have h1 := Nat.dist.triangle_inequality a.1.val c.1.val b.1.val
    have h2 := Nat.dist.triangle_inequality a.2.val c.2.val b.2.val
    dsimp only [md] at adj ih ⊢
    omega
def corners (w h : ℕ) (i : Fin 2) : Rect w h := (if i=0 then 0 else Fin.last (w+1),0)
theorem gridChain : King631.Chain (grid w h) (corners w h) := by
  intro a b ab
  have e := ab 1
  simp [King631.gap,King631.zdist,gridDist,md,corners,Nat.dist] at e ⊢
  omega
private def delta (a b : Fin 3) : ℤ := if (a.val+1)%3=b.val then 1 else -1
private theorem delta_ok (a b : Fin 3) (h : a ≠ b) : (delta a b = 1 ∨ delta a b = -1) ∧
    ((a.val : ℤ) + delta a b)%3 = b.val := by
  fin_cases a <;> fin_cases b <;> first | contradiction | decide
private def accum {n : ℕ} (C : Fin (n+1) → Fin 3) (z : ℤ) (v : Fin (n+1)) : ℤ :=
  Fin.induction z (fun i acc => acc + delta (C i.castSucc) (C i.succ)) v
private theorem accum_res {n : ℕ} (C : Fin (n+1) → Fin 3) (z : ℤ) (hz : z%3=(C 0).val)
    (pr : ∀ i : Fin n, C i.castSucc ≠ C i.succ) (v) : accum C z v %3 = (C v).val := by
  induction v using Fin.induction with
  | zero => exact hz
  | succ i ih =>
    change (accum C z i.castSucc + delta (C i.castSucc) (C i.succ)) % 3 = _
    have := (delta_ok _ _ (pr i)).2
    omega
private theorem liftGrid (F : Rect w h → Fin 3)
    (pr : ∀ a b, (grid w h).Adj a b → F a ≠ F b) :
    ∃ H : Rect w h → ℤ, H (corners w h 0) = (F (corners w h 0)).val ∧
      (∀ a b, (grid w h).Adj a b → |H a-H b| = 1) ∧
      ∀ a, PhysicalTest.tone (H a) = F a := by
  let bot := fun i => F (i,0)
  let row := accum bot ((bot 0).val : ℤ)
  let H := fun (a : Rect w h) => accum (fun j => F (a.1,j)) (row a.1) a.2
  have px (i : Fin (w+1)) (j : Fin (h+1)) : F (i.castSucc,j) ≠ F (i.succ,j) := by
    apply pr; change md _ _ = 1; simp [md,Nat.dist]
  have py (i : Fin (w+2)) (j : Fin h) : F (i,j.castSucc) ≠ F (i,j.succ) := by
    apply pr; change md _ _ = 1; simp [md,Nat.dist]
  have hr (a : Rect w h) : H a % 3 = (F a).val := by
    apply accum_res _ _ _ (py a.1)
    apply accum_res _ _ _ (fun i => px i 0)
    have := (bot 0).isLt
    omega
  have vy (i : Fin (w+2)) (j : Fin h) : |H (i,j.castSucc)-H (i,j.succ)|=1 := by
    change |H (i,j.castSucc) - (H (i,j.castSucc) + delta (F (i,j.castSucc)) (F (i,j.succ)))| = 1
    rcases (delta_ok _ _ (py i j)).1 with he|he <;> rw [he,abs_eq (by decide : 0 ≤ (1:ℤ))] <;> omega
  have vx (i : Fin (w+1)) (j : Fin (h+1)) : |H (i.castSucc,j)-H (i.succ,j)|=1 := by
    induction j using Fin.induction with
    | zero =>
      change |row i.castSucc - (row i.castSucc + delta _ _)|=1
      rcases (delta_ok _ _ (px i 0)).1 with he|he <;> change delta (bot i.castSucc) (bot i.succ) = _ at he <;> rw [he,abs_eq (by decide : 0 ≤ (1:ℤ))] <;> omega
    | succ j ih =>
      have a := vy i.castSucc j
      have b := vy i.succ j
      have c := hr (i.castSucc,j.succ)
      have d := hr (i.succ,j.succ)
      have e : (F (i.castSucc,j.succ)).val ≠ (F (i.succ,j.succ)).val := fun eq => px i j.succ (Fin.ext eq)
      rw [abs_eq (by decide : 0 ≤ (1:ℤ))] at a b ih ⊢
      omega
  refine ⟨H,rfl,?_,fun a => ?_⟩
  · intro a b e
    change md a b = 1 at e
    rcases a with ⟨a,c⟩; rcases b with ⟨b,d⟩
    simp only [md,Nat.dist] at e
    have move {n : ℕ} {a b : Fin (n+1)} (hh : a.val+1=b.val) :
        ∃ i : Fin n, a=i.castSucc ∧ b=i.succ := by
      refine ⟨⟨a.val,by omega⟩,Fin.ext rfl,Fin.ext ?_⟩; exact hh.symm
    have choices : (a.val+1=b.val ∧ c=d) ∨ (b.val+1=a.val ∧ c=d) ∨ (c.val+1=d.val ∧ a=b) ∨ (d.val+1=c.val ∧ a=b) := by
      simp only [Fin.ext_iff]; omega
    rcases choices with ⟨hh,rfl⟩|⟨hh,rfl⟩|⟨hh,rfl⟩|⟨hh,rfl⟩
    · obtain ⟨i,rfl,rfl⟩ := move hh; exact vx i c
    · obtain ⟨i,rfl,rfl⟩ := move hh; rw [abs_sub_comm]; exact vx i c
    · obtain ⟨j,rfl,rfl⟩ := move hh; exact vy a j
    · obtain ⟨j,rfl,rfl⟩ := move hh; rw [abs_sub_comm]; exact vy a j
  · apply Fin.ext
    simp [PhysicalTest.tone, hr a]
end PEqualNP.Outside.L_pcx_630_aux
open PEqualNP.Outside.L_pcx_630_aux in
theorem PEqualNP.Outside.L_pcx_630 : ∀ (w h : ℕ),
  let W := w+1
  let M := W+h+1
  let V := Fin (w+2) × Fin (h+1)
  let corner : Fin 2 → V := fun i => (if i = 0 then 0 else Fin.last (w+1), 0)
  let edge := fun v z : V => Nat.dist v.1.val z.1.val + Nat.dist v.2.val z.2.val = 1
  let proper := fun f : V → Fin 3 => ∀ v z, edge v z → f v ≠ f z
  let T := Sum V (Sum (Fin 2 × Fin M) (Fin 3))
  let site := fun (i : Fin 2) (j : Fin (M+1)) =>
    Fin.cases (motive := fun _ => T) (.inl (corner i)) (fun a => .inr (.inl (i,a))) j
  let pal := fun c : Fin 3 => (Sum.inr (Sum.inr c) : T)
  let tint := fun (c : Fin 3) (j : ℕ) => Fin.ofNat 3 (c.val+j)
  ∀ (F F' : V → Fin 3), proper F → proper F' → (∀ i, F (corner i) = F' (corner i)) →
  let c := fun i => F (corner i)
  let good := fun f : T → Fin 3 =>
    proper (fun v => f (.inl v)) ∧
    (∀ i (j : Fin M), f (site i j.castSucc) ≠ f (site i j.succ)) ∧
    (∀ a b, a ≠ b → f (pal a) ≠ f (pal b)) ∧
    ∀ i a, a ≠ tint (c i) M → f (site i (Fin.last M)) ≠ f (pal a)
  let test := fun (start : V → Fin 3) (s : Fin 2 → ℕ) (B : ℕ) =>
    ∃ t ≤ B, ∃ f : ℕ → T → Fin 3,
      (∀ v, f 0 (.inl v) = start v) ∧
      (∀ a, f 0 (pal a) = a ∧ f t (pal a) = a) ∧
      (∀ i j, f 0 (site i j) = tint (c i) j.val ∧
        f t (site i j) = tint (c i) (j.val+2*(s i-j.val))) ∧
      (∀ l ≤ t, good (f l)) ∧
      ∀ l < t, ∃ v, f l v ≠ f (l+1) v ∧ ∀ z, z ≠ v → f l z = f (l+1) z
  (∀ s, (∀ i, s i ≤ M) → ∀ B ≤ (w+2)*(h+1)*M + M*(M-1),
    (test F s B ↔ test F' s B)) ↔ F = F' := by
  classical
  intro w h W M V corner edge proper T site pal tint F J pf pj cp good test
  constructor
  · intro same
    let G := grid w h
    let p := corners w h
    obtain ⟨H,rH,hH,mH⟩ := liftGrid F pf
    obtain ⟨K,rK,hK,mK⟩ := liftGrid J pj
    have root : H (p 0) = K (p 0) := rH.trans ((congrArg Fin.val (cp 0) |> congrArg (fun n : ℕ => (n : ℤ))).trans rK.symm)
    let a := H (p 0)
    have hn : King631.Height G p (fun v => H v-a) := ⟨sub_self _, fun x y e => by simpa using hH x y e⟩
    have kn : King631.Height G p (fun v => K v-a) := ⟨by dsimp [a]; omega, fun x y e => by simpa using hK x y e⟩
    have hm : ∀ i v, G.dist (p i) v < M := by
      intro i v
      dsimp [G,p,M,W]; rw [gridDist]
      fin_cases i <;> simp [md,corners,Nat.dist] <;> omega
    have shift (Q : V → ℤ) : King631.bank G p (fun v => Q v-a) = King631.bank G p Q := by
      funext i v; unfold King631.bank King631.slack; dsimp only
      rw [show King631.zdist G (p i) v + (Q v-a) - (Q (p i)-a) = King631.zdist G (p i) v + Q v-Q (p i) by ring]
    have obs : KingProbeN.Obs p (King631.bank G p (fun v => H v-a)) (King631.bank G p (fun v => K v-a)) M := by
      rw [shift,shift]
      intro s hs B hb
      apply (Kernel631.test_iff_pays gridConn hH s hs B).symm.trans
      apply Iff.trans _ (Kernel631.test_iff_pays gridConn hK s hs B)
      simp only [mH,mK]
      have cap : KingProbeN.capacity w h 1 M ≤ (w+2)*(h+1)*M + M*(M-1) := by unfold KingProbeN.capacity; omega
      have st := same s hs B (hb.trans cap)
      change PhysicalTest.Test M G p F s B ↔ PhysicalTest.Test M G p J s B
      unfold PhysicalTest.Test PhysicalTest.Good
      dsimp only [test,good] at st
      have cp2 (i) : J (p i) = F (p i) := (cp i).symm
      simp only [cp2]
      exact st
    obtain ⟨pr,mt⟩ := (King631.obs_iff_match gridConn hn kn hm).mp obs
    have eq := King631.chain_unique gridConn gridChain hn kn pr mt
    funext v
    have hv : H v=K v := sub_left_injective (congrFun eq v)
    rw [← mH v,← mK v,hv]
  · rintro rfl _ _ _ _; rfl
