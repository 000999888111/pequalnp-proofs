import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.OfFn
import Mathlib.Tactic

-- Adapted from lean/PEqualNP/Outside/L_pcx_629.lean at
-- 1ff0dd42c4ea39f7a16fe61dfae09b3bbaf7e7f0: donor qualifiers renamed;
-- single-root labels and visible vertices specialized below.
namespace PEqualNP.Outside.L_pcx_623

-- The path and palette lemmas are adapted from Yu TIAN's L-pcx-631 in PR 66325.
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
variable {n k M : Nat}
abbrev T (n k M : Nat) := Sum (Fin n) (Sum (Fin (k+1) × Fin M) (Fin 3))
def site (p : Fin (k+1) → Fin n) (i : Fin (k+1)) (j : Fin (M+1)) : T n k M :=
  Fin.cases (motive := fun _ => T n k M) (.inl (p i)) (fun z => .inr (.inl (i,z))) j
def pal (c : Fin 3) : T n k M := .inr (.inr c)
def tint (c : Fin 3) (j : Nat) := Fin.ofNat 3 (c.val+j)
noncomputable def edge (G : SimpleGraph (Fin n)) (p : Fin (k+1) → Fin n) (x y : T n k M) : Prop :=
  (∃ v w, G.Adj v w ∧ x=.inl v ∧ y=.inl w) ∨
  ∃ i, ∃ j : Fin M, (x=site p i j.castSucc ∧ y=site p i j.succ) ∨ (y=site p i j.castSucc ∧ x=site p i j.succ)
theorem edge_symm (G : SimpleGraph (Fin n)) (p : Fin (k+1) → Fin n) (x y : T n k M)
    (h : edge G p x y) : edge G p y x := by
  rcases h with ⟨v,w,g,rfl,rfl⟩ | ⟨i,j,h⟩
  · exact Or.inl ⟨w,v,g.symm,rfl,rfl⟩
  · exact Or.inr ⟨i,j,h.symm⟩

noncomputable def Good (G : SimpleGraph (Fin n)) (p : Fin (k+1) → Fin n) (F : Fin n → Fin 3) (f : T n k M → Fin 3) :=
  (∀ v w, G.Adj v w → f (.inl v) ≠ f (.inl w)) ∧
  (∀ i (j : Fin M), f (site p i j.castSucc) ≠ f (site p i j.succ)) ∧
  (∀ a b : Fin 3, a ≠ b → f (pal a) ≠ f (pal b)) ∧
  ∀ i a, a ≠ tint (F (p i)) M → f (site p i (Fin.last M)) ≠ f (pal a)

noncomputable def Test (M : Nat) (G : SimpleGraph (Fin n)) (p : Fin (k+1) → Fin n)
    (F : Fin n → Fin 3) (s : Fin (k+1) → Nat) (B : Nat) :=
  ∃ t ≤ B, ∃ f : Nat → T n k M → Fin 3,
    (∀ v, f 0 (.inl v) = F v) ∧ (∀ a, f 0 (pal a) = a ∧ f t (pal a)=a) ∧
    (∀ i j, f 0 (site p i j) = tint (F (p i)) j.val ∧
      f t (site p i j) = tint (F (p i)) (j.val+2*(s i-j.val))) ∧
    (∀ l ≤ t, Good G p F (f l)) ∧
    ∀ l<t, ∃ v, f l v≠f (l+1) v ∧ ∀ z,z≠v → f l z=f (l+1) z

theorem palette_fixed {t : Nat} {f : Nat → T n k M → Fin 3} {G : SimpleGraph (Fin n)}
    {p : Fin (k+1) → Fin n} {F : Fin n → Fin 3}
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
        have ne : (pal b : T n k M) ≠ v := by rw [← eq]; simpa [pal,b] using bad
        have h := (good (l+1) hl).2.2.1 b a bad
        apply h
        rw [←rest _ ne,pr]
      · rw [←rest _ eq,pr]
    exact ⟨pr',pin _ hl pr'⟩

def glue (C : Fin n → Int) (g : Fin (k+1) → Nat → Int) : T n k M → Int
  | .inl x => C x
  | .inr (.inl (i,j)) => g i (j.val+1)
  | .inr (.inr c) => c.val

theorem glue_site (p : Fin (k+1) → Fin n) (C : Fin n → Int)
    (g : Fin (k+1) → Nat → Int) (hg : ∀ i,C (p i)=g i 0) (i) (j : Fin (M+1)) :
    glue C g (site p i j) = g i j.val := by
  refine Fin.cases ?_ (fun z => ?_) j
  · exact hg i
  · rfl

theorem glue_proper (G : SimpleGraph (Fin n)) (p : Fin (k+1) → Fin n) (C : Fin n → Int)
    (g : Fin (k+1) → Nat → Int) (hg : ∀ i,C (p i)=g i 0)
    (pg : ∀ v z, G.Adj v z → |C v-C z|=1)
    (pc : ∀ i (j : Fin M), |g i j.val-g i (j.val+1)|=1) :
    ∀ x y : T n k M, edge G p x y → |glue C g x-glue C g y|=1 := by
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
variable {n k M : Nat}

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

theorem cost_decomp (C : T n k M → Int) (H : Fin n → Int) (p : Fin (k+1) → Fin n)
    (s : Fin (k+1) → Nat) (hs : ∀ i,s i≤M)
    (hp : ∀ c,C (pal c)=↑c.val)
    (ht : ∀ i (j : Fin M), C (.inr (.inl (i,j)))=endPath (H (p i)) (s i) (j.val+1)) :
    distCount (glue H (fun i => initPath (H (p i)))) C =
      (∑ v, ((C (.inl v)-H v)/2).natAbs) + tailCost s := by
  unfold distCount
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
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

theorem testNec {G : SimpleGraph (Fin n)} (p : Fin (k+1) → Fin n) {H : Fin n → Int}
    (pH : ∀ v z,G.Adj v z → |H v - H z| = 1)
    (s : Fin (k+1) → Nat) (hs : ∀ i,s i≤M) (B : Nat)
    (hex : Test M G p (fun v => tone (H v)) s B) :
    ∃ C : Fin n → Int, (∀ v z,G.Adj v z → |C v-C z|=1) ∧
      (∀ i,C (p i)=H (p i)+2*(s i : Int)) ∧ (∀ v,C v%2=H v%2) ∧
      (∑ v, ((C v-H v)/2).natAbs) + tailCost s ≤ B := by
  classical
  obtain ⟨t,ht,f,init,p0,ps,good,mv⟩ := hex
  let A : T n k M → Int := glue H (fun i => initPath (H (p i)))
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
  let K : T n k M → Prop := fun x => (∃ c, x=pal c) ∨ (∃ i,x=site p i (Fin.last M))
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
variable {n k M : Nat}

theorem testSuff {G : SimpleGraph (Fin n)} (p : Fin (k+1) → Fin n) {H C : Fin n → Int}
    (pH : ∀ v z,G.Adj v z → |H v - H z| = 1)
    (s : Fin (k+1) → Nat) (hs : ∀ i,s i≤M) (B : Nat)
    (pC : ∀ v z,G.Adj v z → |C v - C z| = 1) (he : ∀ i,C (p i)=H (p i)+2*(s i : Int))
    (hpar : ∀ v,C v%2=H v%2) (hup : ∀ v,H v≤C v)
    (hB : (∑ v, ((C v-H v)/2).natAbs) + tailCost s ≤ B) :
    Test M G p (fun v => tone (H v)) s B := by
  classical
  let A : T n k M → Int := glue H (fun i => initPath (H (p i)))
  let D : T n k M → Int := glue C (fun i => endPath (H (p i)) (s i))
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

namespace Clamp
open Finset
variable {V P : Type} [Fintype P] [Nonempty P]

noncomputable def lo (G : SimpleGraph V) (p : P → V) (h : P → ℤ) (v : V) :=
  univ.sup' univ_nonempty (fun i => h i - (G.dist (p i) v : ℤ))
noncomputable def hi (G : SimpleGraph V) (p : P → V) (h : P → ℤ) (v : V) :=
  univ.inf' univ_nonempty (fun i => h i + (G.dist (p i) v : ℤ))
noncomputable def clip (G : SimpleGraph V) (p : P → V) (h : P → ℤ) (Y : V → ℤ) (v : V) :=
  min (hi G p h v) (max (lo G p h v) (Y v))
def fits (G : SimpleGraph V) (p : P → V) (h : P → ℤ) :=
  ∀ i j, |h i - h j| ≤ (G.dist (p i) (p j) : ℤ)
def unit (G : SimpleGraph V) (Y : V → ℤ) :=
  ∀ v z, G.Adj v z → |Y v - Y z| = 1

lemma low_le (G : SimpleGraph V) (p : P → V) (h : P → ℤ) (v : V) (i : P) :
    h i - (G.dist (p i) v : ℤ) ≤ lo G p h v :=
  le_sup' (fun j => h j - (G.dist (p j) v : ℤ)) (mem_univ i)

lemma le_high (G : SimpleGraph V) (p : P → V) (h : P → ℤ) (v : V) (i : P) :
    hi G p h v ≤ h i + (G.dist (p i) v : ℤ) :=
  inf'_le _ (mem_univ i)

lemma intervals (G : SimpleGraph V) (conn : G.Connected) (p : P → V) (h : P → ℤ)
    (ok : fits G p h) (v : V) : lo G p h v ≤ hi G p h v := by
  apply sup'_le
  intro i _
  apply le_inf'
  intro j _
  have tri : G.dist (p i) (p j) ≤ G.dist (p i) v + G.dist v (p j) := conn.dist_triangle
  rw [show G.dist v (p j) = G.dist (p j) v from G.dist_comm] at tri
  have le := (abs_le.mp (ok i j)).2
  omega

lemma at_port (G : SimpleGraph V) (conn : G.Connected) (p : P → V) (h : P → ℤ)
    (ok : fits G p h) (Y : V → ℤ) (i : P) : clip G p h Y (p i) = h i := by
  have a := low_le G p h (p i) i
  have b := le_high G p h (p i) i
  have c := intervals G conn p h ok (p i)
  simp only [SimpleGraph.dist_self,Nat.cast_zero,sub_zero,add_zero] at a b
  unfold clip
  omega

lemma walk_info {G : SimpleGraph V} {Y : V → ℤ} (good : unit G Y) {v z : V}
    (w : G.Walk v z) : |Y v-Y z| ≤ (w.length : ℤ) ∧ (Y v-Y z-w.length)%2=0 := by
  induction w with
  | nil => simp
  | cons e w ih =>
    have d := (abs_eq (by decide : (0:ℤ)≤1)).mp (good _ _ e)
    simp only [SimpleGraph.Walk.length_cons,Nat.cast_add,Nat.cast_one]
    rcases ih with ⟨a,b⟩
    rw [abs_le] at a ⊢ <;> omega

lemma dist_info {G : SimpleGraph V} (conn : G.Connected) {Y : V → ℤ} (good : unit G Y)
    (v z : V) : |Y v-Y z| ≤ (G.dist v z : ℤ) ∧ (Y v-Y z-G.dist v z)%2=0 := by
  obtain ⟨w,len⟩ := conn.exists_walk_length_eq_dist v z
  simpa only [len] using walk_info good w

lemma inside {G : SimpleGraph V} (conn : G.Connected) {Y : V → ℤ} (good : unit G Y)
    (p : P → V) (v : V) : lo G p (Y ∘ p) v ≤ Y v ∧ Y v ≤ hi G p (Y ∘ p) v := by
  constructor
  · apply sup'_le
    intro i _
    have a := (abs_le.mp (dist_info conn good (p i) v).1).2
    change Y (p i) - _ ≤ _
    omega
  · apply le_inf'
    intro i _
    have a := (abs_le.mp (dist_info conn good (p i) v).1).1
    change _ ≤ Y (p i) + _
    omega

lemma local_dist {G : SimpleGraph V} (conn : G.Connected) {v z : V} (e : G.Adj v z)
    (s : V) : (G.dist s v : ℤ) ≤ G.dist s z + 1 := by
  have tri : G.dist s v ≤ G.dist s z + G.dist z v := conn.dist_triangle
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr e.symm] at tri
  omega

lemma envelopes_le {G : SimpleGraph V} (conn : G.Connected) (p : P → V) (h : P → ℤ)
    {v z : V} (e : G.Adj v z) :
    lo G p h v ≤ lo G p h z + 1 ∧ hi G p h v ≤ hi G p h z + 1 := by
  constructor
  · apply sup'_le
    intro i _
    have a := local_dist conn e.symm (p i)
    have b := low_le G p h z i
    omega
  · obtain ⟨i,_,eq⟩ := exists_mem_eq_inf' (s := univ) univ_nonempty
      (fun i => h i + (G.dist (p i) z : ℤ))
    change hi G p h v ≤ univ.inf' _ _ + 1
    rw [eq]
    have a := local_dist conn e (p i)
    have b := le_high G p h v i
    omega

lemma clip_unit {G : SimpleGraph V} (conn : G.Connected) (p : P → V) {H Y : V → ℤ}
    (initial : unit G H) (good : unit G Y) (h : P → ℤ)
    (hp : ∀ i, h i % 2 = H (p i) % 2) (yp : ∀ v, Y v % 2 = H v % 2) :
    unit G (clip G p h Y) ∧ ∀ v, clip G p h Y v % 2 = H v % 2 := by
  have par (v : V) : clip G p h Y v % 2 = H v % 2 := by
    obtain ⟨i,_,a⟩ := exists_mem_eq_sup' (s := univ) univ_nonempty
      (fun i => h i - (G.dist (p i) v : ℤ))
    obtain ⟨j,_,b⟩ := exists_mem_eq_inf' (s := univ) univ_nonempty
      (fun i => h i + (G.dist (p i) v : ℤ))
    have pa := (dist_info conn initial (p i) v).2
    have pb := (dist_info conn initial (p j) v).2
    have pi := hp i
    have pj := hp j
    have pv := yp v
    unfold clip lo hi
    rw [a,b]
    simp only [min_def,max_def]
    split_ifs <;> omega
  refine ⟨?_,par⟩
  intro v z e
  obtain ⟨l,u⟩ := envelopes_le conn p h e
  obtain ⟨l',u'⟩ := envelopes_le conn p h e.symm
  have y := abs_le.mp (le_of_eq (good v z e))
  have d := (abs_eq (by decide : (0:ℤ)≤1)).mp (initial v z e)
  have pv := par v
  have pz := par z
  have bound : |clip G p h Y v - clip G p h Y z| ≤ 1 := by
    unfold clip
    rw [abs_le]
    omega
  rw [abs_le] at bound
  apply (abs_eq (by decide : (0:ℤ)≤1)).mpr
  omega

end Clamp

namespace Terminal
open Clamp PhysicalTest Finset
variable {n k M : Nat}
abbrev P (k : Nat) := Fin (k+1)

noncomputable def slack (G : SimpleGraph (Fin n)) (p : P k → Fin n) (H : Fin n → ℤ)
    (i : P k) (v : Fin n) := (((G.dist (p i) v : ℤ)+H v-H (p i))/2).toNat

noncomputable def loadAt (G : SimpleGraph (Fin n)) (p : P k → Fin n) (H : Fin n → ℤ)
    (s : P k → Nat) (v : Fin n) := univ.sup (fun i => s i-slack G p H i v)

lemma twice_slack (G : SimpleGraph (Fin n)) (p : P k → Fin n) (H : Fin n → ℤ)
    (conn : G.Connected) (initial : unit G H) (i : P k) (v : Fin n) :
    2*(slack G p H i v : ℤ) = G.dist (p i) v + H v-H (p i) := by
  have ⟨a,b⟩ := dist_info conn initial (p i) v
  rw [abs_le] at a
  unfold slack
  omega

theorem optimized (G : SimpleGraph (Fin n)) (p : P k → Fin n) (H : Fin n → ℤ)
    (conn : G.Connected) (initial : unit G H) (s : P k → Nat) (hs : ∀ i, s i ≤ M) (B : Nat) :
    Test M G p (tone ∘ H) s B ↔
    fits G p (fun i => H (p i)+2*(s i : ℤ)) ∧ (∑ v, loadAt G p H s v) + tailCost s ≤ B := by
  let Z := fun i => H (p i)+2*(s i : ℤ)
  constructor
  · intro hx
    obtain ⟨C,good,port,_,cost⟩ := testNec p initial s hs B hx
    constructor
    · intro i j
      change |Z i-Z j| ≤ _
      have dist := (dist_info conn good (p i) (p j)).1
      simpa only [port,Z] using dist
    · apply le_trans (b := (∑ v, ((C v-H v)/2).natAbs) + tailCost s) _ cost
      apply Nat.add_le_add_right
      apply sum_le_sum
      intro v _
      apply Finset.sup_le
      intro i _
      have q := (abs_le.mp (dist_info conn good (p i) v).1).2
      rw [port] at q
      have a := twice_slack G p H conn initial i v
      omega
  · rintro ⟨fit,cost⟩
    let C := clip G p Z H
    obtain ⟨good,par⟩ := clip_unit conn p initial initial Z (by intro i; unfold Z; omega) (fun _ => rfl)
    have bound (v : Fin n) : H v ≤ hi G p Z v := by
      apply le_inf'
      intro i _
      have a := (abs_le.mp (dist_info conn initial (p i) v).1).1
      unfold Z
      omega
    have up (v : Fin n) : H v ≤ C v := by
      have h := bound v
      unfold C clip
      omega
    apply testSuff p initial s hs B good (at_port G conn p Z fit H) par up
    apply le_trans _ cost
    apply Nat.add_le_add_right
    apply sum_le_sum
    intro v _
    have above : lo G p Z v ≤ H v+2*(loadAt G p H s v : ℤ) := by
      apply sup'_le
      intro i _
      have a := twice_slack G p H conn initial i v
      have z : s i - slack G p H i v ≤ loadAt G p H s v :=
        Finset.le_sup (f := fun j => s j - slack G p H j v) (mem_univ i)
      unfold Z
      omega
    have cu := up v
    have small : C v ≤ H v+2*(loadAt G p H s v : ℤ) := by
      unfold C clip
      omega
    change ((C v-H v)/2).natAbs ≤ loadAt G p H s v
    omega

lemma tint_height (h : ℤ) (j : Nat) : tint (tone h) j = tone (h+j) := (tone_add h j).symm

lemma tint_goal (h : ℤ) (j s : Nat) :
    tone (h + ((j+2*(s-j) : Nat) : ℤ)) = tone (h+j+2*((s-j : Nat):ℤ)) := by
  congr 1
  push_cast
  ring

lemma sum_enum {m : Nat} (f : Fin m → Nat) : ((List.finRange m).map f).sum = ∑ i,f i := by
  rw [← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]

end Terminal

namespace Raise
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]

def height (H x : V → ℤ) (i : V) := H i + 2*x i
def tight (G : SimpleGraph V) (H x : V → ℤ) :=
  ∀ i j, G.Adj i j → |height H x i - height H x j| = 1
def bump (x : V → ℤ) (v i : V) := x i + if i = v then 1 else 0
def remaining (x y : V → ℤ) := ∑ i, (y i-x i).toNat
lemma amount (x y : V → ℤ) (v : V) (less : x v < y v) :
    remaining (bump x v) y + 1 = remaining x y := by
  have counts (i : V) : (y i-bump x v i).toNat + (if i=v then 1 else 0) = (y i-x i).toNat := by
    by_cases eq : i = v
    · subst i; simp [bump]; omega
    · simp [bump,eq]
  calc
    remaining (bump x v) y + 1 =
        ∑ i, ((y i-bump x v i).toNat + (if i=v then 1 else 0)) := by
          simp [remaining,Finset.sum_add_distrib]
    _ = _ := Finset.sum_congr rfl (fun i _ => counts i)

theorem choose_raise (G : SimpleGraph V) (H x y : V → ℤ) (a : tight G H x) (b : tight G H y)
    (le : ∀ i, x i ≤ y i) (ne : x ≠ y) :
    ∃ v, x v < y v ∧ (∀ i, bump x v i ≤ y i) ∧ tight G H (bump x v) := by
  classical
  let S : Set V := {i | x i < y i}
  have nonempty : S.Nonempty := by
    apply Classical.byContradiction
    intro no
    apply ne
    funext i
    have hi := le i
    have hn : ¬ x i < y i := fun h => no ⟨i,h⟩
    omega
  obtain ⟨v,hv,small⟩ := Set.exists_min_image S (height H x) (Set.toFinite _) nonempty
  change x v < y v at hv
  have low (j : V) (edge : G.Adj v j) : height H x j = height H x v + 1 := by
    have e := a v j edge
    have f := b v j edge
    have ex := (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp e
    have fy := (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp f
    have dv : height H x v + 2 ≤ height H y v := by unfold height; omega
    have dj := le j
    by_contra h
    have smaller : height H x j < height H x v := by omega
    have deficient : x j < y j := by unfold height at *; omega
    have hm := small j deficient
    omega
  refine ⟨v,hv,?_,?_⟩
  · intro j
    by_cases eq : j=v
    · subst j; simp [bump]; omega
    · simpa [bump,eq] using le j
  · intro i j edge
    have diff : i ≠ j := G.ne_of_adj edge
    by_cases ei : i=v
    · subst i
      have eq := low j edge
      apply (abs_eq (by decide : (0 : ℤ) ≤ 1)).mpr
      left
      simp [height,bump,Ne.symm diff] at eq ⊢
      omega
    by_cases ej : j=v
    · subst j
      have eq := low i edge.symm
      apply (abs_eq (by decide : (0 : ℤ) ≤ 1)).mpr
      right
      simp [height,bump,ei] at eq ⊢
      omega
    simpa [height,bump,ei,ej] using a i j edge

end Raise

namespace Lattice
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]

def distance (a b : V → ℤ) := ∑ v, (a v-b v).natAbs
def step (a b : V → ℤ) := ∃ v, (a v-b v).natAbs=1 ∧ ∀ w, w≠v → a w=b w

inductive Path (S : (V → ℤ) → Prop) : (V → ℤ) → (V → ℤ) → Nat → Prop where
  | nil (a) : S a → Path S a a 0
  | cons {a b c t} : S a → step a b → Path S b c t → Path S a c (t+1)

lemma first {S : (V → ℤ) → Prop} {a b : V → ℤ} {n : Nat} (r : Path S a b n) : S a := by
  cases r <;> assumption

lemma last {S : (V → ℤ) → Prop} {a b : V → ℤ} {n : Nat} (r : Path S a b n) : S b := by
  induction r <;> assumption

lemma weaken {S T : (V → ℤ) → Prop} (f : ∀ a, S a → T a) {a b : V → ℤ} {n : Nat}
    (r : Path S a b n) : Path T a b n := by
  induction r with
  | nil a h => exact .nil _ (f _ h)
  | cons h st _ ih => exact .cons (f _ h) st ih

lemma join {S : (V → ℤ) → Prop} {a b c : V → ℤ} {n m : Nat} (r : Path S a b n)
    (q : Path S b c m) : Path S a c (m+n) := by
  induction r with
  | nil => simpa using q
  | cons h st _ ih => exact .cons h st (ih q)

lemma step_price {x y : V → ℤ} (s : step x y) (z : V → ℤ) :
    distance x z ≤ distance y z + 1 := by
  obtain ⟨i,one,other⟩ := s
  unfold distance
  rw [← Finset.sum_erase_add _ _ (mem_univ i),
      ← Finset.sum_erase_add _ (fun v => (y v-z v).natAbs) (mem_univ i)]
  have e := Finset.sum_congr (s₁ := univ.erase i) rfl (fun v hv =>
    congrArg (fun j : ℤ => (j-z v).natAbs) (other v (ne_of_mem_erase hv)))
  rw [e]
  omega

lemma lower {S : (V → ℤ) → Prop} {a b : V → ℤ} {n : Nat} (r : Path S a b n) :
    distance a b ≤ n := by
  induction r with
  | nil => simp [distance]
  | cons h s _ ih => exact (step_price s _).trans (by omega)

def clamp (a b u : V → ℤ) (i : V) := min (max (a i) (b i)) (max (min (a i) (b i)) (u i))
def inside (a b u : V → ℤ) := ∀ i, min (a i) (b i) ≤ u i ∧ u i ≤ max (a i) (b i)

lemma cap_mem (a b u : V → ℤ) : inside a b (clamp a b u) := by
  intro i; unfold clamp; omega

lemma cap_left (a b : V → ℤ) : clamp a b a = a := by funext i; unfold clamp; omega
lemma cap_right (a b : V → ℤ) : clamp a b b = b := by funext i; unfold clamp; omega

lemma cap_step (a b : V → ℤ) {x y : V → ℤ} (s : step x y) :
    clamp a b x=clamp a b y ∨ step (clamp a b x) (clamp a b y) := by
  obtain ⟨i,one,other⟩ := s
  have rest (j) (hj : j≠i) : clamp a b x j=clamp a b y j := by simp [clamp,other j hj]
  by_cases e : clamp a b x i=clamp a b y i
  · left; funext j; by_cases h : j=i <;> simp_all
  · right
    refine ⟨i,?_,rest⟩
    unfold clamp at e ⊢
    omega

lemma cap_path {S : (V → ℤ) → Prop} (a b : V → ℤ) (closed : ∀ u, S u → S (clamp a b u))
    {x y : V → ℤ} {n : Nat} (r : Path S x y n) :
    ∃ m, Path (fun v => S v ∧ inside a b v) (clamp a b x) (clamp a b y) m := by
  induction r with
  | nil x h => exact ⟨0,.nil _ ⟨closed _ h,cap_mem a b x⟩⟩
  | cons h st _ ih =>
    obtain ⟨m,tail⟩ := ih
    rcases cap_step a b st with e|s
    · rw [e]; exact ⟨m,tail⟩
    · exact ⟨m+1,.cons ⟨closed _ h,cap_mem a b _⟩ s tail⟩

lemma towards {a b c : V → ℤ} (s : step a c) (box : inside a b c) :
    distance c b + 1 = distance a b := by
  obtain ⟨i,jump,rest⟩ := s
  unfold distance
  rw [← Finset.sum_erase_add _ _ (mem_univ i),
      ← Finset.sum_erase_add _ (fun v => (a v-b v).natAbs) (mem_univ i)]
  have e := Finset.sum_congr (s₁ := univ.erase i) rfl (fun v hv =>
    congrArg (fun j : ℤ => (j-b v).natAbs) (rest v (ne_of_mem_erase hv)))
  rw [e]
  have z := box i
  omega

theorem shorten {S : (V → ℤ) → Prop}
    (closed : ∀ a b u, S a → S b → S u → S (clamp a b u)) {a b : V → ℤ} {n : Nat}
    (r : Path S a b n) : Path S a b (distance a b) := by
  generalize eq : distance a b=d
  induction d using Nat.strong_induction_on generalizing a n with
  | ind d ih =>
    obtain ⟨m,box⟩ := cap_path a b (fun u hu => closed a b u (first r) (last r) hu) r
    rw [cap_left,cap_right] at box
    cases box with
    | nil _ h => simpa [← eq,distance] using Path.nil _ h.1
    | @cons _ mid _ t start st tail =>
      have len := towards st (first tail).2
      have body := ih _ (by omega) (weaken (fun _ h => h.1) tail) rfl
      rw [← eq,← len]
      exact .cons start.1 st body

end Lattice

namespace Colors
open PEqualNP.Outside.L_pcx_623.Lattice
variable {V : Type} [Fintype V] [DecidableEq V]

def tone (a : ℤ) := Fin.ofNat 3 ((a%3).toNat)
def paint (c : Fin 3) (x : ℤ) := tone ((c.val : ℤ)+2*x)
def toll (c d : Fin 3) : ℤ := if ((c.val:ℤ)+1)%3=d.val then 0 else 1
def allowed (E : V → V → Prop) (F : V → Fin 3) (x : V → ℤ) :=
  ∀ v w, E v w → x w ≤ x v + toll (F v) (F w)
def proper (E : V → V → Prop) (F : V → Fin 3) := ∀ v w, E v w → F v≠F w

lemma tone_eq {x y : ℤ} : tone x = tone y ↔ x%3=y%3 := by
  rw [Fin.ext_iff]; simp only [tone,Fin.val_ofNat]; omega

lemma raw (c : Fin 3) (x : ℤ) : (paint c x).val = (((c.val:ℤ)+2*x)%3).toNat := by
  have z : (((c.val:ℤ)+2*x)%3).toNat < 3 := by omega
  exact Nat.mod_eq_of_lt z

lemma paint_zero (c : Fin 3) : paint c 0=c := by
  apply Fin.ext; rw [raw]; have h := c.isLt; omega

lemma paint_tone (H x : ℤ) : paint (tone H) x = tone (H+2*x) := by
  apply tone_eq.mpr
  have h : ((tone H).val : ℤ)=H%3 := by simp only [tone,Fin.val_ofNat]; omega
  omega

lemma different (c : Fin 3) {a b : ℤ} (s : (a-b).natAbs=1) : paint c a ≠ paint c b := by
  intro h
  have eq := tone_eq.mp h
  change ((c.val:ℤ)+2*a)%3=((c.val:ℤ)+2*b)%3 at eq
  omega

lemma new_value (c d : Fin 3) (a : ℤ) (h : paint c a≠d) :
    ∃ b, (a-b).natAbs=1 ∧ paint c b=d := by
  have dr := d.isLt
  have ne : (paint c a).val ≠ d.val := fun e => h (Fin.ext e)
  rw [raw] at ne
  by_cases e : paint c (a+1)=d
  · exact ⟨a+1,by omega,e⟩
  · have neg : (paint c (a+1)).val ≠ d.val := fun v => e (Fin.ext v)
    rw [raw] at neg
    refine ⟨a-1,by omega,Fin.ext ?_⟩
    rw [raw]
    omega

lemma pair_bounds {c d : Fin 3} (ne : c≠d) {x y : ℤ}
    (a : y≤x+toll c d) (b : x≤y+toll d c) :
    paint c x ≠ paint d y := by
  have hc := c.isLt
  have hd := d.isLt
  have neq : c.val≠d.val := fun h => ne (Fin.ext h)
  intro eq
  have z := tone_eq.mp eq
  change ((c.val:ℤ)+2*x)%3=((d.val:ℤ)+2*y)%3 at z
  have cc : c.val=0 ∨ c.val=1 ∨ c.val=2 := by omega
  have dd : d.val=0 ∨ d.val=1 ∨ d.val=2 := by omega
  rcases cc with e|e|e <;> rcases dd with f|f|f <;>
    first | exact (neq (e.trans f.symm)).elim | (norm_num [toll,e,f] at a b z; omega)

lemma maintain {c d : Fin 3} (ne : c≠d) {a b x y : ℤ}
    (ab : b≤a+toll c d) (ba : a≤b+toll d c)
    (jump : (a=x ∧ (b-y).natAbs≤1) ∨ (b=y ∧ (a-x).natAbs≤1))
    (legal : paint c x ≠ paint d y) : y≤x+toll c d := by
  have hc := c.isLt
  have hd := d.isLt
  have neq : c.val≠d.val := fun h => ne (Fin.ext h)
  have z : ((c.val:ℤ)+2*x)%3 ≠ ((d.val:ℤ)+2*y)%3 := fun e => legal (tone_eq.mpr e)
  rw [ne_eq,Int.emod_eq_emod_iff_emod_sub_eq_zero] at z
  by_contra no
  have off : y=x+toll c d+1 := by omega
  have calcDiff : ((c.val:ℤ)+2*x)-((d.val:ℤ)+2*y) =
      (c.val:ℤ)-d.val-2*(toll c d+1) := by omega
  rw [calcDiff] at z
  have cc : c.val=0 ∨ c.val=1 ∨ c.val=2 := by omega
  have dd : d.val=0 ∨ d.val=1 ∨ d.val=2 := by omega
  rcases cc with e|e|e <;> rcases dd with f|f|f <;>
    first | exact (neq (e.trans f.symm)).elim | norm_num [toll,e,f] at z

lemma zero_allowed (E : V → V → Prop) (F : V → Fin 3) : allowed E F (fun _ => 0) := by
  intro v w _
  change (0:ℤ) ≤ 0+toll (F v) (F w)
  unfold toll
  split <;> omega

lemma allowed_clamp (E : V → V → Prop) (F : V → Fin 3) (a b x : V → ℤ)
    (ha : allowed E F a) (hb : allowed E F b) (hx : allowed E F x) :
    allowed E F (clamp a b x) := by
  intro v w vw
  have a' := ha v w vw
  have b' := hb v w vw
  have x' := hx v w vw
  unfold clamp
  omega

lemma colors_ok {E : V → V → Prop} (sym : ∀ v w, E v w → E w v) {F : V → Fin 3}
    (init : proper E F) {x : V → ℤ} (hx : allowed E F x) :
    proper E (fun v => paint (F v) (x v)) := by
  intro v w vw
  exact pair_bounds (init v w vw) (hx v w vw) (hx w v (sym v w vw))

theorem lift {E : V → V → Prop} (sym : ∀ v w, E v w → E w v) (F : V → Fin 3)
    (f : Nat → V → Fin 3) (t : Nat) (start : f 0=F)
    (good : ∀ j ≤ t, proper E (f j))
    (move : ∀ j<t, ∃ i, f j i ≠ f (j+1) i ∧ ∀ w, w≠i → f j w=f (j+1) w) :
    ∃ x, Path (allowed E F) (fun _ => 0) x t ∧ ∀ v, paint (F v) (x v)=f t v := by
  induction t with
  | zero =>
    exact ⟨_,.nil _ (zero_allowed _ _),fun v => (paint_zero _).trans (congrFun start v).symm⟩
  | succ t ih =>
    obtain ⟨x,path,col⟩ := ih (fun j hj => good j (by omega)) (fun j hj => move j (by omega))
    obtain ⟨i,nei,other⟩ := move t (by omega)
    obtain ⟨b,jump,c⟩ := new_value (F i) (f (t+1) i) (x i) (by rwa [col])
    let y := Function.update x i b
    have yi : y i=b := Function.update_self ..
    have same (v) (h : v≠i) : y v=x v := Function.update_of_ne h ..
    have endcol (v) : paint (F v) (y v)=f (t+1) v := by
      by_cases zv : v=i
      · subst v; rwa [yi]
      · rw [same _ zv,col,other _ zv]
    have old := last path
    have init : proper E F := start ▸ good 0 (by omega)
    have legal : allowed E F y := by
      intro v w vw
      apply maintain (init _ _ vw) (old _ _ vw) (old _ _ (sym _ _ vw)) _ (by
        rw [endcol,endcol]; exact good _ (by omega) _ _ vw)
      by_cases vi : v=i
      · subst v
        have wi : w≠i := fun eq => init _ _ vw (by rw [eq])
        exact Or.inr ⟨(same _ wi).symm,by rw [yi]; omega⟩
      · refine Or.inl ⟨(same _ vi).symm,?_⟩
        by_cases wi : w=i
        · subst w; rw [yi]; omega
        · simp [same _ wi]
    have st : step x y := ⟨i,by rwa [yi],fun w hw => (same w hw).symm⟩
    exact ⟨y,by simpa [Nat.add_comm] using join path (.cons old st (.nil _ legal)),endcol⟩

lemma movie {V : Type} [Fintype V] [DecidableEq V] {S : (V → ℤ) → Prop} {a b : V → ℤ}
    {t : Nat} (path : Path S a b t) : ∃ f : Nat → V → ℤ, f 0=a ∧ f t=b ∧
      (∀ j ≤ t, S (f j)) ∧ (∀ j<t, step (f j) (f (j+1))) := by
  induction path with
  | nil a h => exact ⟨fun _ => a,rfl,rfl,fun _ _ => h,by omega⟩
  | @cons a c b t h st rest ih =>
    obtain ⟨f,f0,ft,good,mv⟩ := ih
    refine ⟨fun j => Nat.casesOn j a f,rfl,ft,?_,?_⟩
    · intro j hj
      cases j with
      | zero => exact h
      | succ j => exact good _ (by omega)
    · intro j hj
      cases j with
      | zero => simpa [f0] using st
      | succ j => exact mv _ (by omega)

end Colors

namespace Host
open Clamp Terminal Finset
variable {n k : Nat}
abbrev P (k : Nat) := Fin (k+1)
def heights (H : Fin n → ℤ) (p : P k → Fin n) (d : P k → ℤ) (i : P k) := H (p i)+2*d i
noncomputable def extend (G : SimpleGraph (Fin n)) (H : Fin n → ℤ) (p : P k → Fin n)
    (d : P k → ℤ) (v : Fin n) := (clip G p (heights H p d) H v-H v)/2
noncomputable def bank (G : SimpleGraph (Fin n)) (p : P k → Fin n) (H : Fin n → ℤ)
    (up : Bool) (i : P k) (v : Fin n) :=
  slack G p (if up then H else (fun v => -H v)) i v
noncomputable def price (G : SimpleGraph (Fin n)) (H : Fin n → ℤ) (p : P k → Fin n)
    (d : P k → ℤ) (up : Bool) (v : Fin n) := univ.sup (fun i =>
      ((if up then d i else -d i) - (bank G p H up i v : ℤ)).toNat)

lemma neg_unit {G : SimpleGraph (Fin n)} {H : Fin n → ℤ} (h : unit G H) :
    unit G (fun v => -H v) := by
  intro v w e
  simpa only [neg_sub_neg,abs_sub_comm] using h w v e.symm

lemma value (G : SimpleGraph (Fin n)) (conn : G.Connected) (H : Fin n → ℤ) (h : unit G H)
    (p : P k → Fin n) (d : P k → ℤ) :
    (fun v => H v+2*extend G H p d v) = clip G p (heights H p d) H := by
  have par := (clip_unit conn p h h (heights H p d) (by intro i; unfold heights; omega) (fun _ => rfl)).2
  funext v
  have q := par v
  unfold extend
  omega

lemma ext_unit (G : SimpleGraph (Fin n)) (conn : G.Connected) (H : Fin n → ℤ) (h : unit G H)
    (p : P k → Fin n) (d : P k → ℤ) : unit G (fun v => H v+2*extend G H p d v) := by
  rw [value G conn H h]
  exact (clip_unit conn p h h _ (by intro i; unfold heights; omega) (fun _ => rfl)).1

lemma ext_at_port (G : SimpleGraph (Fin n)) (conn : G.Connected) (H : Fin n → ℤ)
    (p : P k → Fin n) (d : P k → ℤ) (fit : fits G p (heights H p d)) (i : P k) :
    extend G H p d (p i) = d i := by
  unfold extend
  rw [at_port G conn p _ fit]
  unfold heights; omega

lemma start (G : SimpleGraph (Fin n)) (conn : G.Connected) (H : Fin n → ℤ) (h : unit G H)
    (p : P k → Fin n) (v : Fin n) : extend G H p (fun _ => 0) v = 0 := by
  have a := inside conn h p v
  have eq : heights H p (fun _ => 0) = H ∘ p := by funext i; simp [heights]
  unfold extend clip
  rw [eq]
  omega

lemma mono (G : SimpleGraph (Fin n)) (H : Fin n → ℤ) (p : P k → Fin n)
    (d e : P k → ℤ) (le : d≤e) : extend G H p d ≤ extend G H p e := by
  intro v
  have z (i : P k) : heights H p d i ≤ heights H p e i := by
    have h : d i ≤ e i := le i
    unfold heights
    omega
  have l : lo G p (heights H p d) v ≤ lo G p (heights H p e) v := by
    apply sup'_le
    intro i _
    exact (sub_le_sub_right (z i) _).trans (low_le ..)
  have u : hi G p (heights H p d) v ≤ hi G p (heights H p e) v := by
    apply le_inf'
    intro i _
    exact (le_high G p _ v i).trans (add_le_add_left (z i) _)
  change (min (hi G p (heights H p d) v) (max (lo G p (heights H p d) v) (H v))-H v)/2 ≤
    (min (hi G p (heights H p e) v) (max (lo G p (heights H p e) v) (H v))-H v)/2
  omega

lemma triangles (G : SimpleGraph (Fin n)) (conn : G.Connected) (H : Fin n → ℤ) (h : unit G H)
    (p : P k → Fin n) (i j : P k) (v : Fin n) :
    slack G p H i v ≤ slack G p H i (p j) + slack G p H j v := by
  have a := twice_slack G p H conn h i v
  have b := twice_slack G p H conn h i (p j)
  have c := twice_slack G p H conn h j v
  have t : G.dist (p i) v ≤ G.dist (p i) (p j) + G.dist (p j) v := conn.dist_triangle
  omega

lemma fit_iff (G : SimpleGraph (Fin n)) (conn : G.Connected) (H : Fin n → ℤ) (h : unit G H)
    (p : P k → Fin n) (d : P k → ℤ) :
    fits G p (heights H p d) ↔ ∀ i j, d i-d j ≤ (slack G p H i (p j) : ℤ) := by
  constructor
  · intro fit i j
    have z := (abs_le.mp (fit i j)).2
    have a := twice_slack G p H conn h i (p j)
    unfold heights at z
    omega
  · intro fit i j
    have a := twice_slack G p H conn h i (p j)
    have b := twice_slack G p H conn h j (p i)
    rw [show G.dist (p j) (p i) = G.dist (p i) (p j) from G.dist_comm] at b
    have l := fit i j
    have r := fit j i
    unfold heights
    rw [abs_le]
    omega

lemma ext_cost (G : SimpleGraph (Fin n)) (conn : G.Connected) (H : Fin n → ℤ)
    (h : unit G H) (p : P k → Fin n) (d : P k → ℤ) (fit : fits G p (heights H p d)) (v : Fin n) :
    (extend G H p d v).natAbs = price G H p d true v + price G H p d false v := by
  let Z := heights H p d
  let l := lo G p Z v
  let u := hi G p Z v
  have ordered : l≤u := intervals G conn p Z fit v
  have e : extend G H p d v=(min u (max l (H v))-H v)/2 := rfl
  have up (i : P k) := twice_slack G p H conn h i v
  have dn (i : P k) := twice_slack G p (fun v => -H v) conn (neg_unit h) i v
  have qp : price G H p d true v=((l-H v)/2).toNat := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      have a := up i
      have b : H (p i)+2*d i-G.dist (p i) v ≤ l := low_le G p Z v i
      change (d i - (slack G p H i v : ℤ)).toNat ≤ _
      omega
    · obtain ⟨i,_,eq⟩ := exists_mem_eq_sup' (s:=univ) univ_nonempty (fun i => Z i-(G.dist (p i) v:ℤ))
      have b : l=H (p i)+2*d i-G.dist (p i) v := eq
      have a := up i
      apply le_trans _ (Finset.le_sup (f:=fun i => (d i-(slack G p H i v : ℤ)).toNat) (mem_univ i))
      omega
  have qn : price G H p d false v=((H v-u)/2).toNat := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      have a := dn i
      have b : u ≤ H (p i)+2*d i+G.dist (p i) v := le_high G p Z v i
      change (-d i - (slack G p (fun v => -H v) i v : ℤ)).toNat ≤ _
      omega
    · obtain ⟨i,_,eq⟩ := exists_mem_eq_inf' (s:=univ) univ_nonempty (fun i => Z i+(G.dist (p i) v:ℤ))
      have b : u=H (p i)+2*d i+G.dist (p i) v := eq
      have a := dn i
      apply le_trans _ (Finset.le_sup (f:=fun i => (-d i-(slack G p (fun v => -H v) i v : ℤ)).toNat) (mem_univ i))
      omega
  rw [qp,qn,e]
  have even : (u-H v)%2=0 := by
    obtain ⟨i,_,eq⟩ := exists_mem_eq_inf' (s:=univ) univ_nonempty (fun i => Z i+(G.dist (p i) v:ℤ))
    have b : u=H (p i)+2*d i+G.dist (p i) v := eq
    have a := dn i
    omega
  omega

lemma least (G : SimpleGraph (Fin n)) (conn : G.Connected) (H : Fin n → ℤ) (p : P k → Fin n)
    (x : Fin n → ℤ) (good : unit G (fun v => H v+2*x v)) (v : Fin n) :
    (extend G H p (x ∘ p) v).natAbs ≤ (x v).natAbs := by
  have eq : heights H p (x ∘ p) = (fun v => H v + 2*x v) ∘ p := rfl
  have ib := inside conn good p v
  rw [← eq] at ib
  unfold extend clip
  omega

end Host

namespace Compare
open Host Terminal Clamp Finset
variable {k n m : Nat}

def histogram (A : Host.P k → Fin n → Nat) (z : Host.P k → Nat) :=
  (List.finRange n).countP (fun v => decide (∀ i, A i v=z i))
def matched (A : Host.P k → Fin n → Nat) (D : Host.P k → Fin m → Nat) :=
  ∃ e : Fin n ≃ Fin m, ∀ v i, A i v = D i (e v)

lemma fiber (A : Host.P k → Fin n → Nat) (z : Host.P k → Nat) :
    Fintype.card {v // (fun i => A i v)=z} = histogram A z := by
  classical
  unfold histogram
  rw [Fintype.card_subtype,List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1
  ext v
  simp [funext_iff]

lemma match_of_count (A : Host.P k → Fin n → Nat) (D : Host.P k → Fin m → Nat)
    (eq : ∀ z, histogram A z=histogram D z) : matched A D := by
  classical
  let f (v : Fin n) := fun i => A i v
  let g (v : Fin m) := fun i => D i v
  let E (z : Host.P k → Nat) : {v // f v=z} ≃ {w // g w=z} :=
    Fintype.equivOfCardEq ((fiber A z).trans ((eq z).trans (fiber D z).symm))
  exact ⟨Equiv.ofFiberEquiv E,fun v i => (congrFun (Equiv.ofFiberEquiv_map E v) i).symm⟩

lemma match_symm {A : Host.P k → Fin n → Nat} {D : Host.P k → Fin m → Nat} (h : matched A D) :
    matched D A := by
  obtain ⟨e,eq⟩ := h
  exact ⟨e.symm,fun v i => by simpa using (eq (e.symm v) i).symm⟩

lemma slack_self (G : SimpleGraph (Fin n)) (H : Fin n → ℤ) (p : Host.P k → Fin n) (i : Host.P k) :
    slack G p H i (p i)=0 := by simp [slack]

lemma port_le {A : Host.P k → Fin n → Nat} {D : Host.P k → Fin m → Nat}
    (p : Host.P k → Fin n) (q : Host.P k → Fin m) (mch : matched A D)
    (self : ∀ j, A j (p j)=0) (tri : ∀ i j v, D i v≤D i (q j)+D j v) (i j : Host.P k) :
    A i (p j) ≤ D i (q j) := by
  obtain ⟨e,he⟩ := mch
  have a := tri i j (e (p j))
  rw [← he,← he,self,Nat.add_zero] at a
  exact a

lemma port_eq (G : SimpleGraph (Fin n)) (J : SimpleGraph (Fin m)) (H : Fin n → ℤ) (K : Fin m → ℤ)
    (p : Host.P k → Fin n) (q : Host.P k → Fin m)
    (cg : G.Connected) (cj : J.Connected) (hu : unit G H) (ku : unit J K)
    (eq : matched (slack G p H) (slack J q K)) (i j : Host.P k) :
    slack G p H i (p j) = slack J q K i (q j) :=
  Nat.le_antisymm (port_le p q eq (slack_self G H p) (triangles J cj K ku q) i j)
    (port_le q p (match_symm eq) (slack_self J K q) (triangles G cg H hu p) i j)

lemma transport_fit (G : SimpleGraph (Fin n)) (J : SimpleGraph (Fin m)) (H : Fin n → ℤ) (K : Fin m → ℤ)
    (p : Host.P k → Fin n) (q : Host.P k → Fin m)
    (cg : G.Connected) (cj : J.Connected) (hu : unit G H) (ku : unit J K)
    (eq : matched (slack G p H) (slack J q K)) (d : Host.P k → ℤ) :
    fits G p (heights H p d) ↔ fits J q (heights K q d) := by
  rw [fit_iff G cg H hu,fit_iff J cj K ku]
  simp only [port_eq G J H K p q cg cj hu ku eq]

lemma equal_price (G : SimpleGraph (Fin n)) (J : SimpleGraph (Fin m)) (H : Fin n → ℤ) (K : Fin m → ℤ)
    (p : Host.P k → Fin n) (q : Host.P k → Fin m) (d : Host.P k → ℤ) (up : Bool)
    (eq : matched (bank G p H up) (bank J q K up)) :
    (∑ v, price G H p d up v) = ∑ v, price J K q d up v := by
  obtain ⟨e,he⟩ := eq
  apply Fintype.sum_equiv e
  intro v
  simp only [price,← he]

lemma equal_cost (G : SimpleGraph (Fin n)) (J : SimpleGraph (Fin m)) (H : Fin n → ℤ) (K : Fin m → ℤ)
    (p : Host.P k → Fin n) (q : Host.P k → Fin m)
    (cg : G.Connected) (cj : J.Connected) (hu : unit G H) (ku : unit J K)
    (eq : ∀ up, matched (bank G p H up) (bank J q K up)) (d : Host.P k → ℤ)
    (fit : fits G p (heights H p d)) :
    (∑ v, (extend G H p d v).natAbs) = ∑ v, (extend J K q d v).natAbs := by
  have f := (transport_fit G J H K p q cg cj hu ku (eq true) d).mp fit
  simp only [ext_cost G cg H hu p d fit,ext_cost J cj K ku q d f,Finset.sum_add_distrib,
    equal_price G J H K p q d true (eq true),equal_price G J H K p q d false (eq false)]

end Compare

namespace Glue
open PEqualNP.Outside.L_pcx_623.Lattice Colors Clamp Host Finset
variable {n k m : Nat}
abbrev V (n m : Nat) := Sum (Fin n) (Fin m)
abbrev T (k m : Nat) := Sum (Host.P k) (Fin m)
def plug (p : Host.P k → Fin n) : T k m → V n m := Sum.elim (fun i => .inl (p i)) Sum.inr
def base (H : Fin n → ℤ) (start : T k m → Fin 3) : V n m → Fin 3 :=
  Sum.elim (fun v => Colors.tone (H v)) (fun v => start (.inr v))
def edge (G : SimpleGraph (Fin n)) (p : Host.P k → Fin n) (E : SimpleGraph (T k m)) (a b : V n m) :=
  (∃ v z, G.Adj v z ∧ a=.inl v ∧ b=.inl z) ∨ ∃ i j, E.Adj i j ∧ a=plug p i ∧ b=plug p j
def Test (G : SimpleGraph (Fin n)) (H : Fin n → ℤ) (p : Host.P k → Fin n)
    (E : SimpleGraph (T k m)) (start goal : T k m → Fin 3) (B : Nat) :=
  ∃ t ≤ B, ∃ f : Nat → V n m → Fin 3,
    (∀ v, f 0 (.inl v)=Colors.tone (H v)) ∧
    (∀ i, f 0 (plug p i)=start i ∧ f t (plug p i)=goal i) ∧
    (∀ j ≤ t, (∀ v z, G.Adj v z → f j (.inl v)≠f j (.inl z)) ∧
      ∀ i l, E.Adj i l → f j (plug p i)≠f j (plug p l)) ∧
    ∀ j<t, ∃ v, f j v≠f (j+1) v ∧ ∀ z, z≠v → f j z=f (j+1) z

lemma symmetric (G : SimpleGraph (Fin n)) (p : Host.P k → Fin n) (E : SimpleGraph (T k m)) :
    ∀ a b, edge G p E a b → edge G p E b a := by
  rintro _ _ (⟨i,j,h,rfl,rfl⟩ | ⟨i,j,h,rfl,rfl⟩)
  · exact Or.inl ⟨_,_,h.symm,rfl,rfl⟩
  · exact Or.inr ⟨_,_,h.symm,rfl,rfl⟩

lemma visible_base {p : Host.P k → Fin n} {H : Fin n → ℤ} {s : T k m → Fin 3}
    (hs : ∀ i, Colors.tone (H (p i))=s (.inl i)) (i : T k m) : base H s (plug p i)=s i := by
  cases i with
  | inl i => exact hs i
  | inr => rfl

lemma toll_height {a b : ℤ} (edge : |a-b|=1) :
    2*toll (Colors.tone a) (Colors.tone b)=1+a-b := by
  have va : ((Colors.tone a).val : ℤ)=a%3 := by simp only [Colors.tone,Fin.val_ofNat]; omega
  have vb : ((Colors.tone b).val : ℤ)=b%3 := by simp only [Colors.tone,Fin.val_ofNat]; omega
  rw [abs_eq (by decide : (0:ℤ)≤1)] at edge
  unfold toll
  rw [va,vb]
  split <;> omega

lemma allowed_iff (G : SimpleGraph (Fin n)) (H : Fin n → ℤ) (p : Host.P k → Fin n)
    (E : SimpleGraph (T k m)) (s : T k m → Fin 3) (hu : unit G H)
    (hs : ∀ i, Colors.tone (H (p i))=s (.inl i)) (x : V n m → ℤ) :
    allowed (edge G p E) (base H s) x ↔
      unit G (fun v => H v+2*x (.inl v)) ∧ allowed E.Adj s (x ∘ plug p) := by
  constructor
  · intro hx
    constructor
    · intro v w e
      have a := hx _ _ (Or.inl ⟨v,w,e,rfl,rfl⟩)
      have b := hx _ _ (Or.inl ⟨w,v,e.symm,rfl,rfl⟩)
      change x (.inl w) ≤ x (.inl v) + toll (Colors.tone (H v)) (Colors.tone (H w)) at a
      change x (.inl v) ≤ x (.inl w) + toll (Colors.tone (H w)) (Colors.tone (H v)) at b
      have ta := toll_height (hu v w e)
      have tb := toll_height (hu w v e.symm)
      have diff := (abs_eq (by decide : (0:ℤ)≤1)).mp (hu v w e)
      dsimp only
      apply (abs_eq (by decide : (0:ℤ)≤1)).mpr
      omega
    · intro i j e
      simpa only [Function.comp_apply,visible_base hs] using hx _ _ (Or.inr ⟨i,j,e,rfl,rfl⟩)
  · rintro ⟨host,ex⟩ _ _ (⟨v,w,e,rfl,rfl⟩|⟨i,j,e,rfl,rfl⟩)
    · change x (.inl w) ≤ x (.inl v) + toll (Colors.tone (H v)) (Colors.tone (H w))
      have a := toll_height (hu v w e)
      have b := (abs_eq (by decide : (0:ℤ)≤1)).mp (host v w e)
      dsimp only at b
      omega
    · simpa only [visible_base hs,Function.comp_apply] using ex i j e

lemma reverse {U : Type} [Fintype U] [DecidableEq U] {S : (U → ℤ) → Prop} {a b : U → ℤ} {t : Nat}
    (r : Path S a b t) : Path S b a t := by
  induction r with
  | nil _ h => exact .nil _ h
  | cons h st rest ih =>
    obtain ⟨i,one,others⟩ := st
    have rev := Path.cons (first rest) (show step _ _ from ⟨i,by omega,fun j hj => (others j hj).symm⟩) (.nil _ h)
    simpa [Nat.add_comm] using join ih rev

theorem host_up (G : SimpleGraph (Fin n)) (H a b : Fin n → ℤ) (ext : Fin m → ℤ)
    (S : (V n m → ℤ) → Prop) (ha : Raise.tight G H a) (hb : Raise.tight G H b)
    (ab : a≤b) (safe : ∀ z, a≤z → z≤b → Raise.tight G H z → S (Sum.elim z ext)) :
    ∃ t, Path S (Sum.elim a ext) (Sum.elim b ext) t := by
  generalize eq : Raise.remaining a b=N
  induction N using Nat.strong_induction_on generalizing a with
  | ind N ih =>
    by_cases same : a=b
    · subst a
      exact ⟨0,.nil _ (safe _ le_rfl le_rfl hb)⟩
    obtain ⟨i,less,upper,next⟩ := Raise.choose_raise G H a b ha hb ab same
    have cnt := Raise.amount a b i less
    have inc : a≤Raise.bump a i := by
      intro j
      change a j ≤ a j + (if j=i then 1 else 0)
      split <;> omega
    obtain ⟨t,tail⟩ := ih _ (by omega) _ next upper (fun z l u ok => safe z (inc.trans l) u ok) rfl
    refine ⟨t+1,.cons (safe _ le_rfl ab ha) ⟨.inl i,?_,?_⟩ tail⟩
    · change (a i - Raise.bump a i i).natAbs=1
      simp [Raise.bump]
    · intro j ne
      cases j with
      | inl v =>
        have neq : v≠i := fun e => ne (congrArg Sum.inl e)
        simp [Raise.bump,neq]
      | inr => rfl

theorem bridge (G : SimpleGraph (Fin n)) (H : Fin n → ℤ) (p : Host.P k → Fin n)
    (E : SimpleGraph (T k m)) (s : T k m → Fin 3) (hu : unit G H)
    (hs : ∀ i, Colors.tone (H (p i))=s (.inl i)) (a b : Fin n → ℤ) (ext : Fin m → ℤ)
    (ga : allowed (edge G p E) (base H s) (Sum.elim a ext))
    (gb : allowed (edge G p E) (base H s) (Sum.elim b ext))
    (inc : a≤b) (i : Host.P k) (same : ∀ j, j≠i → a (p j)=b (p j))
    (small : b (p i)≤a (p i)+1) :
    ∃ t, Path (allowed (edge G p E) (base H s)) (Sum.elim a ext) (Sum.elim b ext) t := by
  obtain ⟨ta,ea⟩ := (allowed_iff G H p E s hu hs _).mp ga
  obtain ⟨tb,eb⟩ := (allowed_iff G H p E s hu hs _).mp gb
  apply host_up G H a b ext _ ta tb inc
  intro z lo hi ok
  apply (allowed_iff G H p E s hu hs _).mpr
  refine ⟨ok,?_⟩
  have mid : z (p i)=a (p i) ∨ z (p i)=b (p i) := by
    have l : a (p i) ≤ z (p i) := lo (p i)
    have u : z (p i) ≤ b (p i) := hi (p i)
    omega
  have rest (j : Host.P k) (ne : j≠i) : z (p j)=a (p j) := by
    have l := lo (p j); have u := hi (p j); rw [← same j ne] at u; exact le_antisymm u l
  rcases mid with left|right
  · have eq : (Sum.elim z ext) ∘ plug p = (Sum.elim a ext) ∘ plug p := by
      funext j; cases j with
      | inl j => by_cases e : j=i; exact e ▸ left; exact rest j e
      | inr => rfl
    rwa [eq]
  · have eq : (Sum.elim z ext) ∘ plug p = (Sum.elim b ext) ∘ plug p := by
      funext j; cases j with
      | inl j => by_cases e : j=i; exact e ▸ right; exact (rest j e).trans (same j e)
      | inr => rfl
    rwa [eq]

end Glue

namespace Transfer
open PEqualNP.Outside.L_pcx_623.Lattice Colors Host Clamp Glue Compare
variable {n m r k : Nat}

def ports (p : Host.P k → Fin n) (x : Glue.V n r → ℤ) (i : Host.P k) := x (.inl (p i))
noncomputable def liftTo (J : SimpleGraph (Fin m)) (K : Fin m → ℤ) (p : Host.P k → Fin n)
    (q : Host.P k → Fin m) (x : Glue.V n r → ℤ) : Glue.V m r → ℤ :=
  Sum.elim (extend J K q (ports p x)) (fun v => x (.inr v))

lemma fit_at (G : SimpleGraph (Fin n)) (H : Fin n → ℤ) (p : Host.P k → Fin n)
    (cg : G.Connected) (x : Glue.V n r → ℤ) (ok : unit G (fun v => H v+2*x (.inl v))) :
    fits G p (heights H p (ports p x)) :=
  fun i j => (dist_info cg ok (p i) (p j)).1

lemma visible (J : SimpleGraph (Fin m)) (K : Fin m → ℤ) (p : Host.P k → Fin n) (q : Host.P k → Fin m)
    (cj : J.Connected) (x : Glue.V n r → ℤ) (fit : fits J q (heights K q (ports p x))) :
    liftTo J K p q x ∘ plug q = x ∘ plug p := by
  funext i
  cases i with
  | inl i => exact ext_at_port J cj K q _ fit i
  | inr => rfl

lemma step_map (J : SimpleGraph (Fin m)) (K : Fin m → ℤ) (p : Host.P k → Fin n) (q : Host.P k → Fin m)
    (cj : J.Connected) (ku : unit J K) (inj : Function.Injective p) (E : SimpleGraph (Glue.T k r))
    (s : Glue.T k r → Fin 3) (hs : ∀ i, Colors.tone (K (q i))=s (.inl i))
    (x y : Glue.V n r → ℤ) (st : step x y)
    (fx : fits J q (heights K q (ports p x))) (fy : fits J q (heights K q (ports p y)))
    (ax : allowed (edge J q E) (base K s) (liftTo J K p q x))
    (ay : allowed (edge J q E) (base K s) (liftTo J K p q y)) :
    ∃ t, Path (allowed (edge J q E) (base K s)) (liftTo J K p q x) (liftTo J K p q y) t := by
  obtain ⟨v,one,rest⟩ := st
  cases v with
  | inr v =>
    have eq : ports p x=ports p y := by funext i; exact rest (.inl (p i)) (by simp)
    refine ⟨1,.cons ax ⟨.inr v,one,?_⟩ (.nil _ ay)⟩
    intro j ne
    cases j with
    | inl w => simp [liftTo,eq]
    | inr w => exact rest _ fun e => ne (congrArg Sum.inr (Sum.inr.inj e))
  | inl v =>
    have ext : (fun j : Fin r => y (.inr j)) = (fun j => x (.inr j)) := by
      funext j; exact (rest _ (by simp)).symm
    by_cases recorded : ∃ i, p i=v
    · obtain ⟨i,rfl⟩ := recorded
      have others (j : Host.P k) (ne : j≠i) : ports p x j=ports p y j :=
        rest _ (fun eq => ne (inj (Sum.inl.inj eq)))
      let a := extend J K q (ports p x)
      let b := extend J K q (ports p y)
      let z := fun j : Fin r => x (.inr j)
      have va (j) : a (q j)=ports p x j := ext_at_port J cj K q _ fx j
      have vb (j) : b (q j)=ports p y j := ext_at_port J cj K q _ fy j
      have same (j) (ne : j≠i) : a (q j)=b (q j) := (va j).trans ((others j ne).trans (vb j).symm)
      change (ports p x i-ports p y i).natAbs=1 at one
      have ey : liftTo J K p q y = Sum.elim b z := by unfold liftTo; rw [ext]
      rw [ey] at ay ⊢
      change ∃ t, Path _ (Sum.elim a z) (Sum.elim b z) t
      rcases le_total (ports p x i) (ports p y i) with up|down
      · have inc : ports p x ≤ ports p y := by
          intro j; by_cases e : j=i; exact e ▸ up; exact (others j e).le
        apply bridge J K q E s ku hs a b z ax ay (Host.mono J K q _ _ inc) i same
        rw [va,vb]; omega
      · have dec : ports p y ≤ ports p x := by
          intro j; by_cases e : j=i; exact e ▸ down; exact (others j e).ge
        obtain ⟨t,path⟩ := bridge J K q E s ku hs b a z ay ax (Host.mono J K q _ _ dec) i
          (fun j ne => (same j ne).symm) (by rw [va,vb]; omega)
        exact ⟨t,Glue.reverse path⟩
    · have eq : ports p x=ports p y := by
        funext i; exact rest _ (fun e => recorded ⟨i,Sum.inl.inj e⟩)
      have e : liftTo J K p q x=liftTo J K p q y := by simp [liftTo,eq,ext]
      rw [← e]
      exact ⟨0,.nil _ ax⟩

theorem simulate (G : SimpleGraph (Fin n)) (J : SimpleGraph (Fin m)) (H : Fin n → ℤ) (K : Fin m → ℤ)
    (p : Host.P k → Fin n) (q : Host.P k → Fin m)
    (cg : G.Connected) (cj : J.Connected) (hu : unit G H) (ku : unit J K) (inj : Function.Injective p)
    (equal : ∀ up, matched (bank G p H up) (bank J q K up))
    (colors : ∀ i, Colors.tone (H (p i))=Colors.tone (K (q i)))
    (E : SimpleGraph (Glue.T k r)) (s g : Glue.T k r → Fin 3) (B : Nat) :
    Test G H p E s g B → Test J K q E s g B := by
  rintro ⟨t,budget,f,init,sites,good,moves⟩
  have hs (i : Host.P k) : Colors.tone (H (p i))=s (.inl i) := (init (p i)).symm.trans (sites (.inl i)).1
  have ks (i : Host.P k) : Colors.tone (K (q i))=s (.inl i) := (colors i).symm.trans (hs i)
  let S := allowed (edge G p E) (base H s)
  let T := allowed (edge J q E) (base K s)
  let L : (Glue.V n r → ℤ) → (Glue.V m r → ℤ) := liftTo J K p q
  have f0 : f 0=base H s := by
    funext a; cases a with
    | inl v => exact init v
    | inr v => exact (sites (.inr v)).1
  have orig (l : Nat) (hl : l≤t) : proper (edge G p E) (f l) := by
    rintro _ _ (⟨i,j,h,rfl,rfl⟩|⟨i,j,h,rfl,rfl⟩)
    · exact (good l hl).1 _ _ h
    · exact (good l hl).2 _ _ h
  obtain ⟨x,path,col⟩ := Colors.lift (symmetric G p E) (base H s) f t f0 orig moves
  have xfit (z : Glue.V n r → ℤ) (hz : S z) : fits G p (heights H p (ports p z)) :=
    fit_at G H p cg z ((allowed_iff G H p E s hu hs z).mp hz).1
  have yfit (z : Glue.V n r → ℤ) (hz : S z) : fits J q (heights K q (ports p z)) :=
    (transport_fit G J H K p q cg cj hu ku (equal true) _).mp (xfit z hz)
  have mapgood (z : Glue.V n r → ℤ) (hz : S z) : T (L z) := by
    apply (allowed_iff J K q E s ku ks _).mpr
    refine ⟨ext_unit J cj K ku q _,?_⟩
    rw [visible J K p q cj z (yfit z hz)]
    exact ((allowed_iff G H p E s hu hs z).mp hz).2
  have run {a b : Glue.V n r → ℤ} {j : Nat} (u : Path S a b j) : ∃ l, Path T (L a) (L b) l := by
    induction u with
    | nil a h => exact ⟨0,.nil _ (mapgood a h)⟩
    | cons ha st tail ih =>
      obtain ⟨l,v⟩ := ih
      obtain ⟨l',w⟩ := step_map J K p q cj ku inj E s ks _ _ st (yfit _ ha)
        (yfit _ (first tail)) (mapgood _ ha) (mapgood _ (first tail))
      exact ⟨_,join w v⟩
  have z0 : L (fun _ => 0) = fun _ => 0 := by
    funext a; cases a with
    | inl v => exact Host.start J cj K ku q v
    | inr => rfl
  obtain ⟨l,trans⟩ := run path
  rw [z0] at trans
  have short := shorten (S:=T) (allowed_clamp _ _) trans
  have cost : distance (fun _ => 0) (L x) ≤ distance (fun _ => 0) x := by
    simp only [distance,zero_sub,Int.natAbs_neg,Fintype.sum_sum_type]
    apply Nat.add_le_add_right
    have eq := equal_cost G J H K p q cg cj hu ku equal (ports p x) (xfit _ (last path))
    change (∑ v, (extend J K q (ports p x) v).natAbs) ≤ _
    rw [← eq]
    apply Finset.sum_le_sum
    intro v _
    exact least G cg H p (fun v => x (.inl v)) ((allowed_iff G H p E s hu hs _).mp (last path)).1 v
  have target0 : proper (edge J q E) (base K s) := by
    rintro _ _ (⟨i,j,h,rfl,rfl⟩|⟨i,j,h,rfl,rfl⟩)
    · intro eq
      have mod := Colors.tone_eq.mp eq
      have diff := (abs_eq (by decide : (0:ℤ)≤1)).mp (ku i j h)
      omega
    · rw [visible_base ks,visible_base ks,← (sites i).1,← (sites j).1]
      exact (good 0 (by omega)).2 _ _ h
  obtain ⟨y,y0,yend,valid,one⟩ := movie short
  refine ⟨_,cost.trans ((lower path).trans budget),fun j v => paint (base K s v) (y j v),?_,?_,?_,?_⟩
  · intro v; dsimp only; rw [y0,paint_zero]; rfl
  · intro i
    constructor
    · dsimp only; rw [y0,paint_zero,visible_base ks]
    · dsimp only; rw [yend,visible_base ks]
      have ep := congrFun (visible J K p q cj x (yfit _ (last path))) i
      change L x (plug q i)=x (plug p i) at ep
      rw [ep,← visible_base hs i,col,(sites i).2]
  · intro j hj
    have ok := colors_ok (symmetric J q E) target0 (valid j hj)
    exact ⟨fun v w vw => ok _ _ (Or.inl ⟨v,w,vw,rfl,rfl⟩),
      fun i l il => ok _ _ (Or.inr ⟨i,l,il,rfl,rfl⟩)⟩
  · intro j hj
    obtain ⟨i,vi,rest⟩ := one j hj
    exact ⟨i,different _ vi,fun w hw => congrArg _ (rest _ hw)⟩

end Transfer

namespace Probe
open Glue Clamp Compare Host Finset
variable {n k m : Nat}

def link {W : Type} (p : Host.P k → Fin n) : Host.P k ⊕ W → Fin n ⊕ W :=
  Sum.elim (fun i => .inl (p i)) Sum.inr

def query {W : Type} (G : SimpleGraph (Fin n)) (H : Fin n → ℤ) (p : Host.P k → Fin n)
    (E : SimpleGraph (Host.P k ⊕ W)) (s g : Host.P k ⊕ W → Fin 3) (B : Nat) :=
  ∃ t ≤ B, ∃ f : Nat → Fin n ⊕ W → Fin 3, (∀ v, f 0 (.inl v)=Colors.tone (H v)) ∧
    (∀ i, f 0 (link p i)=s i ∧ f t (link p i)=g i) ∧
    (∀ j ≤ t, (∀ v z, G.Adj v z → f j (.inl v)≠f j (.inl z)) ∧
      ∀ i l, E.Adj i l → f j (link p i)≠f j (link p l)) ∧
    ∀ j<t, ∃ v, f j v≠f (j+1) v ∧ ∀ z, z≠v → f j z=f (j+1) z

def experiments (G : SimpleGraph (Fin n)) (H : Fin n → ℤ) (p : Host.P k → Fin n)
    (J : SimpleGraph (Fin m)) (K : Fin m → ℤ) (q : Host.P k → Fin m) :=
  ∀ r (E : SimpleGraph (Glue.T k r)) s g B, Glue.Test G H p E s g B ↔ Glue.Test J K q E s g B

def rename {A W W' : Type} (e : W ≃ W') : A ⊕ W ≃ A ⊕ W' := Equiv.sumCongr (Equiv.refl _) e

lemma link_name {W W' : Type} (e : W ≃ W') (p : Host.P k → Fin n) (i : Host.P k ⊕ W) :
    rename e (link p i) = link p (rename e i) := by cases i <;> rfl

lemma change_names {W U : Type} (e : W ≃ U) (G : SimpleGraph (Fin n)) (H : Fin n → ℤ)
    (p : Host.P k → Fin n) (E : SimpleGraph (Host.P k ⊕ W)) (D : SimpleGraph (Host.P k ⊕ U))
    (s g : Host.P k ⊕ W → Fin 3) (s' g' : Host.P k ⊕ U → Fin 3) (B : Nat)
    (edges : ∀ i j, D.Adj (rename e i) (rename e j) → E.Adj i j)
    (init : ∀ i, s' (rename e i)=s i) (fin : ∀ i, g' (rename e i)=g i) :
    query G H p E s g B → query G H p D s' g' B := by
  rintro ⟨t,lim,f,host,sites,ok,mv⟩
  let a : Fin n ⊕ W ≃ Fin n ⊕ U := rename e
  let d : Host.P k ⊕ W ≃ Host.P k ⊕ U := rename e
  have atSite (i : Host.P k ⊕ W) : a.symm (link p (d i))=link p i := by
    rw [← link_name]; exact a.symm_apply_apply _
  refine ⟨t,lim,fun j v => f j (a.symm v),host,?_,?_,?_⟩
  · intro i; obtain ⟨v,rfl⟩ := d.surjective i
    dsimp only
    rw [atSite,init,fin]; exact sites v
  · intro j hj
    refine ⟨(ok j hj).1,?_⟩
    intro v w ed; obtain ⟨i,rfl⟩ := d.surjective v; obtain ⟨l,rfl⟩ := d.surjective w
    dsimp only
    rw [atSite,atSite]; exact (ok j hj).2 i l (edges i l ed)
  · intro j hj; obtain ⟨i,diff,same⟩ := mv j hj
    refine ⟨a i,by simpa using diff,?_⟩
    intro w ne; apply same; exact fun h => ne (a.symm_apply_eq.mp h)

lemma arbitrary {G : SimpleGraph (Fin n)} {J : SimpleGraph (Fin m)} {H : Fin n → ℤ} {K : Fin m → ℤ}
    {p : Host.P k → Fin n} {q : Host.P k → Fin m} (all : experiments G H p J K q)
    {W : Type} [Fintype W] (E : SimpleGraph (Host.P k ⊕ W)) (s g : Host.P k ⊕ W → Fin 3) (B : Nat) :
    query G H p E s g B ↔ query J K q E s g B := by
  classical
  let e := Fintype.equivFin W
  let d : Host.P k ⊕ W ≃ _ := rename e
  let D := E.comap d.symm
  have iso {a : Nat} (F : SimpleGraph (Fin a)) (A : Fin a → ℤ) (p' : Host.P k → Fin a) :
      query F A p' E s g B ↔ Glue.Test F A p' D (s ∘ d.symm) (g ∘ d.symm) B := by
    constructor
    · apply change_names e
      · intro i j h; change E.Adj (d.symm (d i)) (d.symm (d j)) at h; simpa using h
      · intro i; exact congrArg s (d.symm_apply_apply i)
      · intro i; exact congrArg g (d.symm_apply_apply i)
    · apply change_names e.symm
      · intro i j h; exact h
      · intro i; rfl
      · intro i; rfl
  exact (iso G H p).trans ((all _ _ _ _ _).trans (iso J K q).symm)

def invert (c : Fin 3) := Colors.tone (-(c.val:ℤ))
lemma invert_tone (a : ℤ) : invert (Colors.tone a)=Colors.tone (-a) := by
  apply Colors.tone_eq.mpr
  have h : ((Colors.tone a).val : ℤ)=a%3 := by simp only [Colors.tone,Fin.val_ofNat]; omega
  rw [h]
  omega

lemma involution (c : Fin 3) : invert (invert c)=c := by
  have e := invert_tone (-(c.val:ℤ))
  change invert (Colors.tone (-(c.val:ℤ)))=c
  rw [e,neg_neg]
  apply Fin.ext; simp only [Colors.tone,Fin.val_ofNat]; have h := c.isLt; omega

lemma reflect {G : SimpleGraph (Fin n)} {H : Fin n → ℤ} {p : Host.P k → Fin n}
    {E : SimpleGraph (Glue.T k m)} {s g : Glue.T k m → Fin 3} {B : Nat} :
    Glue.Test G H p E s g B → Glue.Test G (fun v => -H v) p E (invert ∘ s) (invert ∘ g) B := by
  rintro ⟨t,lim,f,host,ends,ok,mv⟩
  have injective := (show Function.LeftInverse invert invert from involution).injective
  refine ⟨t,lim,fun t v => invert (f t v),fun v => (congrArg invert (host v)).trans (invert_tone _),
    fun i => ⟨congrArg invert (ends i).1,congrArg invert (ends i).2⟩,?_,?_⟩
  · intro j hj; exact ⟨fun v w e => injective.ne ((ok j hj).1 v w e),fun i l e => injective.ne ((ok j hj).2 i l e)⟩
  · intro j hj; obtain ⟨i,h,rest⟩ := mv _ hj
    exact ⟨i,injective.ne h,fun w ne => congrArg invert (rest w ne)⟩

lemma reflected {G : SimpleGraph (Fin n)} {J : SimpleGraph (Fin m)} {H : Fin n → ℤ} {K : Fin m → ℤ}
    {p : Host.P k → Fin n} {q : Host.P k → Fin m} (all : experiments G H p J K q) :
    experiments G (fun v => -H v) p J (fun v => -K v) q := by
  intro r E s g B
  have inv (h : Glue.T k r → Fin 3) : invert ∘ (invert ∘ h) = h := funext fun i => involution (h i)
  constructor
  · intro pos
    have a := reflect pos
    simp only [neg_neg] at a
    have b := reflect ((all _ _ _ _ _).mp a)
    simpa only [inv] using b
  · intro pos
    have a := reflect pos
    simp only [neg_neg] at a
    have b := reflect ((all _ _ _ _ _).mpr a)
    simpa only [inv] using b

end Probe

namespace Probe
open PhysicalTest
variable {k n M : Nat}
abbrev extra (k M : Nat) := (Host.P k × Fin M) ⊕ Fin 3
abbrev labels (k M : Nat) := Host.P k ⊕ extra k M

def marker (i : Host.P k) (j : Fin (M+1)) : labels k M := site id i j
def palette (c : Fin 3) : labels k M := pal c
def level : labels k M → Nat := Sum.elim (fun _ => 0) (Sum.elim (fun ij => ij.2.val+1) (fun _ => 0))

lemma level_marker (i : Host.P k) (j : Fin (M+1)) : level (marker i j)=j.val := by
  cases j using Fin.cases <;> rfl

lemma disjoint (i : Host.P k) (j : Fin (M+1)) (c : Fin 3) : marker i j ≠ palette c := by
  cases j using Fin.cases <;> simp [marker,palette,site,pal]

lemma in_host (p : Host.P k → Fin n) (i : Host.P k) (j : Fin (M+1)) :
    link p (marker i j)=site p i j := by cases j using Fin.cases <;> rfl

def relation (F : Host.P k → Fin 3) (M : Nat) (v w : labels k M) :=
  (∃ i, ∃ j : Fin M, v=marker i j.castSucc ∧ w=marker i j.succ) ∨
  (∃ c d, c≠d ∧ v=palette c ∧ w=palette d) ∨
  ∃ i c, c≠tint (F i) M ∧ v=marker i (Fin.last M) ∧ w=palette c

lemma loopless (F : Host.P k → Fin 3) (v w : labels k M) (h : relation F M v w) : v≠w := by
  rcases h with ⟨i,j,rfl,rfl⟩|⟨c,d,ne,rfl,rfl⟩|⟨i,c,_,rfl,rfl⟩
  · intro eq; have e := congrArg level eq; rw [level_marker,level_marker] at e; simp at e
  · simpa [palette,pal] using ne
  · exact disjoint i (Fin.last M) c

def coloring (F : Host.P k → Fin 3) (s : Host.P k → Nat) : labels k M → Fin 3 :=
  let c := fun i (j : Nat) => tint (F i) (j + 2*(s i-j))
  Sum.elim (fun i => c i 0) (Sum.elim (fun ij => c ij.1 (ij.2.val+1)) id)

lemma at_marker (F : Host.P k → Fin 3) (s : Host.P k → Nat) (i : Host.P k) (j : Fin (M+1)) :
    coloring F s (marker i j) = tint (F i) (j.val+2*(s i-j.val)) := by
  cases j using Fin.cases <;> rfl

lemma prescribing (p : Host.P k → Fin n) (F : Host.P k → Fin 3) (s : Host.P k → Nat)
    (f : PhysicalTest.T n k M → Fin 3) :
    (∀ i, f (link p i)=coloring F s i) ↔ (∀ c, f (pal c)=c) ∧
    ∀ i j, f (site p i j)=tint (F i) (j.val+2*(s i-j.val)) := by
  constructor
  · intro h
    refine ⟨fun c => h (palette c),?_⟩
    intro i j; rw [← in_host p i j,h,at_marker]
  · rintro ⟨palEq,sites⟩ (i | (⟨i,j⟩|c))
    · exact sites i 0
    · exact sites i j.succ
    · exact palEq c

lemma legal (G : SimpleGraph (Fin n)) (p : Host.P k → Fin n) (F : Fin n → Fin 3)
    (f : PhysicalTest.T n k M → Fin 3) :
    ((∀ v w, G.Adj v w → f (.inl v)≠f (.inl w)) ∧
      ∀ i j, (SimpleGraph.fromRel (relation (F ∘ p) M)).Adj i j → f (link p i)≠f (link p j)) ↔
      PhysicalTest.Good G p F f := by
  constructor
  · rintro ⟨host,ext⟩
    have directed (i j) (h : relation (F ∘ p) M i j) := ext i j ⟨loopless _ _ _ h,Or.inl h⟩
    refine ⟨host,?_,?_,?_⟩
    · intro i j
      simpa only [in_host] using directed (marker i j.castSucc) (marker i j.succ) (Or.inl ⟨i,j,rfl,rfl⟩)
    · intro c d ne
      exact directed (palette c) (palette d) (Or.inr (Or.inl ⟨c,d,ne,rfl,rfl⟩))
    · intro i c ne
      change f (site p i (Fin.last M)) ≠ f (link p (palette c))
      simpa only [in_host] using directed (marker i (Fin.last M)) (palette c)
        (Or.inr (Or.inr ⟨i,c,ne,rfl,rfl⟩))
  · rintro ⟨host,path,palEq,tip⟩
    refine ⟨host,?_⟩
    have directed (i j) (h : relation (F ∘ p) M i j) : f (link p i) ≠ f (link p j) := by
      rcases h with ⟨i,j,rfl,rfl⟩|⟨c,d,ne,rfl,rfl⟩|⟨i,c,ne,rfl,rfl⟩
      · rw [in_host,in_host]; exact path i j
      · exact palEq c d ne
      · rw [in_host]; exact tip i c ne
    rintro i j ⟨_,e|e⟩
    · exact directed _ _ e
    · exact (directed _ _ e).symm

lemma experiment (G : SimpleGraph (Fin n)) (H : Fin n → ℤ) (p : Host.P k → Fin n)
    (s : Host.P k → Nat) (M B : Nat) :
    let F := fun i => PhysicalTest.tone (H (p i))
    query G H p (SimpleGraph.fromRel (relation F M)) (coloring F (fun _ => 0)) (coloring F s) B ↔
      PhysicalTest.Test M G p (fun v => PhysicalTest.tone (H v)) s B := by
  intro F
  constructor
  · rintro ⟨t,lim,f,init,ends,good,mv⟩
    obtain ⟨pal0,beg⟩ := (prescribing p F (fun _ => 0) (f 0)).mp (fun i => (ends i).1)
    obtain ⟨pal1,fin⟩ := (prescribing p F s (f t)).mp (fun i => (ends i).2)
    exact ⟨t,lim,f,init,fun c => ⟨pal0 c,pal1 c⟩,fun i j => ⟨by simpa using beg i j,fin i j⟩,
      fun j hj => (legal G p _ _).mp (good j hj),mv⟩
  · rintro ⟨t,lim,f,init,palEq,sites,good,mv⟩
    have a := (prescribing p F (fun _ => 0) (f 0)).mpr
      ⟨fun c => (palEq c).1,fun i j => by simpa using (sites i j).1⟩
    have b := (prescribing p F s (f t)).mpr ⟨fun c => (palEq c).2,fun i j => (sites i j).2⟩
    exact ⟨t,lim,f,init,fun i => ⟨a i,b i⟩,fun j hj => (legal G p _ _).mpr (good j hj),mv⟩

end Probe

-- The finite-difference counting identities below are adapted from Yu TIAN's L-pcx-631.
namespace Counts
variable {n k : Nat}
abbrev V (n : Nat) := Fin n
abbrev P (k : Nat) := Fin (k+1)
abbrev Bank (n k : Nat) := P k → V n → Nat

def fit (p : P k → V n) (A : Bank n k) (s : P k → Nat) :=
  ∀ i j, s i ≤ s j + A i (p j)
def height (A : Bank n k) (s : P k → Nat) (x : V n) :=
  Finset.univ.sup (fun i => s i - A i x)
def camp (A : Bank n k) (s : P k → Nat) := ∑ x, height A s x
def tails (s : P k → Nat) := ∑ i, s i*(s i-1)/2
def pays (p : P k → V n) (A : Bank n k) (s : P k → Nat) (B : Nat) :=
  fit p A s ∧ camp A s + tails s ≤ B
def hull (p : P k → V n) (A : Bank n k) (s : P k → Nat) (i : P k) :=
  height A s (p i)

theorem height_le (A : Bank n k) (s : P k → Nat) (x : V n) (t : Nat) :
    height A s x ≤ t ↔ ∀ i, s i ≤ t+A i x := by
  simp only [height,Finset.sup_le_iff,Finset.mem_univ,true_implies]
  exact forall_congr' fun i => by omega

theorem sh_le_height (A : Bank n k) (s : P k → Nat) (x : V n) (i : P k) :
    s i ≤ height A s x + A i x := (height_le A s x _).mp le_rfl i

def cell (A : Bank n k) (I : Finset (P k)) (s : P k → Nat) (x : V n) : Prop :=
  (∀ i, s i ≤ A i x) ∧ ∀ i ∈ I, s i = A i x
noncomputable def num (A : Bank n k) (I : Finset (P k)) (s : P k → Nat) : Nat := by
  classical exact ∑ x, if cell A I s x then 1 else 0

theorem tail_identity (A : Bank n k) (s : P k → Nat) :
    camp A s + num A ∅ s = camp A (fun i => s i-1) + n := by
  classical
  let t (i : P k) := s i-1
  have point (x : V n) : height A s x+(if cell A ∅ s x then 1 else 0) = height A t x+1 := by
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
  simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
     smul_eq_mul,mul_one, camp, num,t] using ht

theorem split_num (A : Bank n k) (I : Finset (P k)) (i : P k) (hi : i ∉ I) (s : P k → Nat) :
    num A (insert i I) s + num A I (fun j => if j=i then s j + 1 else s j) = num A I s := by
  classical
  let t (j : P k) := if j=i then s j+1 else s j
  have point (x : V n) :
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

theorem fiber_num (A : Bank n k) (s : P k → Nat) :
    num A Finset.univ s = Fintype.card { x : V n // (fun i => A i x) = s } := by
  classical
  unfold num
  rw [Fintype.card_subtype,Finset.sum_boole]
  apply congrArg Finset.card
  ext x
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,cell, true_implies,funext_iff]
  constructor
  · exact fun h i => (h.2 i).symm
  · exact fun h => ⟨fun i => (h i).symm.le,fun i => (h i).symm⟩

end Counts

namespace Counts
open Finset
variable {n m k : Nat}

def regular (p : P k → V n) (A : Bank n k) :=
  (∀ i, A i (p i)=0) ∧ ∀ i j v, A i v≤A i (p j)+A j v

def sameTests (p : P k → V n) (q : P k → V m) (A : Bank n k) (D : Bank m k) :=
  ∀ s B, pays p A s B ↔ pays q D s B

lemma fits_same {p : P k → V n} {q : P k → V m} {A : Bank n k} {D : Bank m k}
    (same : sameTests p q A D) (s : P k → Nat) : fit p A s ↔ fit q D s := by
  constructor
  · intro h; exact ((same s _).mp ⟨h,le_rfl⟩).1
  · intro h; exact ((same s _).mpr ⟨h,le_rfl⟩).1

lemma port_bound {p : P k → V n} {q : P k → V m} {A : Bank n k} {D : Bank m k}
    (reg : regular p A) (same : ∀ s,fit p A s → fit q D s) (i j : P k) :
    A i (p j) ≤ D i (q j) := by
  let s := fun k => A k (p j)
  have h : fit p A s := by
    intro a b
    exact (reg.2 a b (p j)).trans (by simp [s,Nat.add_comm])
  simpa [s,reg.1] using same s h i j

lemma hull_ok (p : P k → V n) (A : Bank n k) (reg : regular p A) (s : P k → Nat) :
    fit p A (hull p A s) ∧ ∀ v, height A (hull p A s) v=height A s v := by
  constructor
  · intro i j; apply (height_le ..).mpr; intro a
    have d := reg.2 a i (p j)
    have x := sh_le_height A s (p j) a
    unfold hull
    omega
  · intro v
    apply Nat.le_antisymm
    · apply (height_le ..).mpr
      intro i; apply (height_le ..).mpr
      intro j
      have a := reg.2 j i v
      have z := sh_le_height A s v j
      omega
    · apply (height_le ..).mpr
      intro i
      have h : s i≤hull p A s i := by simpa [hull,reg.1] using sh_le_height A s (p i) i
      have a := sh_le_height A (hull p A s) v i
      omega

lemma all_costs {p : P k → V n} {q : P k → V m} {A : Bank n k} {D : Bank m k}
    (ra : regular p A) (rd : regular q D) (eq : sameTests p q A D) (s : P k → Nat) :
    camp A s=camp D s := by
  have ports (i j : P k) : A i (p j)=D i (q j) := Nat.le_antisymm
    (port_bound ra (fun s => (fits_same eq s).mp) i j) (port_bound rd (fun s => (fits_same eq s).mpr) i j)
  have h : hull p A s=hull q D s := by funext j; simp only [hull,height,ports]
  obtain ⟨a,ea⟩ := hull_ok p A ra s
  obtain ⟨b,eb⟩ := hull_ok q D rd s
  rw [← h] at b eb
  have v := ((eq _ _).mp ⟨a,le_rfl⟩).2
  have w := ((eq _ _).mpr ⟨b,le_rfl⟩).2
  have ac : camp A (hull p A s)=camp A s := sum_congr rfl (fun i _ => ea i)
  have dc : camp D (hull p A s)=camp D s := sum_congr rfl (fun i _ => eb i)
  omega

lemma recover (A : Bank n k) (D : Bank m k) (same : ∀ s, camp A s=camp D s)
    (z : P k → Nat) : Compare.histogram A z=Compare.histogram D z := by
  classical
  let bound := max (univ.sup (A 0)) (univ.sup (D 0)) + 1
  let big := fun _ : P k => bound
  have empty {l : Nat} (F : Bank l k) (b : ∀ v,F 0 v<bound) : num F ∅ big=0 := by
    apply sum_eq_zero
    intro v _
    have no : ¬ cell F ∅ big v := fun h => (b v).not_ge (h.1 0)
    simp [no]
  have a := tail_identity A big
  have d := tail_identity D big
  rw [empty A (fun v => by have h := Finset.le_sup (f:=A 0) (mem_univ v); unfold bound; omega),Nat.add_zero,
    same,same] at a
  rw [empty D (fun v => by have h := Finset.le_sup (f:=D 0) (mem_univ v); unfold bound; omega),Nat.add_zero] at d
  have dim : n=m := by omega
  have cells (I : Finset (P k)) : ∀ s, num A I s=num D I s := by
    induction I using Finset.induction_on with
    | empty =>
      intro s
      have ha := tail_identity A s
      have hd := tail_identity D s
      rw [same,same] at ha
      omega
    | @insert i I hi ih =>
      intro s
      have a := split_num A I i hi s
      have b := split_num D I i hi s
      rw [ih,ih] at a
      omega
  rw [← Compare.fiber,← Compare.fiber,← fiber_num,← fiber_num]
  exact cells _ z

lemma observe {G : SimpleGraph (Fin n)} {J : SimpleGraph (Fin m)} {H : Fin n → ℤ} {K : Fin m → ℤ}
    {p : Host.P k → Fin n} {q : Host.P k → Fin m} (cg : G.Connected) (cj : J.Connected)
    (hu : Clamp.unit G H) (ku : Clamp.unit J K) (cols : ∀ i, Colors.tone (H (p i))=Colors.tone (K (q i)))
    (all : Probe.experiments G H p J K q) : sameTests p q (Terminal.slack G p H) (Terminal.slack J q K) := by
  intro s B
  let M := (Finset.univ.sup s)+1
  have hs (i) : s i≤M := (Finset.le_sup (f:=s) (mem_univ i)).trans (Nat.le_succ _)
  let F := fun i => PhysicalTest.tone (H (p i))
  have eq : F=(fun i => PhysicalTest.tone (K (q i))) := funext cols
  have left := Probe.experiment G H p s M B
  have right := Probe.experiment J K q s M B
  change Probe.query G H p (SimpleGraph.fromRel (Probe.relation F M)) (Probe.coloring F (fun _ => 0))
    (Probe.coloring F s) B ↔ _ at left
  have both := Probe.arbitrary all (SimpleGraph.fromRel (Probe.relation F M))
    (Probe.coloring F (fun _ => 0)) (Probe.coloring F s) B
  rw [eq] at both
  rw [eq] at left
  have phys := left.symm.trans (both.trans right)
  have equiv {l : Nat} (T : SimpleGraph (Fin l)) (A : Fin l → ℤ) (v : P k → Fin l)
      (ct : T.Connected) (ut : Clamp.unit T A) :
      PhysicalTest.Test M T v (PhysicalTest.tone ∘ A) s B ↔ pays v (Terminal.slack T v A) s B := by
    rw [Terminal.optimized T v A ct ut s hs B]
    apply and_congr_left'
    have f := Host.fit_iff T ct A ut v (fun j => (s j : ℤ))
    apply f.trans
    unfold fit
    exact forall_congr' fun i => forall_congr' fun j => by omega
  exact (equiv G H p cg hu).symm.trans (phys.trans (equiv J K q cj ku))

lemma from_experiments {G : SimpleGraph (Fin n)} {J : SimpleGraph (Fin m)} {H : Fin n → ℤ} {K : Fin m → ℤ}
    {p : Host.P k → Fin n} {q : Host.P k → Fin m} (cg : G.Connected) (cj : J.Connected)
    (hu : Clamp.unit G H) (ku : Clamp.unit J K) (cols : ∀ i, Colors.tone (H (p i))=Colors.tone (K (q i)))
    (all : Probe.experiments G H p J K q) (z : Host.P k → Nat) :
    Compare.histogram (Terminal.slack G p H) z=Compare.histogram (Terminal.slack J q K) z := by
  apply recover
  apply all_costs (p:=p) (q:=q)
  · exact ⟨Compare.slack_self G H p,Host.triangles G cg H hu p⟩
  · exact ⟨Compare.slack_self J K q,Host.triangles J cj K ku q⟩
  · exact observe cg cj hu ku cols all

end Counts

namespace Endpoint
open Clamp Host Compare Probe
variable {n m k : Nat}

noncomputable def label (G : SimpleGraph (Fin n)) (H : Fin n → ℤ) (p : Host.P k → Fin n)
    (up : Bool) (i : Host.P k) (v : Fin n) :=
  (((G.dist (p i) v : ℤ)+(if up then H v-H (p i) else H (p i)-H v))/2).toNat

lemma labels (G : SimpleGraph (Fin n)) (H : Fin n → ℤ) (p : Host.P k → Fin n) (up : Bool) :
    label G H p up = bank G p H up := by
  funext i v
  cases up <;> simp only [label,bank,Terminal.slack,Bool.false_eq_true,ite_false,ite_true]
  all_goals congr 2 <;> ring

theorem characterization (G : SimpleGraph (Fin n)) (J : SimpleGraph (Fin m)) (H : Fin n → ℤ)
    (K : Fin m → ℤ) (p : Host.P k → Fin n) (q : Host.P k → Fin m)
    (cg : G.Connected) (cj : J.Connected) (ip : Function.Injective p) (iq : Function.Injective q)
    (hu : unit G H) (ku : unit J K) (cols : ∀ i,Colors.tone (H (p i))=Colors.tone (K (q i))) :
    (∀ up z, histogram (label G H p up) z=histogram (label J K q up) z) ↔ experiments G H p J K q := by
  simp only [labels]
  constructor
  · intro hist
    have eq (up : Bool) := match_of_count _ _ (hist up)
    intro r E s g B
    exact ⟨Transfer.simulate G J H K p q cg cj hu ku ip eq cols E s g B,
      Transfer.simulate J G K H q p cj cg ku hu iq (fun up => match_symm (eq up))
        (fun i => (cols i).symm) E s g B⟩
  · intro all up z
    cases up with
    | true => exact Counts.from_experiments cg cj hu ku cols all z
    | false =>
      have refl (i) : Colors.tone (-H (p i))=Colors.tone (-K (q i)) := by
        rw [← invert_tone,← invert_tone,cols]
      exact Counts.from_experiments cg cj (neg_unit hu) (neg_unit ku) refl (reflected all) z

end Endpoint


def encode {m : ℕ} : Sum (Fin 1) (Fin m) → Option (Fin m)
  | .inl _ => none
  | .inr v => some v

def decode {m : ℕ} : Option (Fin m) → Sum (Fin 1) (Fin m)
  | none => .inl 0
  | some v => .inr v

lemma forall_option {α : Type*} (p : Option α → Prop) :
    (∀ i, p i) ↔ p none ∧ ∀ v, p (some v) := by
  constructor
  · intro h; exact ⟨h none, fun v => h (some v)⟩
  · rintro ⟨hn, hs⟩ (_ | v)
    · exact hn
    · exact hs v

noncomputable def optionTest {n m : ℕ} (G : SimpleGraph (Fin n)) (o : Fin n)
    (H : Fin n → ℤ) (E : SimpleGraph (Option (Fin m)))
    (c goal : Option (Fin m) → Fin 3) (B : ℕ) :=
  let port : Option (Fin m) → Sum (Fin n) (Fin m) := fun i => i.elim (.inl o) Sum.inr
  ∃ t ≤ B, ∃ f : ℕ → Sum (Fin n) (Fin m) → Fin 3,
    (∀ v, f 0 (.inl v) = Fin.ofNat 3 (((H v) % 3).toNat)) ∧
    (∀ i, f 0 (port i) = c i ∧ f t (port i) = goal i) ∧
    (∀ s ≤ t, (∀ v w, G.Adj v w → f s (.inl v) ≠ f s (.inl w)) ∧
      ∀ i j, E.Adj i j → f s (port i) ≠ f s (port j)) ∧
    ∀ s < t, ∃ v, f s v ≠ f (s+1) v ∧ ∀ w, w ≠ v → f s w = f (s+1) w

lemma rename_test {n m : ℕ} (G : SimpleGraph (Fin n)) (o : Fin n) (H : Fin n → ℤ)
    (E : SimpleGraph (Option (Fin m))) (c g : Option (Fin m) → Fin 3) (B : ℕ) :
    Glue.Test G H (fun _ : Fin 1 => o) (E.comap encode) (c ∘ encode) (g ∘ encode) B ↔
      optionTest G o H E c g B := by
  simp [Glue.Test, optionTest, Glue.plug, Host.P, Colors.tone, encode,
    Function.comp_def, Fin.forall_fin_one, forall_option]

lemma rename_back {n m : ℕ} (G : SimpleGraph (Fin n)) (o : Fin n) (H : Fin n → ℤ)
    (E : SimpleGraph (Sum (Fin 1) (Fin m))) (c g : Sum (Fin 1) (Fin m) → Fin 3) (B : ℕ) :
    optionTest G o H (E.comap decode) (c ∘ decode) (g ∘ decode) B ↔
      Glue.Test G H (fun _ : Fin 1 => o) E c g B := by
  simp [Glue.Test, optionTest, Glue.plug, Host.P, Colors.tone, decode,
    Function.comp_def, Fin.forall_fin_one, forall_option]

lemma root_start {n m : ℕ} (G : SimpleGraph (Fin n)) (o : Fin n) (H : Fin n → ℤ)
    (hz : H o = 0) (E : SimpleGraph (Sum (Fin 1) (Fin m)))
    (c g : Sum (Fin 1) (Fin m) → Fin 3) (B : ℕ)
    (h : Glue.Test G H (fun _ : Fin 1 => o) E c g B) : c (.inl 0) = 0 := by
  obtain ⟨t, ht, f, host, sites, good, moves⟩ := h
  have hh := (host o).symm.trans (sites (.inl 0)).1
  simpa [Colors.tone, hz] using hh.symm
end PEqualNP.Outside.L_pcx_623

theorem PEqualNP.Outside.L_pcx_623 : ∀ (n₁ n₂ : ℕ) (G₁ : SimpleGraph (Fin n₁)) (G₂ : SimpleGraph (Fin n₂))
  (o₁ : Fin n₁) (o₂ : Fin n₂) (H₁ : Fin n₁ → ℤ) (H₂ : Fin n₂ → ℤ),
  G₁.Connected → G₂.Connected → H₁ o₁ = 0 → H₂ o₂ = 0 →
  (∀ v w, G₁.Adj v w → |H₁ v - H₁ w| = 1) →
  (∀ v w, G₂.Adj v w → |H₂ v - H₂ w| = 1) →
  let count := fun (n : ℕ) (G : SimpleGraph (Fin n)) (o : Fin n)
    (H : Fin n → ℤ) (up : Bool) (k : ℕ) =>
    (List.finRange n).countP (fun v => decide
      ((((G.dist o v : ℤ) + (if up then H v else -(H v))) / 2).toNat = k))
  let test := fun (n : ℕ) (G : SimpleGraph (Fin n)) (o : Fin n)
    (H : Fin n → ℤ) (m : ℕ) (E : SimpleGraph (Option (Fin m)))
    (c goal : Option (Fin m) → Fin 3) (B : ℕ) =>
    let port : Option (Fin m) → Sum (Fin n) (Fin m) :=
      fun i => i.elim (Sum.inl o) Sum.inr
    ∃ t ≤ B, ∃ f : ℕ → Sum (Fin n) (Fin m) → Fin 3,
      (∀ v, f 0 (.inl v) = Fin.ofNat 3 (((H v) % 3).toNat)) ∧
      (∀ i, f 0 (port i) = c i ∧ f t (port i) = goal i) ∧
      (∀ s ≤ t, (∀ v w, G.Adj v w → f s (.inl v) ≠ f s (.inl w)) ∧
        ∀ i j, E.Adj i j → f s (port i) ≠ f s (port j)) ∧
      ∀ s < t, ∃ v, f s v ≠ f (s+1) v ∧ ∀ w, w ≠ v → f s w = f (s+1) w
  (∀ up k, count n₁ G₁ o₁ H₁ up k = count n₂ G₂ o₂ H₂ up k) ↔
    ∀ m (E : SimpleGraph (Option (Fin m))) (c goal : Option (Fin m) → Fin 3) B,
      c none = 0 →
      (test n₁ G₁ o₁ H₁ m E c goal B ↔ test n₂ G₂ o₂ H₂ m E c goal B) := by
  classical
  intro n₁ n₂ G₁ G₂ o₁ o₂ H₁ H₂ hc₁ hc₂ hz₁ hz₂ hu₁ hu₂ count test
  have ip₁ : Function.Injective (fun _ : Fin 1 => o₁) := fun a b _ => Subsingleton.elim a b
  have ip₂ : Function.Injective (fun _ : Fin 1 => o₂) := fun a b _ => Subsingleton.elim a b
  have cols : ∀ i : Fin 1, PEqualNP.Outside.L_pcx_623.Colors.tone (H₁ o₁) =
      PEqualNP.Outside.L_pcx_623.Colors.tone (H₂ o₂) := by simp [hz₁, hz₂]
  have main := PEqualNP.Outside.L_pcx_623.Endpoint.characterization
    G₁ G₂ H₁ H₂ (fun _ : Fin 1 => o₁) (fun _ : Fin 1 => o₂)
    hc₁ hc₂ ip₁ ip₂ hu₁ hu₂ cols
  have hist : (∀ up z, PEqualNP.Outside.L_pcx_623.Compare.histogram
      (PEqualNP.Outside.L_pcx_623.Endpoint.label G₁ H₁ (fun _ : Fin 1 => o₁) up) z =
      PEqualNP.Outside.L_pcx_623.Compare.histogram
      (PEqualNP.Outside.L_pcx_623.Endpoint.label G₂ H₂ (fun _ : Fin 1 => o₂) up) z) ↔
      (∀ up k, count n₁ G₁ o₁ H₁ up k = count n₂ G₂ o₂ H₂ up k) := by
    constructor
    · intro h up k
      simpa [PEqualNP.Outside.L_pcx_623.Compare.histogram,
        PEqualNP.Outside.L_pcx_623.Endpoint.label, PEqualNP.Outside.L_pcx_623.Host.P,
        Fin.forall_fin_one, hz₁, hz₂, count] using h up (fun _ => k)
    · intro h up z
      simpa [PEqualNP.Outside.L_pcx_623.Compare.histogram,
        PEqualNP.Outside.L_pcx_623.Endpoint.label, PEqualNP.Outside.L_pcx_623.Host.P,
        Fin.forall_fin_one, hz₁, hz₂, count] using h up (z 0)
  constructor
  · intro h m E c g B hc
    have all := main.mp (hist.mpr h)
    exact (PEqualNP.Outside.L_pcx_623.rename_test G₁ o₁ H₁ E c g B).symm.trans
      ((all m (E.comap PEqualNP.Outside.L_pcx_623.encode)
        (c ∘ PEqualNP.Outside.L_pcx_623.encode) (g ∘ PEqualNP.Outside.L_pcx_623.encode) B).trans
      (PEqualNP.Outside.L_pcx_623.rename_test G₂ o₂ H₂ E c g B))
  · intro h
    apply hist.mp
    apply main.mpr
    intro m E c g B
    by_cases hs : c (.inl 0) = 0
    · exact (PEqualNP.Outside.L_pcx_623.rename_back G₁ o₁ H₁ E c g B).symm.trans
        ((h m (E.comap PEqualNP.Outside.L_pcx_623.decode)
          (c ∘ PEqualNP.Outside.L_pcx_623.decode) (g ∘ PEqualNP.Outside.L_pcx_623.decode) B hs).trans
        (PEqualNP.Outside.L_pcx_623.rename_back G₂ o₂ H₂ E c g B))
    · constructor
      · intro hh
        exact (hs (PEqualNP.Outside.L_pcx_623.root_start G₁ o₁ H₁ hz₁ E c g B hh)).elim
      · intro hh
        exact (hs (PEqualNP.Outside.L_pcx_623.root_start G₂ o₂ H₂ hz₂ E c g B hh)).elim
