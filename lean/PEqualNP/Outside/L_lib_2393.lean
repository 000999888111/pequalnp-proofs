import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2393.Aux
def step (u v : Fin 3) : Int := if (u.val+1) % 3 = v.val then 1 else -1
def shift (a : Fin 3) (r : Int) : Fin 3 :=
  ⟨(((a.val : Int)+r) % 3).toNat, by omega⟩

theorem shift_add (a : Fin 3) (x y : Int) : shift (shift a x) y = shift a (x+y) := by
  apply Fin.ext
  simp only [shift]
  omega

theorem shift_zero (a : Fin 3) : shift a 0 = a := by
  apply Fin.ext
  simp only [shift]; omega

theorem move (a b : Fin 3) (h : a ≠ b) : shift a (step a b) = b := by
  revert a b; decide

theorem sign_step (a b : Fin 3) : step a b = 1 ∨ step a b = -1 := by
  simp only [step]; split <;> simp

theorem shift_one (a : Fin 3) (s : Int) (hs : s=1 ∨ s= -1) :
    a ≠ shift a s ∧ step a (shift a s) = s := by
  rcases hs with rfl|rfl <;> revert a <;> decide

theorem shift_inj (a b : Fin 3) (s : Int) : shift a s = shift b s → a = b := by
  intro h
  have hx := congrArg (fun c => shift c (-s)) h
  simpa only [shift_add,add_neg_cancel,shift_zero] using hx

theorem rung_flip (a b c d : Fin 3) (hab : a ≠ b) (hcd : c ≠ d)
    (hac : a ≠ c) (hbd : b ≠ d) (hflip : step a b ≠ step c d) :
    step a c = step a b := by
  revert hab hcd hac hbd hflip
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

def rungReach (n : Nat) (a b c d : Fin 3) (r : Int) : Prop :=
  ∃ g q : Nat → Fin 3, g 0 = a ∧ q 0 = b ∧ g n = c ∧ q n = d ∧
    (∀ j ≤ n, g j ≠ q j) ∧ (∀ j < n, g j ≠ g (j+1) ∧ q j ≠ q (j+1)) ∧
    ∑ j ∈ Finset.range n, step (g j) (g (j+1)) = r

theorem rungNecessary {n : Nat} (g q : Nat → Fin 3)
    (hr : ∀ j ≤ n, g j ≠ q j)
    (hv : ∀ j < n, g j ≠ g (j+1) ∧ q j ≠ q (j+1)) :
    ∃ p : Nat, p ≤ n ∧
      (∑ j ∈ Finset.range n, step (g j) (g (j+1))) = 2*(p:Int) - n ∧
      shift (g 0) (2*(p:Int)-n) = g n ∧
      (p = 0 → step (g 0) (q 0) = 1 → step (g n) (q n) = 1) ∧
      (p = n → step (g 0) (q 0) = -1 → step (g n) (q n) = -1) := by
  induction n with
  | zero =>
    exact ⟨0, by omega, by simp, by simpa using shift_zero (g 0), by simp, by simp⟩
  | succ n ih =>
    obtain ⟨p, hp, he, hg, hpos, hneg⟩ := ih (fun j hj => hr j (by omega))
      (fun j hj => hv j (by omega))
    have h := hv n (by omega)
    have hm := move _ _ h.1
    have ht := rung_flip _ _ _ _ (hr n (by omega)) (hr (n+1) (by omega)) h.1 h.2
    rw [Finset.sum_range_succ, he]
    rcases sign_step (g n) (g (n+1)) with hstep | hstep
    · refine ⟨p+1, by omega, by omega, ?_, by omega, ?_⟩
      · rw [← hm, hstep, ← hg, shift_add]
        congr 1
        omega
      · intro heq hs
        have hz := hneg (by omega) hs
        by_contra hf
        have hx := ht (by omega)
        omega
    · refine ⟨p, by omega, by omega, ?_, ?_, by omega⟩
      · rw [← hm, hstep, ← hg, shift_add]
        congr 1
        omega
      · intro heq hs
        have hz := hpos heq hs
        by_contra hf
        have hx := ht (by omega)
        omega

def level (p j : Nat) : Int := 2*(min j p : Nat) - (j:Int)

theorem level_unit (p j : Nat) : level p (j+1) - level p j = 1 ∨
    level p (j+1) - level p j = -1 := by
  unfold level
  by_cases h : j < p
  · rw [Nat.min_eq_left (by omega : j ≤ p), Nat.min_eq_left (by omega : j+1 ≤ p)]
    left; omega
  · rw [Nat.min_eq_right (by omega : p ≤ j), Nat.min_eq_right (by omega : p ≤ j+1)]
    right; omega

theorem sameReach (n p : Nat) (hp : p ≤ n) (a : Fin 3) (s : Int)
    (hs : s=1 ∨ s= -1) :
    rungReach n a (shift a s) (shift a (2*(p:Int)-n)) (shift (shift a (2*(p:Int)-n)) s)
      (2*(p:Int)-n) := by
  let g (j : Nat) := shift a (level p j)
  have hg0 : g 0 = a := by simp [g, level, shift_zero]
  have hgn : g n = shift a (2*(p:Int)-n) := by simp only [g, level, Nat.min_eq_right hp]
  have hstep (j : Nat) : g j ≠ g (j+1) ∧ step (g j) (g (j+1)) = level p (j+1)-level p j := by
    have he : shift (g j) (level p (j+1)-level p j) = g (j+1) := by
      dsimp [g]; rw [shift_add]; congr 1; omega
    simpa [he] using shift_one (g j) _ (level_unit p j)
  refine ⟨g, (fun j => shift (g j) s), hg0, congrArg (fun v => shift v s) hg0, hgn, congrArg (fun v => shift v s) hgn,
    (fun j _ => (shift_one (g j) s hs).1), (fun j _ => ⟨(hstep j).1,
      fun h => (hstep j).1 (shift_inj _ _ _ h)⟩), ?_⟩
  simp_rw [(fun j => (hstep j).2)]
  rw [Finset.sum_range_sub]
  simp only [level, Nat.min_eq_right hp, Nat.zero_min, Nat.cast_zero, mul_zero, sub_zero, sub_self]

def start (a : Fin 3) (g : Nat → Fin 3) : Nat → Fin 3
  | 0 => a
  | j+1 => g j

theorem rungPrepend {n : Nat} {a b a' b' c d : Fin 3} {r : Int}
    (hab : a ≠ b) (h1 : a ≠ a') (h2 : b ≠ b') (h : rungReach n a' b' c d r) :
    rungReach (n+1) a b c d (step a a' + r) := by
  obtain ⟨g,q,hg0,hq0,hgn,hqn,hr,hv,hs⟩ := h
  refine ⟨start a g,start b q,rfl,rfl,hgn,hqn,?_,?_,?_⟩
  · intro j hj
    cases j with
    | zero => exact hab
    | succ j => exact hr j (by omega)
  · intro j hj
    cases j with
    | zero => simpa [start,hg0,hq0] using And.intro h1 h2
    | succ j => exact hv j (by omega)
  · rw [Finset.sum_range_succ']
    simp [start,hg0,hs,add_comm]

theorem rungReach_iff {n : Nat} {a b c d : Fin 3} {r : Int} (hab : a ≠ b) (hcd : c ≠ d) :
    rungReach n a b c d r ↔ ∃ p : Nat, p ≤ n ∧ r = 2*(p:Int)-n ∧ shift a r = c ∧
      (p = 0 → step a b = 1 → step c d = 1) ∧
      (p = n → step a b = -1 → step c d = -1) := by
  constructor
  · rintro ⟨g,q,hg0,hq0,hgn,hqn,hr,hv,hSum⟩
    obtain ⟨p,hp,he,hg,hpos,hneg⟩ := rungNecessary g q hr hv
    exact ⟨p,hp,hSum.symm.trans he, by simpa [hg0,hgn,hSum.symm.trans he] using hg,
      by simpa [hg0,hq0,hgn,hqn] using hpos, by simpa [hg0,hq0,hgn,hqn] using hneg⟩
  · rintro ⟨p,hp,hr,hc,hpos,hneg⟩
    let s := step a b
    let t := step c d
    have hs : s=1 ∨ s= -1 := sign_step a b
    have ht : t=1 ∨ t= -1 := sign_step c d
    have hb : shift a s = b := move a b hab
    have hd : shift c t = d := move c d hcd
    by_cases hst : s=t
    · have h := sameReach n p hp a s hs
      have hds : shift c s = d := hst ▸ hd
      simpa only [← hr,hc,hb,hds] using h
    · have haven : 0 < n := by
        rcases hs with hs | hs
        · by_contra hn; exact hst (hs.trans (hpos (by omega) hs).symm)
        · by_contra hn; exact hst (hs.trans (hneg (by omega) hs).symm)
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have start1 := (shift_one a s hs).1
      have start2 : b ≠ shift (shift a s) t := by rw [← hb]; exact (shift_one _ t ht).1
      obtain ⟨p',hpp',hvalue⟩ : ∃ p' : Nat, p' ≤ m ∧ s+(2*(p':Int)-m) = r := by
        rcases hs with hs|hs
        · have hpp : p ≠ 0 := fun h => hst (hs.trans (hpos h hs).symm)
          exact ⟨p-1,by omega,by omega⟩
        · have hpp : p ≠ m+1 := fun h => hst (hs.trans (hneg h hs).symm)
          exact ⟨p,by omega,by omega⟩
      have hh := sameReach m p' hpp' (shift a s) t ht
      have h := rungPrepend hab start1 start2 hh
      have hnew : shift (shift a s) (2*(p':Int)-m) = c := by rw [shift_add,hvalue,hc]
      simpa only [hnew,hd,(shift_one a s hs).2,hvalue] using h

theorem shift_eq (a c : Fin 3) (r : Int) :
    shift a r = c ↔ ((a.val:Int)+r)%3 = (c.val:Int) := by
  constructor
  · intro h; have hx := congrArg Fin.val h; simp only [shift] at hx; omega
  · intro h; apply Fin.ext; simp only [shift]; omega

def bottomP (a b c d : Fin 3) : Int :=
  if step a b = 1 ∧ step c d ≠ 1 then 1 else 0
def topP (n : Nat) (a b c d : Fin 3) : Int :=
  (n:Int) - (if step a b = -1 ∧ step c d ≠ -1 then 1 else 0)
def residueP (n : Nat) (a c : Fin 3) : Int := (2*((c.val:Int)-a.val+n))%3
def firstP (n : Nat) (a b c d : Fin 3) : Int :=
  bottomP a b c d + (residueP n a c - bottomP a b c d)%3
def lastIndex (n : Nat) (a b c d : Fin 3) : Int := (topP n a b c d - firstP n a b c d)/3

theorem admissibleP {n : Nat} {a b c d : Fin 3} (p : Int) :
    (bottomP a b c d ≤ p ∧ p ≤ topP n a b c d) ↔
    (0 ≤ p ∧ p ≤ n ∧ (p=0 → step a b=1 → step c d=1) ∧
        (p=n → step a b= -1 → step c d= -1)) := by
  unfold bottomP topP
  split_ifs <;> omega

theorem pclass (n : Nat) (a c : Fin 3) (p : Int) :
    shift a (2*p-n) = c ↔ p%3 = residueP n a c := by
  rw [shift_eq]
  unfold residueP
  have ha := a.isLt
  have hc := c.isLt
  omega

theorem rung_interval {n : Nat} {a b c d : Fin 3} {r : Int} (hab : a ≠ b) (hcd : c ≠ d) :
    rungReach n a b c d r ↔ ∃ j : Int, 0 ≤ j ∧ j ≤ lastIndex n a b c d ∧
      r = 2*firstP n a b c d - n + 6*j := by
  rw [rungReach_iff hab hcd]
  constructor
  · rintro ⟨p,hp,rfl,hshift,hx,hy⟩
    have hb := (admissibleP (n:=n) (p:Int)).mpr ⟨by omega,by omega,
      fun h => hx (by omega),fun h => hy (by omega)⟩
    have hres := (pclass n a c (p:Int)).mp hshift
    refine ⟨((p:Int)-firstP n a b c d)/3, ?_, ?_, ?_⟩ <;>
      unfold lastIndex firstP residueP at * <;> omega
  · rintro ⟨j,hj,hJ,hr⟩
    let p := firstP n a b c d + 3*j
    have hh : bottomP a b c d ≤ p ∧ p ≤ topP n a b c d := by
      unfold lastIndex firstP at *; dsimp [p,firstP]; omega
    obtain ⟨h0,hp,hx,hy⟩ := (admissibleP _).mp hh
    have hrp : r=2*p-n := by dsimp [p]; omega
    have hres : p%3 = residueP n a c := by dsimp [p,firstP,residueP]; omega
    have hnat : (p.toNat : Int)=p := by omega
    refine ⟨p.toNat,by omega,by omega,?_,fun h => hx (by omega),fun h => hy (by omega)⟩
    rw [hrp]
    exact (pclass n a c p).mpr hres

theorem lastIndex_bound (n : Nat) (a b c d : Fin 3) :
    (n:Int)/3 - 1 ≤ lastIndex n a b c d := by
  have hwide : (n:Int)-1 ≤ topP n a b c d - bottomP a b c d := by
    unfold topP bottomP; split_ifs <;> omega
  unfold lastIndex firstP
  omega
end PEqualNP.Outside.L_lib_2393.Aux
namespace PEqualNP.Outside.L_lib_2393.Aux

def capRise (a x c : Fin 3) : Int := step a x + step x c

theorem capStepMod (a b : Fin 3) (h : a ≠ b) : ((a.val : Int) + step a b) % 3 = b.val := by
  revert a b
  decide

theorem capStepParity (a b : Fin 3) : step a b % 2 = 1 := by
  unfold step
  split <;> decide

theorem capFirstMod (n : Nat) (a b c d : Fin 3) :
    ((a.val : Int) + 2 * firstP n a b c d - n) % 3 = c.val := by
  unfold firstP residueP
  have hc := c.isLt
  omega

theorem capRoundMod6 (n : Nat) (a x c A X C b d B D : Fin 3)
    (hax : a ≠ x) (hxc : x ≠ c) (hAX : A ≠ X) (hXC : X ≠ C) :
    (capRise a x c - capRise A X C + 2*(firstP n c d C D - firstP n a b A B)) % 6 = 0 := by
  have hb1 := capStepMod a x hax
  have hb2 := capStepMod x c hxc
  have ht1 := capStepMod A X hAX
  have ht2 := capStepMod X C hXC
  have hl := capFirstMod n a b A B
  have hr := capFirstMod n c d C D
  have pb1 := capStepParity a x
  have pb2 := capStepParity x c
  have pt1 := capStepParity A X
  have pt2 := capStepParity X C
  unfold capRise
  omega

end PEqualNP.Outside.L_lib_2393.Aux
namespace PEqualNP.Outside.L_lib_2393.Aux

def windBase (n : Nat) (a b c d a' b' c' d' : Fin 3) (K : Int) : Int :=
  (K + 2*(firstP n a' b' c' d' - firstP n a b c d))/6

theorem pair_interval {n : Nat} {a b c d a' b' c' d' : Fin 3} {K w : Int}
    (hab : a ≠ b) (hcd : c ≠ d) (hab' : a' ≠ b') (hcd' : c' ≠ d')
    (h6 : (K + 2*(firstP n a' b' c' d' - firstP n a b c d)) % 6 = 0) :
    (∃ rL rR : Int, rungReach n a b c d rL ∧ rungReach n a' b' c' d' rR ∧
          K + (rR-rL) = 6*w) ↔
    (0 ≤ lastIndex n a b c d ∧ 0 ≤ lastIndex n a' b' c' d' ∧
      windBase n a b c d a' b' c' d' K - lastIndex n a b c d ≤ w ∧
      w ≤ windBase n a b c d a' b' c' d' K + lastIndex n a' b' c' d') := by
  unfold windBase
  constructor
  · rintro ⟨rL,rR,hL,hR,hw⟩
    obtain ⟨j,hj,hJ,hrj⟩ := (rung_interval hab hcd).mp hL
    obtain ⟨k,hk,hK,hrk⟩ := (rung_interval hab' hcd').mp hR
    omega
  · rintro ⟨hL,hR,hlo,hhi⟩
    let b0 := (K + 2*(firstP n a' b' c' d' - firstP n a b c d))/6
    obtain ⟨j,k,hj,hJ,hk,hK,hd⟩ : ∃ j k : Int, 0 ≤ j ∧ j ≤ lastIndex n a b c d ∧
        0 ≤ k ∧ k ≤ lastIndex n a' b' c' d' ∧ w = b0+k-j := by
      by_cases h : w ≤ b0
      · exact ⟨b0-w,0,by omega,by dsimp [b0] at *; omega,by omega,by omega,by omega⟩
      · exact ⟨0,w-b0,by omega,by omega,by omega,by dsimp [b0] at *; omega,by omega⟩
    refine ⟨_,_,(rung_interval hab hcd).mpr ⟨j,hj,hJ,rfl⟩,
             (rung_interval hab' hcd').mpr ⟨k,hk,hK,rfl⟩,?_⟩
    dsimp [b0] at hd
    omega

def sharpA (h : Nat) := shift (0 : Fin 3) (-(h:Int))
def sharpB (h : Nat) := shift (sharpA h) (-1)

theorem sharp_initial : step (0 : Fin 3) 1 = 1 := by decide
theorem sharp_final (h : Nat) : step (sharpA h) (sharpB h) = -1 := (shift_one _ _ (Or.inr rfl)).2
theorem sharp_distinct (h : Nat) : sharpA h ≠ sharpB h := (shift_one _ _ (Or.inr rfl)).1

theorem sharp_first (h H : Nat) (hH : (H:Int)%3 = (h:Int)%3) :
    firstP H 0 1 (sharpA h) (sharpB h) = 3 := by
  have ha := (shift_eq 0 (sharpA h) (-(h:Int))).mp rfl
  simp only [Fin.val_zero, Nat.cast_zero, zero_add] at ha
  unfold firstP bottomP residueP
  simp only [sharp_initial,sharp_final, ne_eq, Int.reduceNeg, Int.reduceEq, not_false_eq_true,
    and_self, ite_true, Fin.val_zero, Nat.cast_zero, sub_zero]
  omega

theorem sharp_last (h H : Nat) (hH : (H:Int)%3 = (h:Int)%3) :
    lastIndex H 0 1 (sharpA h) (sharpB h) = (H:Int)/3-1 := by
  unfold lastIndex topP
  rw [sharp_first h H hH]
  simp only [sharp_initial, Int.reduceNeg, Int.reduceEq, false_and, ite_false, sub_zero]
  omega

theorem sharp_pair (h H : Nat) (hH : (H:Int)%3 = (h:Int)%3) (w : Int) :
    (∃ rL rR : Int, rungReach H 0 1 (sharpA h) (sharpB h) rL ∧
      rungReach H 0 1 (sharpA h) (sharpB h) rR ∧ 0 + (rR-rL)=6*w) ↔
    (1-(H:Int)/3 ≤ w ∧ w ≤ (H:Int)/3-1) := by
  rw [pair_interval (by decide) (sharp_distinct h) (by decide) (sharp_distinct h) (by simp)]
  rw [sharp_last h H hH]
  simp only [windBase,sub_self,mul_zero,add_zero,Int.zero_ediv,zero_sub]
  omega

end PEqualNP.Outside.L_lib_2393.Aux

namespace PEqualNP.Outside.L_lib_2393.Aux

abbrev Mark := Fin 4 → Fin 4 → Fin 3
abbrev Paint := Nat → Nat → Fin 3

def gx (i : Fin 4) := if i.val < 2 then i.val else i.val+1
def gy (H : Nat) (j : Fin 4) := if j.val < 2 then j.val else H+(j.val-1)
def glive (H x y : Nat) := ¬ (x=2 ∧ 1<y ∧ y<H+1)

def goodBand (b : Paint) : Prop :=
  (∀ x < 4, ∀ j ≤ 1, b x j ≠ b (x+1) j) ∧ (∀ x ≤ 4, b x 0 ≠ b x 1)
def markedBand (b : Paint) (C : Mark) (j k : Fin 4) : Prop :=
  ∀ i, b (gx i) 0 = C i j ∧ b (gx i) 1 = C i k
def capsOK (C : Mark) : Prop :=
  ∃ b t : Paint, goodBand b ∧ goodBand t ∧ markedBand b C 0 1 ∧ markedBand t C 2 3

def capSpan (a b : Fin 3) : Int := if a=b then 0 else -2 * step a b
def capOffset (C : Mark) : Int := capSpan (C 1 1) (C 2 1) - capSpan (C 1 2) (C 2 2)

def gridAt (H : Nat) (C : Mark) (w : Int) : Prop :=
  ∃ f : Paint,
    (∀ x ≤ 4, ∀ y ≤ H+2, glive H x y →
      (x < 4 → glive H (x+1) y → f x y ≠ f (x+1) y) ∧
      (y < H+2 → glive H x (y+1) → f x y ≠ f x (y+1))) ∧
    (∀ i j, f (gx i) (gy H j) = C i j) ∧
    (∑ i ∈ Finset.range 2, (step (f (1+i) 1) (f (2+i) 1) -
       step (f (1+i) (H+1)) (f (2+i) (H+1)))) +
    (∑ j ∈ Finset.range H, (step (f 3 (1+j)) (f 3 (2+j)) -
       step (f 1 (1+j)) (f 1 (2+j)))) = 6*w

theorem sum_two_steps (a b c : Fin 3) (h : a ≠ b) (h' : b ≠ c) :
    step a b + step b c = capSpan a c := by
  revert h h'
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

def Rise (H : Nat) (g : Nat → Fin 3) : Int :=
  ∑ j ∈ Finset.range H, step (g j) (g (j+1))

def RungPair (H : Nat) (C : Mark) (w : Int) : Prop :=
  ∃ l r : Int,
    rungReach H (C 1 1) (C 0 1) (C 1 2) (C 0 2) l ∧
    rungReach H (C 2 1) (C 3 1) (C 2 2) (C 3 2) r ∧
    capOffset C + r - l = 6*w

def gproper (H : Nat) (f : Paint) : Prop :=
  ∀ x ≤ 4, ∀ y ≤ H+2, glive H x y →
    (x < 4 → glive H (x+1) y → f x y ≠ f (x+1) y) ∧
    (y < H+2 → glive H x (y+1) → f x y ≠ f x (y+1))

theorem grid_slice {H y : Nat} (f : Paint) (p : gproper H f) (hy : y ≤ H+2)
    (hy' : ∀ x, glive H x y) :
    ∀ x < 4, f x y ≠ f (x+1) y :=
  fun x hx => (p x (by omega) y hy (hy' x)).1 hx (hy' _)

theorem slice_sum {H : Nat} (f : Paint) (p : gproper H f)
    (C : Mark) (mk : ∀ i j, f (gx i) (gy H j) = C i j) :
    (∑ i ∈ Finset.range 2, (step (f (1+i) 1) (f (2+i) 1) -
         step (f (1+i) (H+1)) (f (2+i) (H+1)))) = capOffset C := by
  have hb := grid_slice (H:=H) (y:=1) f p (by omega) (by intro x; simp [glive])
  have ht := grid_slice (H:=H) (y:=H+1) f p (by omega) (by intro x; simp [glive])
  have b0 : f 1 1 = C 1 1 := mk 1 1
  have b1 : f 3 1 = C 2 1 := mk 2 1
  have t0 : f 1 (H+1) = C 1 2 := mk 1 2
  have t1 : f 3 (H+1) = C 2 2 := mk 2 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  unfold capOffset
  rw [← b0, ← b1, ← t0, ← t1, ← sum_two_steps _ _ _ (hb 1 (by decide)) (hb 2 (by decide)),
    ← sum_two_steps _ _ _ (ht 1 (by decide)) (ht 2 (by decide))]
  norm_num
  omega

theorem vert_sum (H : Nat) (f : Paint) :
    (∑ j ∈ Finset.range H, (step (f 3 (1+j)) (f 3 (2+j)) -
       step (f 1 (1+j)) (f 1 (2+j)))) =
    Rise H (fun j => f 3 (1+j)) - Rise H (fun j => f 1 (1+j)) := by
  simp only [Rise, Finset.sum_sub_distrib, Nat.add_comm, Nat.add_left_comm]

theorem extract_rung {H x z : Nat} (f : Paint) (p : gproper H f)
    (pair : (x=1 ∧ z=0) ∨ (x=3 ∧ z=4)) :
    rungReach H (f x 1) (f z 1) (f x (H+1)) (f z (H+1))
      (Rise H (fun j => f x (1+j))) := by
  refine ⟨fun j => f x (1+j), fun j => f z (1+j), rfl, rfl,
    by rw [Nat.add_comm], by rw [Nat.add_comm], ?_, ?_, ?_⟩
  · intro j hj
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ((p 0 (by decide) (1+j) (by omega) (by simp [glive])).1 (by decide) (by simp [glive])).symm
    · exact (p 3 (by decide) (1+j) (by omega) (by simp [glive])).1 (by decide) (by simp [glive])
  · intro j hj
    have hh (u : Nat) (hu : u≤4) (hu' : u ≠ 2) :
        f u (1+j) ≠ f u (1+(j+1)) := by
      simpa [Nat.add_assoc] using (p u hu (1+j) (by omega) (by simp [glive, hu'])).2 (by omega) (by simp [glive, hu'])
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact ⟨hh _ (by decide) (by decide), hh _ (by decide) (by decide)⟩
  · rfl

theorem grid_to_rungs {H : Nat} {C : Mark} {w : Int} (h : gridAt H C w) :
    capsOK C ∧ RungPair H C w := by
  rcases h with ⟨f,p,mk,eq⟩
  change gproper H f at p
  have B : goodBand f := by
    constructor
    · intro x hx j hj
      exact grid_slice f p (by omega) (by intro u; simp [glive] <;> omega) x hx
    · intro x hx
      exact (p x hx 0 (by omega) (by simp [glive])).2 (by omega) (by simp [glive])
  have T : goodBand (fun x j => f x (H+1+j)) := by
    constructor
    · intro x hx j hj
      exact grid_slice f p (by omega) (by intro u; simp [glive] <;> omega) x hx
    · intro x hx
      exact (p x hx (H+1) (by omega) (by simp [glive])).2 (by omega) (by simp [glive] <;> omega)
  have cb : markedBand f C 0 1 := fun i => ⟨mk i 0, mk i 1⟩
  have ct : markedBand (fun x j => f x (H+1+j)) C 2 3 := fun i => ⟨mk i 2, mk i 3⟩
  refine ⟨⟨f, _, B, T, cb, ct⟩, Rise H (fun j => f 1 (1+j)), Rise H (fun j => f 3 (1+j)), ?_, ?_, ?_⟩
  · rw [← mk 1 1, ← mk 0 1, ← mk 1 2, ← mk 0 2]
    exact extract_rung f p (Or.inl ⟨rfl,rfl⟩)
  · rw [← mk 2 1, ← mk 3 1, ← mk 2 2, ← mk 3 2]
    exact extract_rung f p (Or.inr ⟨rfl,rfl⟩)
  · rw [slice_sum f p C mk, vert_sum] at eq
    omega

def edgeStrip (l l' r r' : Nat → Fin 3) (x : Nat) : Nat → Fin 3 :=
  match x with
  | 0 => l'
  | 1 => l
  | 3 => r
  | _ => r'

def weave (H : Nat) (b t s : Paint) (x y : Nat) : Fin 3 :=
  if y = 0 then b x 0 else if y = H+2 then t x 1 else
  if x = 2 then if y=1 then b x 1 else t x 0 else s x (y-1)

theorem weave_core (H : Nat) (b t s : Paint) {x j : Nat} (hx : x ≠ 2) (hj : j ≤ H) :
    weave H b t s x (1+j) = s x j := by
  have hz : 1+j ≠ 0 := by omega
  have ht : 1+j ≠ H+2 := by omega
  simp [weave,hz,ht,hx]

theorem weave_good {H : Nat} (hH : 2 ≤ H) {b t s : Paint} (hb : goodBand b) (ht : goodBand t)
    (bs : ∀ x ≤ 4, x ≠ 2 → s x 0 = b x 1)
    (ts : ∀ x ≤ 4, x ≠ 2 → s x H = t x 0)
    (hs : ∀ x < 4, x ≠ 2 → x+1 ≠ 2 → ∀ j ≤ H, s x j ≠ s (x+1) j)
    (hv : ∀ x ≤ 4, x ≠ 2 → ∀ j < H, s x j ≠ s x (j+1)) :
    gproper H (weave H b t s) ∧
    (∀ x ≤ 4, weave H b t s x 0 = b x 0 ∧ weave H b t s x 1 = b x 1) ∧
    (∀ x ≤ 4, weave H b t s x (H+1) = t x 0 ∧ weave H b t s x (H+2) = t x 1) := by
  have wb (x : Nat) (hx : x ≤ 4) : weave H b t s x 0 = b x 0 ∧ weave H b t s x 1 = b x 1 := by
    constructor
    · simp [weave]
    · by_cases x2 : x=2
      · simp [weave,x2]
      · simpa [weave,x2] using bs x hx x2
  have wt (x : Nat) (hx : x ≤ 4) : weave H b t s x (H+1) = t x 0 ∧ weave H b t s x (H+2) = t x 1 := by
    constructor
    · have h' : H ≠ 0 := by omega
      by_cases x2 : x=2
      · simp [weave,x2,h']
      · simpa [weave,x2,h'] using ts x hx x2
    · simp [weave]
  refine ⟨?_,wb,wt⟩
  intro x hx y hy hl
  constructor
  · intro hx' hl'
    by_cases h0 : y=0
    · subst y; rw [(wb x hx).1,(wb _ (by omega)).1]; exact hb.1 _ hx' _ (by decide)
    by_cases h1 : y=1
    · subst y; rw [(wb x hx).2,(wb _ (by omega)).2]; exact hb.1 _ hx' _ (by decide)
    by_cases h2 : y=H+1
    · subst y; rw [(wt x hx).1,(wt _ (by omega)).1]; exact ht.1 _ hx' _ (by decide)
    by_cases h3 : y=H+2
    · subst y; rw [(wt x hx).2,(wt _ (by omega)).2]; exact ht.1 _ hx' _ (by decide)
    have x2 : x ≠ 2 := by unfold glive at hl; omega
    have xx2 : x+1 ≠ 2 := by unfold glive at hl'; omega
    have he : 1+(y-1)=y := by omega
    have hq : y-1 ≤ H := by omega
    simpa only [← weave_core H b t s x2 hq, ← weave_core H b t s xx2 hq, he] using hs x hx' x2 xx2 (y-1) hq
  · intro hy' hl'
    by_cases h0 : y=0
    · subst y; rw [(wb x hx).1,(wb x hx).2]; exact hb.2 x hx
    by_cases ht' : y=H+1
    · subst y; rw [(wt x hx).1,(wt x hx).2]; exact ht.2 x hx
    have x2 : x ≠ 2 := by unfold glive at hl hl'; omega
    have he : 1+(y-1)=y := by omega
    have hh : 1+(y-1+1)=y+1 := by omega
    have hq : y-1<H := by omega
    have hc := weave_core H b t s x2 (j:=y-1) (by omega)
    have hc' := weave_core H b t s x2 (j:=y-1+1) (by omega)
    rw [he] at hc
    rw [hh] at hc'
    rw [hc,hc']
    exact hv x hx x2 _ hq

theorem rise_congr {H : Nat} {g q : Nat → Fin 3} (he : ∀ j ≤ H, g j = q j) :
    Rise H g = Rise H q := by
  apply Finset.sum_congr rfl
  intro j hj
  have hm := Finset.mem_range.mp hj
  rw [he j (by omega), he (j+1) (by omega)]

theorem rungs_to_grid {H : Nat} (hH : 2 ≤ H) {C : Mark} {w : Int}
    (bc : capsOK C) (rs : RungPair H C w) : gridAt H C w := by
  rcases bc with ⟨b,t,hb,ht,bm,tm⟩
  rcases rs with ⟨L,R,⟨l,l',l0,l0',lH,lH',lh,lv,ls⟩,
    ⟨r,r',r0,r0',rH,rH',rh,rv,rs⟩,hw⟩
  let s := edgeStrip l l' r r'
  have bs : ∀ x ≤ 4, x ≠ 2 → s x 0 = b x 1 := by
    intro x hx hx'
    interval_cases x
    · exact l0'.trans (bm 0).2.symm
    · exact l0.trans (bm 1).2.symm
    · contradiction
    · exact r0.trans (bm 2).2.symm
    · exact r0'.trans (bm 3).2.symm
  have ts : ∀ x ≤ 4, x ≠ 2 → s x H = t x 0 := by
    intro x hx hx'
    interval_cases x
    · exact lH'.trans (tm 0).1.symm
    · exact lH.trans (tm 1).1.symm
    · contradiction
    · exact rH.trans (tm 2).1.symm
    · exact rH'.trans (tm 3).1.symm
  have hs : ∀ x < 4, x ≠ 2 → x+1 ≠ 2 → ∀ j ≤ H, s x j ≠ s (x+1) j := by
    intro x hx hx' hx'' j hj
    interval_cases x
    · exact (lh j hj).symm
    · exact False.elim (hx'' rfl)
    · contradiction
    · exact rh j hj
  have hv : ∀ x ≤ 4, x ≠ 2 → ∀ j < H, s x j ≠ s x (j+1) := by
    intro x hx hx' j hj
    interval_cases x
    · exact (lv j hj).2
    · exact (lv j hj).1
    · contradiction
    · exact (rv j hj).1
    · exact (rv j hj).2
  rcases weave_good hH hb ht bs ts hs hv with ⟨proper,wb,wt⟩
  let f := weave H b t s
  have mk : ∀ i j, f (gx i) (gy H j) = C i j := by
    intro i j
    have hx : gx i ≤ 4 := by fin_cases i <;> decide
    fin_cases j
    · exact ((wb _ hx).1).trans (bm i).1
    · exact ((wb _ hx).2).trans (bm i).2
    · exact ((wt _ hx).1).trans (tm i).1
    · exact ((wt _ hx).2).trans (tm i).2
  refine ⟨f,proper,mk,?_⟩
  rw [slice_sum f proper C mk, vert_sum]
  have rl : Rise H (fun j => f 1 (1+j)) = L := by
    refine (rise_congr (q:=l) ?_).trans ls
    intro j hj
    exact weave_core H b t s (by decide : (1:Nat) ≠ 2) hj
  have rr : Rise H (fun j => f 3 (1+j)) = R := by
    refine (rise_congr (q:=r) ?_).trans rs
    intro j hj
    exact weave_core H b t s (by decide : (3:Nat) ≠ 2) hj
  rw [rr,rl]
  omega

theorem gridRungs_iff {H : Nat} (hH : 2 ≤ H) (C : Mark) (w : Int) :
    gridAt H C w ↔ capsOK C ∧ RungPair H C w :=
  ⟨grid_to_rungs, fun h => rungs_to_grid hH h.1 h.2⟩

end PEqualNP.Outside.L_lib_2393.Aux

namespace PEqualNP.Outside.L_lib_2393.Aux

theorem capNumbers (n : Nat) (C : Mark) (h : capsOK C) :
    C 1 1 ≠ C 0 1 ∧ C 1 2 ≠ C 0 2 ∧ C 2 1 ≠ C 3 1 ∧ C 2 2 ≠ C 3 2 ∧
    (capOffset C +
       2*(firstP n (C 2 1) (C 3 1) (C 2 2) (C 3 2) -
          firstP n (C 1 1) (C 0 1) (C 1 2) (C 0 2))) % 6 = 0 := by
  obtain ⟨b,t,hb,ht,mb,mt⟩ := h
  have b0 : b 0 1 = C 0 1 := (mb 0).2
  have b1 : b 1 1 = C 1 1 := (mb 1).2
  have b3 : b 3 1 = C 2 1 := (mb 2).2
  have b4 : b 4 1 = C 3 1 := (mb 3).2
  have t0 : t 0 0 = C 0 2 := (mt 0).1
  have t1 : t 1 0 = C 1 2 := (mt 1).1
  have t3 : t 3 0 = C 2 2 := (mt 2).1
  have t4 : t 4 0 = C 3 2 := (mt 3).1
  have B := fun (u : Nat) (hu : u<4) => hb.1 u hu 1 (by decide)
  have T := fun (u : Nat) (hu : u<4) => ht.1 u hu 0 (by decide)
  unfold capOffset
  rw [← b0, ← b1, ← b3, ← b4, ← t0, ← t1, ← t3, ← t4]
  refine ⟨(B 0 (by decide)).symm, (T 0 (by decide)).symm,
    B 3 (by decide),T 3 (by decide),?_⟩
  have hB : capRise (b 1 1) (b 2 1) (b 3 1) = capSpan (b 1 1) (b 3 1) :=
    sum_two_steps _ _ _ (B 1 (by decide)) (B 2 (by decide))
  have hT : capRise (t 1 0) (t 2 0) (t 3 0) = capSpan (t 1 0) (t 3 0) :=
    sum_two_steps _ _ _ (T 1 (by decide)) (T 2 (by decide))
  rw [← hB, ← hT]
  exact capRoundMod6 n _ _ _ _ _ _ _ _ _ _
    (B 1 (by decide)) (B 2 (by decide)) (T 1 (by decide)) (T 2 (by decide))
end PEqualNP.Outside.L_lib_2393.Aux

namespace PEqualNP.Outside.L_lib_2393.Aux

/-- Two alternating rows.  The colours `a` and `b` are those at an odd and an
    even column of the row of parity zero, respectively. -/
def alternateBand (a b : Fin 3) (x y : Nat) : Fin 3 :=
  if (x + y) % 2 = 1 then a else b

theorem alternateBand_good (a b : Fin 3) (hab : a ≠ b) : goodBand (alternateBand a b) := by
  constructor
  · intro x _ j _
    unfold alternateBand
    split_ifs <;> first | exact hab | exact hab.symm | omega
  · intro x _
    unfold alternateBand
    split_ifs <;> first | exact hab | exact hab.symm | omega

/-- Equal inner endpoints on both caps make the horizontal winding contribution zero. -/
def sharpMark (h : Nat) : Mark := fun i j =>
  if j.val = 0 then alternateBand 1 0 (gx i) 0
  else if j.val = 1 then alternateBand 1 0 (gx i) 1
  else if j.val = 2 then alternateBand (sharpA h) (sharpB h) (gx i) 0
  else alternateBand (sharpA h) (sharpB h) (gx i) 1

theorem sharpMark_caps (h : Nat) : capsOK (sharpMark h) := by
  refine ⟨alternateBand 1 0, alternateBand (sharpA h) (sharpB h),
    alternateBand_good 1 0 (by decide), alternateBand_good _ _ (sharp_distinct h), ?_, ?_⟩
  · intro i; exact ⟨rfl,rfl⟩
  · intro i; exact ⟨rfl,rfl⟩

@[simp] theorem sharpMark_offset (h : Nat) : capOffset (sharpMark h) = 0 := by
  change capSpan 0 0 - capSpan (sharpA h) (sharpA h) = 0
  simp [capSpan]

@[simp] theorem sharpMark_b01 (h : Nat) : sharpMark h 0 1 = 1 := rfl
@[simp] theorem sharpMark_b11 (h : Nat) : sharpMark h 1 1 = 0 := rfl
@[simp] theorem sharpMark_b21 (h : Nat) : sharpMark h 2 1 = 0 := rfl
@[simp] theorem sharpMark_b31 (h : Nat) : sharpMark h 3 1 = 1 := rfl
@[simp] theorem sharpMark_t02 (h : Nat) : sharpMark h 0 2 = sharpB h := rfl
@[simp] theorem sharpMark_t12 (h : Nat) : sharpMark h 1 2 = sharpA h := rfl
@[simp] theorem sharpMark_t22 (h : Nat) : sharpMark h 2 2 = sharpA h := rfl
@[simp] theorem sharpMark_t32 (h : Nat) : sharpMark h 3 2 = sharpB h := rfl

end PEqualNP.Outside.L_lib_2393.Aux


namespace PEqualNP.Outside.L_lib_2393.Aux

theorem common_residues {k : Nat} (d : Fin k → Nat) (x y : Int) :
    (∀ i, x % (d i : Int) = y % (d i : Int)) ↔
      x ≡ y [ZMOD (Finset.univ.lcm d : Nat)] := by
  rw [Int.modEq_iff_dvd, Int.natCast_dvd, Finset.lcm_dvd_iff]
  constructor
  · intro h i _
    exact Int.natCast_dvd.mp (Int.modEq_iff_dvd.mp (h i))
  · intro h i
    exact Int.modEq_iff_dvd.mpr (Int.natCast_dvd.mpr (h i (Finset.mem_univ i)))

theorem lcm_positive {k : Nat} (d : Fin k → Nat) (hd : ∀ i, 0 < d i) :
    0 < Finset.univ.lcm d := by
  apply Nat.pos_of_ne_zero
  exact Finset.lcm_ne_zero_iff.mpr (fun i _ => Nat.ne_of_gt (hd i))

theorem interval_residues {k : Nat} (d : Fin k → Nat) (hd : ∀ i, 0 < d i)
    (lo hi : Int) (width : ((Finset.univ.lcm d : Nat) : Int) ≤ hi-lo+1) (x : Int) :
    ∃ y, lo ≤ y ∧ y ≤ hi ∧ (∀ i, y % (d i : Int) = x % (d i : Int)) := by
  let m : Int := (Finset.univ.lcm d : Nat)
  have hm : 0 < m := by dsimp [m]; exact_mod_cast lcm_positive d hd
  have hn := Int.emod_nonneg (x-lo) hm.ne'
  have hb := Int.emod_lt_of_pos (x-lo) hm
  change m ≤ _ at width
  refine ⟨lo + (x-lo)%m, by omega, by omega, (common_residues d _ _).mpr ?_⟩
  simpa only [add_sub_cancel] using (Int.mod_modEq (x-lo) m).add_left lo

theorem short_interval_omits {k : Nat} (d : Fin k → Nat)
    (lo hi : Int) (width : hi-lo+1 < ((Finset.univ.lcm d : Nat) : Int)) :
    ∀ y, lo ≤ y → y ≤ hi → ¬ ∀ i, y % (d i : Int) = (hi+1) % (d i : Int) := by
  intro y hy hz hr
  have hdiv := Int.modEq_iff_dvd.mp ((common_residues d y (hi+1)).mp hr)
  have hp : 0 < hi + 1 - y := by omega
  have hh := Int.le_of_dvd hp hdiv
  omega


/-- Residue requests need only be compatible. A sufficiently long interval of
winding numbers then realizes them simultaneously. -/
theorem frame_period {C : Type} (cap : C → Prop) (W : Nat → C → Int → Prop)
    (sound : ∀ n c w, 2 ≤ n → W n c w → cap c)
    (wide : ∀ n c, 2 ≤ n → 1 ≤ n / 3 → cap c → ∃ lo hi : Int,
      2 * ((n / 3 : Nat) : Int) - 1 ≤ hi-lo+1 ∧
      ∀ w, lo ≤ w → w ≤ hi → W n c w)
    (sharp : ∀ n, 2 ≤ n → ∃ c, cap c ∧ ∀ w, W n c w →
      1-((n/3 : Nat) : Int) ≤ w ∧ w ≤ ((n/3 : Nat) : Int)-1)
    {k : Nat} (d : Fin k → Nat) (hd : ∀ i, 0 < d i) (h : Nat) (hh : 2 ≤ h) :
    (∀ H, h ≤ H → ∀ c (z : Fin k → Int),
      (∃ w, W h c w ∧ ∀ i, w % (d i : Int) = z i % (d i : Int)) ↔
      (∃ w, W H c w ∧ ∀ i, w % (d i : Int) = z i % (d i : Int))) ↔
      Finset.univ.lcm d + 1 ≤ 2 * (h/3) := by
  let L := Finset.univ.lcm d
  change _ ↔ L+1 ≤ 2*(h/3)
  have Lpos : 0 < L := lcm_positive d hd
  have pick (n : Nat) (c : C) (hn : 2 ≤ n) (hw : L+1 ≤ 2*(n/3))
      (hc : cap c) (x : Int) :
      ∃ w, W n c w ∧ ∀ i, w % (d i : Int) = x % (d i : Int) := by
    obtain ⟨lo,hi,hlen,ha⟩ := wide n c hn (by omega) hc
    have hL : (L:Int) ≤ hi-lo+1 := by omega
    obtain ⟨w,hl,hu,hr⟩ := interval_residues d hd lo hi hL x
    exact ⟨w,ha w hl hu,hr⟩
  constructor
  · intro hall
    by_contra hshort
    obtain ⟨c,hc,hs⟩ := sharp h hh
    let q : Int := (h/3 : Nat)
    let H := h + 3*(L+3)
    have leH : h ≤ H := by dsimp [H]; omega
    have wH : L+1 ≤ 2*(H/3) := by dsimp [H]; omega
    have he := pick H c (by omega) wH hc q
    obtain ⟨w,hw,hr⟩ := (hall H leH c (fun _ => q)).mpr he
    obtain ⟨hlo,hhi⟩ := hs w hw
    have hwidth : (q-1)-(1-q)+1 < (L : Int) := by dsimp [q]; omega
    apply short_interval_omits d (1-q) (q-1) hwidth w hlo hhi
    simpa only [sub_add_cancel] using hr
  · intro enough H leH c z
    have hhH : 2 ≤ H := by omega
    have enoughH : L+1 ≤ 2*(H/3) := by omega
    constructor
    · rintro ⟨x,hx,hres⟩
      obtain ⟨y,hy,he⟩ := pick H c hhH enoughH (sound h c x hh hx) x
      exact ⟨y,hy,fun i => (he i).trans (hres i)⟩
    · rintro ⟨x,hx,hres⟩
      obtain ⟨y,hy,he⟩ := pick h c hh enough (sound H c x hhH hx) x
      exact ⟨y,hy,fun i => (he i).trans (hres i)⟩

end PEqualNP.Outside.L_lib_2393.Aux

namespace PEqualNP.Outside.L_lib_2393.Aux

theorem wideRungs (n : Nat) (C : Mark) (hn : 1 ≤ n/3) (hc : capsOK C) :
    ∃ lo hi : Int, 2*((n/3 : Nat) : Int)-1 ≤ hi-lo+1 ∧
    ∀ w, lo ≤ w → w ≤ hi → RungPair n C w := by
  obtain ⟨h0,h1,h2,h3,h6⟩ := capNumbers n C hc
  let jl := lastIndex n (C 1 1) (C 0 1) (C 1 2) (C 0 2)
  let jr := lastIndex n (C 2 1) (C 3 1) (C 2 2) (C 3 2)
  let base := windBase n (C 1 1) (C 0 1) (C 1 2) (C 0 2)
                          (C 2 1) (C 3 1) (C 2 2) (C 3 2) (capOffset C)
  have hl : (n:Int)/3-1 ≤ jl := lastIndex_bound _ _ _ _ _
  have hr : (n:Int)/3-1 ≤ jr := lastIndex_bound _ _ _ _ _
  refine ⟨base-jl,base+jr, by omega,?_⟩
  intro w hlo hhi
  simpa only [RungPair, ← add_sub_assoc] using
    (pair_interval (w:=w) h0 h1 h2 h3 h6).mpr ⟨by change 0 ≤ jl; omega,
      by change 0 ≤ jr; omega,hlo,hhi⟩

theorem sharpRungs (h : Nat) (w : Int) (hw : RungPair h (sharpMark h) w) :
    1-((h/3 : Nat) : Int) ≤ w ∧ w ≤ ((h/3 : Nat) : Int)-1 := by
  have hx := (sharp_pair h h rfl w).mp (by
    simpa only [RungPair,sharpMark_offset,sharpMark_b01,sharpMark_b11,
      sharpMark_t02,sharpMark_t12,sharpMark_b21,sharpMark_b31,sharpMark_t22,
      sharpMark_t32,← add_sub_assoc] using hw)
  omega

def gridFits {k : Nat} (d : Fin k → Nat) (n : Nat) (C : Mark) (z : Fin k → Int) : Prop :=
  ∃ f : Paint, gproper n f ∧ (∀ i j, f (gx i) (gy n j) = C i j) ∧
  ∃ w : Int, (∀ i, w % (d i : Int) = z i % (d i : Int)) ∧
    (∑ i ∈ Finset.range 2, (step (f (1+i) 1) (f (2+i) 1) -
       step (f (1+i) (n+1)) (f (2+i) (n+1)))) +
    (∑ j ∈ Finset.range n, (step (f 3 (1+j)) (f 3 (2+j)) -
       step (f 1 (1+j)) (f 1 (2+j)))) = 6*w

theorem gridFits_iff {k : Nat} (d : Fin k → Nat) (n : Nat) (C : Mark) (z : Fin k → Int) :
    gridFits d n C z ↔ ∃ w, gridAt n C w ∧ ∀ i, w % (d i : Int) = z i % (d i : Int) := by
  constructor
  · rintro ⟨f,hp,hm,w,hr,he⟩
    exact ⟨w,⟨f,hp,hm,he⟩,hr⟩
  · rintro ⟨w,⟨f,hp,hm,he⟩,hr⟩
    exact ⟨f,hp,hm,w,hr,he⟩

theorem gridPeriod (geo : ∀ n C w, 2 ≤ n → (gridAt n C w ↔ capsOK C ∧ RungPair n C w))
    {k : Nat} (d : Fin k → Nat) (hd : ∀ i, 0 < d i) (h : Nat) (hh : 2 ≤ h) :
    (∀ H, h ≤ H → ∀ C z, gridFits d h C z ↔ gridFits d H C z) ↔
    Finset.univ.lcm d+1 ≤ 2*(h/3) := by
  simp only [gridFits_iff]
  apply frame_period capsOK gridAt _ _ _ d hd h hh
  · exact fun n C w hn hw => ((geo n C w hn).mp hw).1
  · intro n C hn hq hc
    obtain ⟨l,u,hwidth,hw⟩ := wideRungs n C hq hc
    exact ⟨l,u,hwidth, fun w hl hu => (geo n C w hn).mpr ⟨hc,hw w hl hu⟩⟩
  · intro n hn
    exact ⟨sharpMark n,sharpMark_caps n,fun w hw =>
      sharpRungs n w ((geo n _ w hn).mp hw).2⟩

end PEqualNP.Outside.L_lib_2393.Aux

open PEqualNP.Outside.L_lib_2393.Aux

theorem PEqualNP.Outside.L_lib_2393 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ h k : Nat, 2 ≤ h → ∀ d : Fin k → Nat, (∀ i, 0 < d i) →
  let L := Finset.univ.lcm d
  let step := fun (u v : Fin 3) => if (u.val+1) % 3 = v.val then (1 : Int) else -1
  let fits := fun (H : Nat) (C : Fin 4 → Fin 4 → Fin 3) (z : Fin k → Int) =>
    let X := fun (i : Fin 4) => if i.val < 2 then i.val else i.val + 1
    let Y := fun (j : Fin 4) => if j.val < 2 then j.val else H + (j.val-1)
    let live := fun (x y : Nat) => ¬ (x = 2 ∧ 1 < y ∧ y < H+1)
    ∃ f : Nat → Nat → Fin 3,
      (∀ x ≤ 4, ∀ y ≤ H+2, live x y →
        (x < 4 → live (x+1) y → f x y ≠ f (x+1) y) ∧
        (y < H+2 → live x (y+1) → f x y ≠ f x (y+1))) ∧
      (∀ i j, f (X i) (Y j) = C i j) ∧
      ∃ w : Int, (∀ i, w % (d i : Int) = z i % (d i : Int)) ∧
        (∑ i ∈ Finset.range 2, (step (f (1+i) 1) (f (2+i) 1) -
          step (f (1+i) (H+1)) (f (2+i) (H+1)))) +
        (∑ j ∈ Finset.range H, (step (f 3 (1+j)) (f 3 (2+j)) -
          step (f 1 (1+j)) (f 1 (2+j)))) = 6*w
  (∀ H : Nat, h ≤ H → ∀ C : Fin 4 → Fin 4 → Fin 3, ∀ z : Fin k → Int,
    fits h C z ↔ fits H C z) ↔ L+1 ≤ 2*(h/3) := by
  intro h k hh d hd
  dsimp only
  have eqn := gridPeriod (fun _ C w hn => gridRungs_iff hn C w) d hd h hh
  unfold gridFits gproper gx gy glive step at eqn
  convert! eqn using 18
