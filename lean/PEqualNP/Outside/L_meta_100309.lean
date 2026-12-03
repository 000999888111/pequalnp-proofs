import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_100309

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev Masked (mask w : Nat) : Prop := w &&& mask = w

def bsel {α : Type} (c : Bool) (t f : α) : α := Bool.rec f t c
theorem bsel_true {α : Type} (t f : α) : bsel true t f = t := rfl
theorem bsel_false {α : Type} (t f : α) : bsel false t f = f := rfl

theorem beq_false_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b; rfl; exact absurd (Nat.eq_of_beq_eq_true e) h

theorem ne_of_beq_false {a b : Nat} (h : Nat.beq a b = false) : a ≠ b := by
  intro e; subst e; rw [Nat.beq_refl] at h; exact Bool.noConfusion h

theorem masked_zero (mask : Nat) : Masked mask 0 := by unfold Masked; simp
theorem masked_self (mask : Nat) : Masked mask mask := by unfold Masked; simp
theorem masked_land_right (mask w : Nat) : Masked mask (w &&& mask) := by
  unfold Masked; apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and]

theorem masked_xor {mask a b : Nat} (ha : Masked mask a) (hb : Masked mask b) :
    Masked mask (a ^^^ b) := by
  unfold Masked at ha hb ⊢
  apply Nat.eq_of_testBit_eq; intro i
  have ea := congrArg (fun x => x.testBit i) ha
  have eb := congrArg (fun x => x.testBit i) hb
  simp only [Nat.testBit_and, Nat.testBit_xor] at ea eb ⊢
  cases hm : mask.testBit i <;> simp_all

theorem masked_and {mask a b : Nat} (ha : Masked mask a) (hb : Masked mask b) :
    Masked mask (a &&& b) := by
  unfold Masked at ha hb ⊢
  apply Nat.eq_of_testBit_eq; intro i
  have ea := congrArg (fun x => x.testBit i) ha
  have eb := congrArg (fun x => x.testBit i) hb
  simp only [Nat.testBit_and] at ea eb ⊢
  cases hm : mask.testBit i <;> simp_all

theorem masked_or {mask a b : Nat} (ha : Masked mask a) (hb : Masked mask b) :
    Masked mask (a ||| b) := by
  unfold Masked at ha hb ⊢
  apply Nat.eq_of_testBit_eq; intro i
  have ea := congrArg (fun x => x.testBit i) ha
  have eb := congrArg (fun x => x.testBit i) hb
  simp only [Nat.testBit_and, Nat.testBit_or] at ea eb ⊢
  cases hm : mask.testBit i <;> simp_all

theorem xor_cancel_left (mask v : Nat) : mask ^^^ (mask ^^^ v) = v := by
  apply Nat.eq_of_testBit_eq; intro i; simp

theorem masked_sub_and {mask cut w : Nat} (sub : mask &&& cut = cut) :
    (w &&& mask) &&& cut = w &&& cut := by
  apply Nat.eq_of_testBit_eq; intro i
  have es := congrArg (fun x => x.testBit i) sub
  simp only [Nat.testBit_and] at es ⊢
  cases hc : cut.testBit i <;> simp_all

theorem masked_sub_xor {mask cut w : Nat} (sub : mask &&& cut = cut) :
    (mask ^^^ w) &&& cut = cut ^^^ (w &&& cut) := by
  apply Nat.eq_of_testBit_eq; intro i
  have es := congrArg (fun x => x.testBit i) sub
  simp only [Nat.testBit_and, Nat.testBit_xor] at es ⊢
  cases hc : cut.testBit i <;> simp_all

def canon (mask w : Nat) : Nat :=
  let v := w &&& mask
  bsel (Nat.beq v 0 || Nat.beq v mask) 0
    (let iv := mask ^^^ v; bsel (Nat.blt v iv) v iv)

theorem canon_zero (mask : Nat) : canon mask 0 = 0 := by unfold canon; simp [bsel]
theorem canon_self (mask : Nat) : canon mask mask = 0 := by unfold canon; simp [bsel]
theorem canon_land (mask w : Nat) : canon mask (w &&& mask) = canon mask w := by
  unfold canon; dsimp only; rw [masked_land_right mask w]

theorem canon_cases (mask w : Nat) :
    (canon mask w = 0 ∧ (w &&& mask = 0 ∨ w &&& mask = mask)) ∨
    (canon mask w ≠ 0 ∧ (canon mask w = w &&& mask ∨ canon mask w = mask ^^^ (w &&& mask))) := by
  unfold canon; dsimp only
  set v := w &&& mask
  by_cases hv0 : v = 0
  · left; rw [hv0]; simp [bsel]
  · by_cases hvm : v = mask
    · left; rw [hvm]; simp [bsel]
    · right
      rw [beq_false_ne hv0, beq_false_ne hvm]
      simp only [Bool.or_false, bsel_false]
      cases hlt : Nat.blt v (mask ^^^ v)
      · rw [bsel_false]
        refine ⟨?_, Or.inr rfl⟩
        intro hz; have e := congrArg (fun x => mask ^^^ x) hz
        rw [xor_cancel_left] at e; exact hvm (by simpa using e)
      · rw [bsel_true]; exact ⟨hv0, Or.inl rfl⟩

theorem canon_masked (mask w : Nat) : Masked mask (canon mask w) := by
  rcases canon_cases mask w with ⟨h0, _⟩ | ⟨_, h1 | h2⟩
  · rw [h0]; exact masked_zero mask
  · rw [h1]; exact masked_land_right mask w
  · rw [h2]; exact masked_xor (masked_self mask) (masked_land_right mask w)

theorem canon_xor_mask (mask w : Nat) : canon mask (mask ^^^ w) = canon mask w := by
  have hsub : (mask ^^^ w) &&& mask = mask ^^^ (w &&& mask) := masked_sub_xor (masked_self mask)
  unfold canon; dsimp only; rw [hsub]
  generalize hv : w &&& mask = v
  set iv := mask ^^^ v
  have hiv : mask ^^^ iv = v := xor_cancel_left mask v
  rw [hiv]
  by_cases hv0 : v = 0
  · have hivm : iv = mask := by simp [iv, hv0]
    rw [hv0, hivm]; simp [bsel]
  · by_cases hvm : v = mask
    · have hiv0 : iv = 0 := by simp [iv, hvm]
      rw [hvm, hiv0]; simp [bsel]
    · have hiv0 : iv ≠ 0 := by
        intro h; apply hvm; have e := congrArg (fun x => mask ^^^ x) h; rw [hiv] at e; simpa using e
      have hivm : iv ≠ mask := by
        intro h; apply hv0; have e := congrArg (fun x => mask ^^^ x) h; rw [hiv] at e; simpa using e
      rw [beq_false_ne hv0, beq_false_ne hvm, beq_false_ne hiv0, beq_false_ne hivm]
      simp only [Bool.or_false, bsel_false]
      have hne : v ≠ iv := by
        intro h
        have hm0 : mask = 0 := by
          apply Nat.eq_of_testBit_eq; intro i
          have ei := congrArg (fun x => x.testBit i) h
          simp only [iv, Nat.testBit_xor] at ei
          cases hv' : v.testBit i <;> cases hm' : mask.testBit i <;> simp_all
        have : v = 0 := by rw [← hv, hm0]; simp
        exact hv0 this
      by_cases hlt : v < iv
      · have h1 : Nat.blt v iv = true := Nat.blt_eq.mpr hlt
        have h2 : Nat.blt iv v = false := by cases h : Nat.blt iv v; rfl; have := Nat.blt_eq.mp h; omega
        rw [h1, h2, bsel_true, bsel_false]
      · have hgt : iv < v := by omega
        have h1 : Nat.blt v iv = false := by cases h : Nat.blt v iv; rfl; have := Nat.blt_eq.mp h; omega
        have h2 : Nat.blt iv v = true := Nat.blt_eq.mpr hgt
        rw [h1, h2, bsel_false, bsel_true]

theorem canon_idem (mask w : Nat) : canon mask (canon mask w) = canon mask w := by
  rcases canon_cases mask w with ⟨h0, _⟩ | ⟨_, h1 | h2⟩
  · rw [h0, canon_zero]
  · calc canon mask (canon mask w) = canon mask (w &&& mask) := by rw [h1]
      _ = canon mask w := canon_land mask w
  · calc canon mask (canon mask w) = canon mask (mask ^^^ (w &&& mask)) := by rw [h2]
      _ = canon mask (w &&& mask) := canon_xor_mask mask (w &&& mask)
      _ = canon mask w := canon_land mask w

theorem canon_submask {mask cut w : Nat} (sub : mask &&& cut = cut) (hc : canon mask w ≠ 0) :
    canon cut (canon mask w) = canon cut w := by
  rcases canon_cases mask w with ⟨h0, _⟩ | ⟨_, h1 | h2⟩
  · exact absurd h0 hc
  · rw [h1, ← canon_land cut (w &&& mask), masked_sub_and sub, canon_land]
  · rw [h2, ← canon_land cut (mask ^^^ (w &&& mask)), masked_sub_xor sub, masked_sub_and sub]
    rw [← masked_sub_xor (masked_self cut), canon_land, canon_xor_mask]

theorem canon_submask_zero {mask cut w : Nat} (sub : mask &&& cut = cut) (hc : canon mask w = 0) :
    canon cut w = 0 := by
  rcases canon_cases mask w with ⟨_, h0 | hm⟩ | ⟨hne, _⟩
  · rw [← canon_land cut w, ← masked_sub_and sub, h0]; simp [canon_zero]
  · rw [← canon_land cut w, ← masked_sub_and sub, hm, sub, canon_self]
  · exact absurd hc hne

theorem canon_submask_any {mask cut w : Nat} (sub : mask &&& cut = cut) :
    canon cut (canon mask w) = canon cut w := by
  by_cases h : canon mask w = 0
  · rw [h, canon_zero, (canon_submask_zero sub h).symm]
  · exact canon_submask sub h

theorem canon_sub_xor {mask cut w : Nat} (sub : mask &&& cut = cut) :
    canon cut (mask ^^^ w) = canon cut w := by
  rw [← canon_land cut (mask ^^^ w), masked_sub_xor sub, ← masked_sub_xor (masked_self cut),
    canon_land, canon_xor_mask]

theorem canon_testBit_eq {mask w p n : Nat} (hp : mask.testBit p = true) (hn : mask.testBit n = true) :
    ((canon mask w).testBit p = (canon mask w).testBit n) ↔ (w.testBit p = w.testBit n) := by
  rcases canon_cases mask w with ⟨h0, h1 | h2⟩ | ⟨_, h1 | h2⟩
  · rw [h0]
    have e1 := congrArg (fun x => x.testBit p) h1
    have e2 := congrArg (fun x => x.testBit n) h1
    simp [Nat.testBit_and, hp, hn] at e1 e2 ⊢; simp [e1, e2]
  · rw [h0]
    have e1 := congrArg (fun x => x.testBit p) h2
    have e2 := congrArg (fun x => x.testBit n) h2
    simp [Nat.testBit_and, hp, hn] at e1 e2 ⊢; simp [e1, e2]
  · rw [h1]; simp [Nat.testBit_and, hp, hn]
  · rw [h2]; simp [Nat.testBit_xor, Nat.testBit_and, hp, hn]

def binOp (mask op a b : Nat) : Nat :=
  bsel (Nat.beq op 0) (canon mask (a &&& b))
    (bsel (Nat.beq op 1) (canon mask (a ||| b))
      (bsel (Nat.beq op 2) (canon mask (a &&& (mask ^^^ b)))
        (canon mask ((mask ^^^ a) &&& b))))

theorem binOp_canon (mask op a b : Nat) : canon mask (binOp mask op a b) = binOp mask op a b := by
  unfold binOp
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false] <;> exact canon_idem mask _

theorem binOp_comm (mask op a b : Nat) (hop : op < 4) :
    ∃ op' < 4, binOp mask op a b = binOp mask op' b a := by
  have hland : a &&& b = b &&& a := by apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  have hlor : a ||| b = b ||| a := by apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_or, Bool.or_comm]
  have h23 : a &&& (mask ^^^ b) = (mask ^^^ b) &&& a := by apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  have h32 : (mask ^^^ a) &&& b = b &&& (mask ^^^ a) := by apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  rcases (show op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 by omega) with rfl | rfl | rfl | rfl
  · exact ⟨0, by omega, by change canon mask (a &&& b) = canon mask (b &&& a); rw [hland]⟩
  · exact ⟨1, by omega, by change canon mask (a ||| b) = canon mask (b ||| a); rw [hlor]⟩
  · exact ⟨3, by omega, by change canon mask (a &&& (mask ^^^ b)) = canon mask ((mask ^^^ b) &&& a); rw [h23]⟩
  · exact ⟨2, by omega, by change canon mask ((mask ^^^ a) &&& b) = canon mask (b &&& (mask ^^^ a)); rw [h32]⟩

theorem binOp_zero_left (mask op b : Nat) : binOp mask op 0 b = 0 ∨ binOp mask op 0 b = canon mask b := by
  unfold binOp
  have hmb : (mask ^^^ 0) &&& b = b &&& mask := by apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
  · right; rw [hmb, canon_land]
  · left; simp [canon_zero]
  · right; simp
  · right; simp
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]

theorem binOp_zero_right (mask op a : Nat) : binOp mask op a 0 = 0 ∨ binOp mask op a 0 = canon mask a := by
  unfold binOp
  have hma : a &&& (mask ^^^ 0) = a &&& mask := by simp
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
  · left; simp [canon_zero]
  · right; rw [hma, canon_land]
  · right; simp
  · right; simp
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]

theorem binOp_self (mask op a : Nat) : binOp mask op a a = 0 ∨ binOp mask op a a = canon mask a := by
  have h2 : canon mask (a &&& (mask ^^^ a)) = 0 := by
    rw [← canon_land]
    have : (a &&& (mask ^^^ a)) &&& mask = 0 := by
      apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
      cases a.testBit i <;> cases mask.testBit i <;> rfl
    rw [this, canon_zero]
  have h3 : canon mask ((mask ^^^ a) &&& a) = 0 := by
    rw [← canon_land]
    have : ((mask ^^^ a) &&& a) &&& mask = 0 := by
      apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
      cases a.testBit i <;> cases mask.testBit i <;> rfl
    rw [this, canon_zero]
  unfold binOp
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
  · left; exact h3
  · left; exact h2
  · right; simp
  · right; simp
  · right; simp
  · right; simp
  · right; simp
  · right; simp

theorem deMorgan_or_mask {mask a b : Nat} (ha : Masked mask a) (hb : Masked mask b) :
    mask ^^^ (a &&& b) = (mask ^^^ a) ||| (mask ^^^ b) := by
  unfold Masked at ha hb
  apply Nat.eq_of_testBit_eq; intro i
  have ea := congrArg (fun x => x.testBit i) ha
  have eb := congrArg (fun x => x.testBit i) hb
  simp only [Nat.testBit_and] at ea eb
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
  cases hm : mask.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all

theorem canon_and_in_binOp (mask x y : Nat) :
    canon mask (x &&& y) = 0 ∨ canon mask (x &&& y) = canon mask x ∨ canon mask (x &&& y) = canon mask y ∨
    ∃ op < 4, canon mask (x &&& y) = binOp mask op (canon mask x) (canon mask y) := by
  have hxy : canon mask (x &&& y) = canon mask ((x &&& mask) &&& (y &&& mask)) := by
    rw [← canon_land mask (x &&& y), ← canon_land mask ((x &&& mask) &&& (y &&& mask))]
    congr 1; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and]
    cases x.testBit i <;> cases y.testBit i <;> cases mask.testBit i <;> rfl
  rw [hxy]
  have hvxm : Masked mask (x &&& mask) := masked_land_right mask x
  have hvym : Masked mask (y &&& mask) := masked_land_right mask y
  rcases canon_cases mask x with ⟨hx0, hx1 | hx2⟩ | ⟨_, hx1 | hx2⟩
  · left; rw [hx1]; simp [canon_zero]
  · right; right; left; rw [hx2]
    have : mask &&& (y &&& mask) = y &&& mask := by
      apply Nat.eq_of_testBit_eq; intro i; have e := congrArg (fun t => t.testBit i) hvym
      simp only [Nat.testBit_and] at e ⊢; rw [Bool.and_comm]; exact e
    rw [this, canon_land]
  · rcases canon_cases mask y with ⟨hy0, hy1 | hy2⟩ | ⟨_, hy1 | hy2⟩
    · left; rw [hy1]; simp [canon_zero]
    · right; left; rw [hy2, hvxm, canon_land]
    · right; right; right; refine ⟨0, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask (canon mask x &&& canon mask y); rw [hx1, hy1]
    · right; right; right; refine ⟨2, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask (canon mask x &&& (mask ^^^ canon mask y)); rw [hx1, hy2, xor_cancel_left]
  · rcases canon_cases mask y with ⟨hy0, hy1 | hy2⟩ | ⟨_, hy1 | hy2⟩
    · left; rw [hy1]; simp [canon_zero]
    · right; left; rw [hy2, hvxm, canon_land]
    · right; right; right; refine ⟨3, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask ((mask ^^^ canon mask x) &&& canon mask y); rw [hx2, hy1, xor_cancel_left]
    · right; right; right; refine ⟨1, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask (canon mask x ||| canon mask y)
      rw [hx2, hy2, ← deMorgan_or_mask hvxm hvym, canon_xor_mask]

theorem canon_or_in_binOp (mask x y : Nat) :
    canon mask (x ||| y) = 0 ∨ canon mask (x ||| y) = canon mask x ∨ canon mask (x ||| y) = canon mask y ∨
    ∃ op < 4, canon mask (x ||| y) = binOp mask op (canon mask x) (canon mask y) := by
  have hxy : canon mask (x ||| y) = canon mask ((mask ^^^ x) &&& (mask ^^^ y)) := by
    rw [← canon_xor_mask mask (x ||| y), ← canon_land mask (mask ^^^ (x ||| y)), ← canon_land mask ((mask ^^^ x) &&& (mask ^^^ y))]
    congr 1; apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
    cases mask.testBit i <;> cases x.testBit i <;> cases y.testBit i <;> rfl
  rw [hxy]; have h := canon_and_in_binOp mask (mask ^^^ x) (mask ^^^ y); rwa [canon_xor_mask, canon_xor_mask] at h

theorem canon_sub_binOp {mask cut op a b : Nat} (sub : mask &&& cut = cut) :
    canon cut (binOp mask op a b) = 0 ∨ canon cut (binOp mask op a b) = canon cut a ∨
    canon cut (binOp mask op a b) = canon cut b ∨
    ∃ op' < 4, canon cut (binOp mask op a b) = binOp cut op' (canon cut a) (canon cut b) := by
  have hmx1 : canon cut ((mask ^^^ a) &&& b) = canon cut ((cut ^^^ a) &&& b) := by
    rw [← canon_land cut ((mask ^^^ a) &&& b), ← canon_land cut ((cut ^^^ a) &&& b)]
    congr 1; apply Nat.eq_of_testBit_eq; intro i
    have es := congrArg (fun t => t.testBit i) sub
    simp only [Nat.testBit_and] at es; simp only [Nat.testBit_and, Nat.testBit_xor]
    cases hc : cut.testBit i; simp; simp only [hc, Bool.and_true] at es ⊢; rw [es]
  have hmx2 : canon cut (a &&& (mask ^^^ b)) = canon cut (a &&& (cut ^^^ b)) := by
    rw [← canon_land cut (a &&& (mask ^^^ b)), ← canon_land cut (a &&& (cut ^^^ b))]
    congr 1; apply Nat.eq_of_testBit_eq; intro i
    have es := congrArg (fun t => t.testBit i) sub
    simp only [Nat.testBit_and] at es; simp only [Nat.testBit_and, Nat.testBit_xor]
    cases hc : cut.testBit i; simp; simp only [hc, Bool.and_true] at es ⊢; rw [es]
  have hbin_eq : binOp mask op a b = canon mask (a &&& b) ∨ binOp mask op a b = canon mask (a ||| b) ∨
      binOp mask op a b = canon mask (a &&& (mask ^^^ b)) ∨ binOp mask op a b = canon mask ((mask ^^^ a) &&& b) := by
    unfold binOp; cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp [bsel]
  rcases hbin_eq with h | h | h | h <;> rw [h, canon_submask_any sub]
  · exact canon_and_in_binOp cut a b
  · exact canon_or_in_binOp cut a b
  · rw [hmx2]; have h := canon_and_in_binOp cut a (cut ^^^ b); rwa [canon_xor_mask] at h
  · rw [hmx1]; have h := canon_and_in_binOp cut (cut ^^^ a) b; rwa [canon_xor_mask] at h

def Avail (bank : List Nat) (w : Nat) : Prop := w = 0 ∨ w ∈ bank
def GateBin (mask : Nat) (bank : List Nat) (v : Nat) : Prop :=
  ∃ a b op, op < 4 ∧ Avail bank a ∧ Avail bank b ∧ v = binOp mask op a b
def BuildsBin (mask : Nat) (bank : List Nat) : List Nat → Prop
  | [] => True
  | v :: vs => GateBin mask bank v ∧ BuildsBin mask (v :: bank) vs

def LowerBin2 (mask : Nat) (stock : List Nat) (g1 g2 m : Nat) : Prop :=
  ∀ vs, BuildsBin mask stock vs → Avail (vs ++ stock) g1 → Avail (vs ++ stock) g2 → m ≤ vs.length

theorem avail_weaken {b1 b2 : List Nat} (sub : ∀ w ∈ b1, w ∈ b2) {w : Nat} (h : Avail b1 w) : Avail b2 w := by
  rcases h with rfl | h; exact Or.inl rfl; exact Or.inr (sub w h)
theorem gate_weaken {mask : Nat} {b1 b2 : List Nat} (sub : ∀ w ∈ b1, w ∈ b2) {v : Nat} (h : GateBin mask b1 v) : GateBin mask b2 v := by
  obtain ⟨a, b, op, hop, ha, hb, hv⟩ := h; exact ⟨a, b, op, hop, avail_weaken sub ha, avail_weaken sub hb, hv⟩
theorem builds_weaken {mask : Nat} {b1 b2 vs : List Nat} (sub : ∀ w ∈ b1, w ∈ b2) (h : BuildsBin mask b1 vs) : BuildsBin mask b2 vs := by
  induction vs generalizing b1 b2 with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨gate_weaken sub h.1, ih ?_ h.2⟩
    intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (sub w hw)
theorem builds_append {mask : Nat} {roots first second : List Nat}
    (h1 : BuildsBin mask roots first) (h2 : BuildsBin mask (first ++ roots) second) :
    BuildsBin mask roots (first ++ second) := by
  induction first generalizing roots with
  | nil => exact h2
  | cons v vs ih =>
    refine ⟨h1.1, ih h1.2 ?_⟩
    exact builds_weaken (fun w hw => by simp only [List.mem_append, List.mem_cons] at hw ⊢; tauto) h2

def dropIf (drop : Bool) (x : Nat) (S : Finset Nat) : Finset Nat := if drop then S.erase x else S
theorem dropIf_subset (drop : Bool) (x : Nat) (S : Finset Nat) : dropIf drop x S ⊆ S := by
  unfold dropIf; split; exact Finset.erase_subset _ _; exact Finset.Subset.refl _
theorem dropIf_card_le (drop : Bool) (x : Nat) (S : Finset Nat) : S.card ≤ (dropIf drop x S).card + 1 := by
  unfold dropIf; split
  · by_cases hx : x ∈ S; have := Finset.card_erase_add_one hx; omega; rw [Finset.erase_eq_of_notMem hx]; omega
  · omega

def goalSet (g1 g2 : Nat) : Finset Nat :=
  (if g1 = 0 then ∅ else {g1}) ∪ (if g2 = 0 then ∅ else {g2})

def numGoals (g1 g2 : Nat) : Nat :=
  Bool.rec (Bool.rec (Bool.rec 2 1 (Nat.beq g1 g2)) 1 (Nat.beq g2 0)) 1 (Nat.beq g1 0)

theorem zero_not_mem_goalSet (g1 g2 : Nat) : 0 ∉ goalSet g1 g2 := by
  unfold goalSet; by_cases h1 : g1 = 0 <;> by_cases h2 : g2 = 0 <;> simp [h1, h2]
  · exact Ne.symm h2
  · exact Ne.symm h1
  · exact ⟨Ne.symm h1, Ne.symm h2⟩

theorem goalSet_card_le (g1 g2 : Nat) : (goalSet g1 g2).card ≤ numGoals g1 g2 := by
  unfold goalSet numGoals
  by_cases h1 : g1 = 0 <;> by_cases h2 : g2 = 0
  · simp [h1, h2]
  · simp [h1, h2]
  · rw [beq_false_ne h1]; simp [h1, h2]
  · by_cases heq : g1 = g2
    · rw [beq_false_ne h1, beq_false_ne h2]; simp [h2, heq]
    · rw [beq_false_ne h1, beq_false_ne h2, beq_false_ne heq]
      simp only [h1, h2, ite_false]
      exact le_trans (Finset.card_union_le _ _) (by simp)

inductive LiveBin2 (mask g1 g2 : Nat) : Nat → Finset Nat → Prop
  | done : LiveBin2 mask g1 g2 0 (goalSet g1 g2)
  | step {k : Nat} {S : Finset Nat} {a b op : Nat}
      (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hop : op < 4)
      (hz : binOp mask op a b ≠ 0) (hf : binOp mask op a b ∉ S) (keepA keepB : Bool) :
      LiveBin2 mask g1 g2 k (insert (binOp mask op a b) (dropIf (!keepA) a (dropIf (!keepB) b S))) →
      LiveBin2 mask g1 g2 (k + 1) S

theorem liveBin2_zero_not_mem {mask g1 g2 k : Nat} {S : Finset Nat} (h : LiveBin2 mask g1 g2 k S) : 0 ∉ S := by
  induction h with
  | done => exact zero_not_mem_goalSet g1 g2
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    intro h0; apply ih; apply Finset.mem_insert_of_mem; unfold dropIf; split
    · apply Finset.mem_erase.mpr; refine ⟨ha0.symm, ?_⟩
      split; exact Finset.mem_erase.mpr ⟨hb0.symm, h0⟩; exact h0
    · split; exact Finset.mem_erase.mpr ⟨hb0.symm, h0⟩; exact h0

theorem liveBin2_card_le {mask g1 g2 k : Nat} {S : Finset Nat} (h : LiveBin2 mask g1 g2 k S) :
    S.card ≤ k + numGoals g1 g2 := by
  induction h with
  | done => have := goalSet_card_le g1 g2; omega
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    set z := binOp mask op a b
    have h1 := dropIf_card_le (!keepB) b S
    have h2 := dropIf_card_le (!keepA) a (dropIf (!keepB) b S)
    have hz' : z ∉ dropIf (!keepA) a (dropIf (!keepB) b S) := fun hm => hf (dropIf_subset _ _ _ (dropIf_subset _ _ _ hm))
    have h3 : (insert z (dropIf (!keepA) a (dropIf (!keepB) b S))).card =
        (dropIf (!keepA) a (dropIf (!keepB) b S)).card + 1 := Finset.card_insert_of_notMem hz'
    omega

theorem liveBin2_missing_le {mask g1 g2 k : Nat} {S : Finset Nat} (h : LiveBin2 mask g1 g2 k S) :
    (if g1 ≠ 0 ∧ g1 ∉ S then 1 else 0) + (if g2 ≠ 0 ∧ g2 ≠ g1 ∧ g2 ∉ S then 1 else 0) ≤ k := by
  induction h with
  | done =>
    have h1 : ¬ (g1 ≠ 0 ∧ g1 ∉ goalSet g1 g2) := by rintro ⟨hne, hn⟩; apply hn; unfold goalSet; simp [hne]
    have h2 : ¬ (g2 ≠ 0 ∧ g2 ≠ g1 ∧ g2 ∉ goalSet g1 g2) := by rintro ⟨hne, _, hn⟩; apply hn; unfold goalSet; simp [hne]
    simp [h1, h2]
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    set z := binOp mask op a b
    set S' := insert z (dropIf (!keepA) a (dropIf (!keepB) b S))
    have hsub : ∀ w, w ∉ S → w ≠ z → w ∉ S' := by
      intro w hw hne hm; rcases Finset.mem_insert.mp hm with rfl | hm
      · exact hne rfl
      · exact hw (dropIf_subset _ _ _ (dropIf_subset _ _ _ hm))
    have hA : (if g1 ≠ 0 ∧ g1 ∉ S then 1 else 0) + (if g2 ≠ 0 ∧ g2 ≠ g1 ∧ g2 ∉ S then 1 else 0) ≤
        (if g1 ≠ 0 ∧ g1 ∉ S' then 1 else 0) + (if g2 ≠ 0 ∧ g2 ≠ g1 ∧ g2 ∉ S' then 1 else 0) + 1 := by
      by_cases h1 : g1 ≠ 0 ∧ g1 ∉ S <;> by_cases h2 : g2 ≠ 0 ∧ g2 ≠ g1 ∧ g2 ∉ S
      · rw [if_pos h1, if_pos h2]
        by_cases e1 : g1 = z
        · have h2' : g2 ≠ 0 ∧ g2 ≠ g1 ∧ g2 ∉ S' := ⟨h2.1, h2.2.1, hsub g2 h2.2.2 (fun h => h2.2.1 (h.trans e1.symm))⟩
          rw [if_pos h2']; omega
        · have h1' : g1 ≠ 0 ∧ g1 ∉ S' := ⟨h1.1, hsub g1 h1.2 e1⟩
          rw [if_pos h1']; omega
      · rw [if_pos h1, if_neg h2]; omega
      · rw [if_neg h1, if_pos h2]; omega
      · rw [if_neg h1, if_neg h2]; omega
    change (if g1 ≠ 0 ∧ g1 ∉ S' then 1 else 0) + (if g2 ≠ 0 ∧ g2 ≠ g1 ∧ g2 ∉ S' then 1 else 0) ≤ k at ih
    omega

theorem extractLiveBin2_aux {mask g1 g2 : Nat} :
    ∀ (vs bank : List Nat) (k : Nat) (L : Finset Nat),
      BuildsBin mask bank vs → (∀ w ∈ bank, canon mask w = w) →
      L ⊆ (vs ++ bank).toFinset → LiveBin2 mask g1 g2 k L →
      ∃ k' S, k' ≤ k + vs.length ∧ S ⊆ bank.toFinset ∧ LiveBin2 mask g1 g2 k' S
  | [], bank, k, L, _, _, hsub, hlive => ⟨k, L, by simp, hsub, hlive⟩
  | v :: vs, bank, k, L, hbuild, hcb, hsub, hlive => by
    have hcv : canon mask v = v := by obtain ⟨a, b, op, _, _, _, rfl⟩ := hbuild.1; exact binOp_canon mask op a b
    have hcb' : ∀ w ∈ v :: bank, canon mask w = w := by
      intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hcv; exact hcb w hw
    have hsub' : L ⊆ (vs ++ (v :: bank)).toFinset := by
      intro w hw; have := hsub hw
      simp only [List.toFinset_append, List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at this ⊢; tauto
    obtain ⟨k1, L1, hk1, hL1sub, hlive1⟩ := extractLiveBin2_aux vs (v :: bank) k L hbuild.2 hcb' hsub' hlive
    by_cases hv : v ∈ L1 ∧ v ∉ bank
    · obtain ⟨hvL, hvb⟩ := hv
      have hv0 : v ≠ 0 := fun h0 => liveBin2_zero_not_mem hlive1 (h0 ▸ hvL)
      obtain ⟨a, b, op, hop, haA, hbA, hvEq⟩ := hbuild.1
      have ha0 : a ≠ 0 := by
        intro h0; subst h0; rcases binOp_zero_left mask op b with h | h
        · exact hv0 (hvEq.trans h)
        · rcases hbA with rfl | hbM
          · rw [canon_zero] at h; exact hv0 (hvEq.trans h)
          · rw [hcb b hbM] at h; exact hvb ((hvEq.trans h) ▸ hbM)
      have hb0 : b ≠ 0 := by
        intro h0; subst h0; rcases binOp_zero_right mask op a with h | h
        · exact hv0 (hvEq.trans h)
        · rcases haA with rfl | haM
          · rw [canon_zero] at h; exact hv0 (hvEq.trans h)
          · rw [hcb a haM] at h; exact hvb ((hvEq.trans h) ▸ haM)
      have haM : a ∈ bank := haA.resolve_left ha0
      have hbM : b ∈ bank := hbA.resolve_left hb0
      have hab : a ≠ b := by
        intro h; subst h; rcases binOp_self mask op a with h0 | ha'
        · exact hv0 (hvEq.trans h0)
        · rw [hcb a haM] at ha'; exact hvb ((hvEq.trans ha') ▸ haM)
      set R := L1.erase v
      set S := insert a (insert b R)
      have hSsub : S ⊆ bank.toFinset := by
        intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
        · exact List.mem_toFinset.mpr haM
        · rcases Finset.mem_insert.mp hw with rfl | hw
          · exact List.mem_toFinset.mpr hbM
          · have h1 := hL1sub (Finset.mem_of_mem_erase hw)
            simp only [List.toFinset_cons, Finset.mem_insert] at h1
            exact h1.resolve_left (Finset.ne_of_mem_erase hw)
      have hvNotS : v ∉ S := by
        intro hm; rcases Finset.mem_insert.mp hm with rfl | hm; exact hvb haM
        rcases Finset.mem_insert.mp hm with rfl | hm; exact hvb hbM
        exact (Finset.notMem_erase v L1) hm
      have hL1eq : insert v (dropIf (!(decide (a ∈ R))) a (dropIf (!(decide (b ∈ R))) b S)) = L1 := by
        ext w; by_cases haR : a ∈ R <;> by_cases hbR : b ∈ R
        · simp only [haR, hbR, decide_true, Bool.not_true, Bool.false_eq_true, dropIf, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | rfl | rfl | ⟨_, hw⟩); exact hvL; exact (Finset.mem_erase.mp haR).2; exact (Finset.mem_erase.mp hbR).2; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h; exact Or.inr (Or.inr (Or.inr ⟨h, hw⟩))
        · simp only [haR, hbR, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, dropIf, ite_true, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hwb, rfl | rfl | ⟨_, hw⟩⟩); exact hvL; exact (Finset.mem_erase.mp haR).2; exact absurd rfl hwb; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h
            refine Or.inr ⟨?_, Or.inr (Or.inr ⟨h, hw⟩)⟩; intro hwb; subst hwb; exact hbR (Finset.mem_erase.mpr ⟨h, hw⟩)
        · simp only [haR, hbR, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, dropIf, ite_true, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hwa, rfl | rfl | ⟨_, hw⟩⟩); exact hvL; exact absurd rfl hwa; exact (Finset.mem_erase.mp hbR).2; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h
            refine Or.inr ⟨?_, Or.inr (Or.inr ⟨h, hw⟩)⟩; intro hwa; subst hwa; exact haR (Finset.mem_erase.mpr ⟨h, hw⟩)
        · simp only [haR, hbR, decide_false, Bool.not_false, dropIf, ite_true, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hwa, hwb, rfl | rfl | ⟨_, hw⟩⟩); exact hvL; exact absurd rfl hwa; exact absurd rfl hwb; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h
            refine Or.inr ⟨?_, ?_, Or.inr (Or.inr ⟨h, hw⟩)⟩
            · intro hwa; subst hwa; exact haR (Finset.mem_erase.mpr ⟨h, hw⟩)
            · intro hwb; subst hwb; exact hbR (Finset.mem_erase.mpr ⟨h, hw⟩)
      refine ⟨k1 + 1, S, by simp only [List.length_cons]; omega, hSsub, ?_⟩
      apply LiveBin2.step (a := a) (b := b) (op := op)
        (Finset.mem_insert_self a _) (Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
        hab ha0 hb0 hop (hvEq ▸ hv0) (hvEq ▸ hvNotS) (decide (a ∈ R)) (decide (b ∈ R))
      rw [← hvEq, hL1eq]; exact hlive1
    · refine ⟨k1, L1, by simp only [List.length_cons]; omega, ?_, hlive1⟩
      intro w hw; have h1 := hL1sub hw
      simp only [List.toFinset_cons, Finset.mem_insert] at h1
      rcases h1 with rfl | h1
      · have hvb : w ∈ bank := by by_contra hnb; exact hv ⟨hw, hnb⟩
        exact List.mem_toFinset.mpr hvb
      · exact h1

theorem extractLiveBin2 {mask g1 g2 : Nat} {stock vs : List Nat}
    (hcs : ∀ w ∈ stock, canon mask w = w) (hbuild : BuildsBin mask stock vs)
    (hhit1 : Avail (vs ++ stock) g1) (hhit2 : Avail (vs ++ stock) g2) :
    ∃ k S, k ≤ vs.length ∧ S ⊆ stock.toFinset ∧ LiveBin2 mask g1 g2 k S := by
  have hsub : goalSet g1 g2 ⊆ (vs ++ stock).toFinset := by
    intro w hw; unfold goalSet at hw
    rcases Finset.mem_union.mp hw with h1 | h2
    · by_cases h0 : g1 = 0; simp [h0] at h1
      simp [h0] at h1; subst h1; exact List.mem_toFinset.mpr (hhit1.resolve_left h0)
    · by_cases h0 : g2 = 0; simp [h0] at h2
      simp [h0] at h2; subst h2; exact List.mem_toFinset.mpr (hhit2.resolve_left h0)
  obtain ⟨k, S, hk, hS, hL⟩ := extractLiveBin2_aux vs stock 0 (goalSet g1 g2) hbuild hcs hsub LiveBin2.done
  exact ⟨k, S, by omega, hS, hL⟩

theorem liveBin2_agrees {mask g1 g2 k p n : Nat} {S : Finset Nat}
    (hp : mask.testBit p = true) (hn : mask.testBit n = true)
    (h : LiveBin2 mask g1 g2 k S) (hag : ∀ w ∈ S, w.testBit p = w.testBit n) :
    ∀ g ∈ goalSet g1 g2, g.testBit p = g.testBit n := by
  induction h with
  | done => exact hag
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    apply ih; intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
    · have ea := hag a ha; have eb := hag b hb
      unfold binOp; cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
      all_goals rw [canon_testBit_eq hp hn]
      all_goals simp [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, hp, hn, ea, eb]
    · exact hag w (dropIf_subset _ _ _ (dropIf_subset _ _ _ hw))

def forceW {α : Type} (w : Nat) (k : Nat → α) : α := Nat.rec (k 0) (fun m _ => k (m + 1)) w
theorem forceW_eq {α : Type} (w : Nat) (k : Nat → α) : forceW w k = k w := by cases w <;> rfl
def forceWs (ws : List Nat) (k : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun w _ next k => forceW w (fun v => next (fun rest => k (v :: rest)))) ws) k
theorem forceWs_eq (ws : List Nat) (k : List Nat → Bool) : forceWs ws k = k ws := by
  induction ws generalizing k with
  | nil => rfl
  | cons w ws ih => change forceW w (fun v => forceWs ws (fun rest => k (v :: rest))) = _; rw [forceW_eq, ih]

def dagPart (ws : List Nat) : Nat → Nat → Bool :=
  List.rec (fun p n => Bool.rec (Nat.beq n 0) true (Nat.beq p 0))
    (fun w _ rest p n =>
      Bool.rec
        (Bool.rec
          (forceW (Nat.land p w) (fun up =>
            forceW (Nat.land n w) (fun down =>
              Bool.rec false
                (forceW (Nat.xor p up) (fun offP =>
                  forceW (Nat.xor n down) (rest offP)))
                (rest up down))))
          true (Nat.beq n 0))
        true (Nat.beq p 0)) ws

theorem offBits {v w i : Nat} (h : (v ^^^ (v &&& w)).testBit i = true) : v.testBit i = true ∧ w.testBit i = false := by
  rw [Nat.testBit_xor, Nat.testBit_and] at h
  cases hv : v.testBit i <;> cases hw : w.testBit i <;> simp [hv, hw] at h ⊢

theorem dagPart_sound {ws : List Nat} {pos neg : Nat} (fail : dagPart ws pos neg = false) :
    ∃ p n, pos.testBit p = true ∧ neg.testBit n = true ∧ ∀ w ∈ ws, w.testBit p = w.testBit n := by
  have nonempty {w : Nat} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
    by_contra! all; apply hn; apply Nat.eq_of_testBit_eq; intro i; simp [all i]
  induction ws generalizing pos neg with
  | nil =>
    change Bool.rec (Nat.beq neg 0) true (Nat.beq pos 0) = false at fail
    cases hp0 : Nat.beq pos 0; swap; rw [hp0] at fail; contradiction
    rw [hp0] at fail
    obtain ⟨p, hp⟩ := nonempty (ne_of_beq_false hp0)
    obtain ⟨n, hn⟩ := nonempty (ne_of_beq_false fail)
    exact ⟨p, n, hp, hn, by simp⟩
  | cons w ws ih =>
    change Bool.rec (Bool.rec (forceW (Nat.land pos w) (fun up =>
      forceW (Nat.land neg w) (fun down =>
        Bool.rec false (forceW (Nat.xor pos up) (fun offP => forceW (Nat.xor neg down) (dagPart ws offP)))
          (dagPart ws up down)))) true (Nat.beq neg 0)) true (Nat.beq pos 0) = false at fail
    cases hp0 : Nat.beq pos 0; swap; rw [hp0] at fail; contradiction
    cases hn0 : Nat.beq neg 0; swap; rw [hp0, hn0] at fail; contradiction
    rw [hp0, hn0] at fail; dsimp only at fail; simp only [forceW_eq] at fail
    cases hon : dagPart ws (Nat.land pos w) (Nat.land neg w)
    · obtain ⟨p, n, hp, hn, ag⟩ := ih hon
      change (pos &&& w).testBit p = true at hp
      change (neg &&& w).testBit n = true at hn
      rw [Nat.testBit_and, Bool.and_eq_true] at hp hn
      refine ⟨p, n, hp.1, hn.1, fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha; rw [hp.2, hn.2]; exact ag a ha
    · rw [hon] at fail; dsimp only at fail
      obtain ⟨p, n, hp, hn, ag⟩ := ih fail
      have hp' := offBits hp; have hn' := offBits hn
      refine ⟨p, n, hp'.1, hn'.1, fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha; rw [hp'.2, hn'.2]; exact ag a ha

theorem dagPart_live2 {mask g1 g2 k : Nat} {ws : List Nat} {g : Nat}
    (hg : g ∈ goalSet g1 g2) (hgm : Masked mask g) (hlive : LiveBin2 mask g1 g2 k ws.toFinset) :
    dagPart ws g (mask ^^^ g) = true := by
  by_contra hf
  have hfalse : dagPart ws g (mask ^^^ g) = false := by cases h : dagPart ws g (mask ^^^ g) <;> simp_all
  obtain ⟨p, n, hp, hn, ag⟩ := dagPart_sound hfalse
  have hpm : mask.testBit p = true := by
    have e := congrArg (fun x => x.testBit p) hgm; simp only [Nat.testBit_and, hp, Bool.true_and] at e; exact e
  have hnm : mask.testBit n = true ∧ g.testBit n = false := by
    rw [Nat.testBit_xor] at hn
    have imp : g.testBit n = true → mask.testBit n = true := by
      intro hg'; have e := congrArg (fun x => x.testBit n) hgm; simp only [Nat.testBit_and, hg', Bool.true_and] at e; exact e
    cases hm : mask.testBit n <;> cases hg' : g.testBit n <;> simp_all
  have eq := liveBin2_agrees hpm hnm.1 hlive (fun w hw => ag w (List.mem_toFinset.mp hw)) g hg
  rw [hp, hnm.2] at eq; exact Bool.noConfusion eq

def monoPart (ws : List Nat) : Nat → Nat → Bool :=
  List.rec (fun p n => Bool.rec (Nat.beq n 0) true (Nat.beq p 0))
    (fun w _ rest p n =>
      Bool.rec
        (Bool.rec
          (forceW (Nat.land p w) (fun p1 =>
            forceW (Nat.land n w) (fun n1 =>
              Bool.rec false
                (forceW (Nat.xor p p1) (fun p0 =>
                  forceW (Nat.xor n n1) (fun n0 =>
                    Bool.rec false (rest p0 n1) (rest p0 n0))))
                (rest p1 n1))))
          true (Nat.beq n 0))
        true (Nat.beq p 0)) ws

theorem monoPart_sound {ws : List Nat} {pos neg : Nat} (fail : monoPart ws pos neg = false) :
    ∃ p n, pos.testBit p = true ∧ neg.testBit n = true ∧
      ∀ w ∈ ws, w.testBit p = true → w.testBit n = true := by
  have nonempty {w : Nat} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
    by_contra! all; apply hn; apply Nat.eq_of_testBit_eq; intro i; simp [all i]
  induction ws generalizing pos neg with
  | nil =>
    change Bool.rec (Nat.beq neg 0) true (Nat.beq pos 0) = false at fail
    cases hp0 : Nat.beq pos 0; swap; rw [hp0] at fail; contradiction
    rw [hp0] at fail
    obtain ⟨p, hp⟩ := nonempty (ne_of_beq_false hp0)
    obtain ⟨n, hn⟩ := nonempty (ne_of_beq_false fail)
    exact ⟨p, n, hp, hn, by simp⟩
  | cons w ws ih =>
    change Bool.rec (Bool.rec (forceW (Nat.land pos w) (fun p1 =>
      forceW (Nat.land neg w) (fun n1 =>
        Bool.rec false (forceW (Nat.xor pos p1) (fun p0 => forceW (Nat.xor neg n1) (fun n0 =>
          Bool.rec false (monoPart ws p0 n1) (monoPart ws p0 n0))))
          (monoPart ws p1 n1)))) true (Nat.beq neg 0)) true (Nat.beq pos 0) = false at fail
    cases hp0 : Nat.beq pos 0; swap; rw [hp0] at fail; contradiction
    cases hn0 : Nat.beq neg 0; swap; rw [hp0, hn0] at fail; contradiction
    rw [hp0, hn0] at fail; dsimp only at fail; simp only [forceW_eq] at fail
    cases h11 : monoPart ws (Nat.land pos w) (Nat.land neg w)
    · obtain ⟨p, n, hp, hn, ag⟩ := ih h11
      change (pos &&& w).testBit p = true at hp
      change (neg &&& w).testBit n = true at hn
      rw [Nat.testBit_and, Bool.and_eq_true] at hp hn
      refine ⟨p, n, hp.1, hn.1, fun a ha hwp => ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha; exact hn.2; exact ag a ha hwp
    · rw [h11] at fail; dsimp only at fail
      cases h00 : monoPart ws (Nat.xor pos (Nat.land pos w)) (Nat.xor neg (Nat.land neg w))
      · obtain ⟨p, n, hp, hn, ag⟩ := ih h00
        have hp' := offBits hp; have hn' := offBits hn
        refine ⟨p, n, hp'.1, hn'.1, fun a ha hwp => ?_⟩
        rcases List.mem_cons.mp ha with rfl | ha; rw [hp'.2] at hwp; exact Bool.noConfusion hwp; exact ag a ha hwp
      · rw [h00] at fail; dsimp only at fail
        obtain ⟨p, n, hp, hn, ag⟩ := ih fail
        have hp' := offBits hp
        change (neg &&& w).testBit n = true at hn
        rw [Nat.testBit_and, Bool.and_eq_true] at hn
        refine ⟨p, n, hp'.1, hn.1, fun a ha hwp => ?_⟩
        rcases List.mem_cons.mp ha with rfl | ha; exact hn.2; exact ag a ha hwp

def flatSet (cut : Nat) (S : Finset Nat) : Finset Nat := S.filter (fun w => Nat.beq (canon cut w) 0)
theorem flatSet_insert_notMem {cut w : Nat} {S : Finset Nat} (hw : w ∉ S) :
    (flatSet cut (insert w S)).card = if canon cut w = 0 then (flatSet cut S).card + 1 else (flatSet cut S).card := by
  unfold flatSet; rw [Finset.filter_insert]
  by_cases hc : canon cut w = 0
  · simp only [hc, Nat.beq_refl, ite_true]; exact Finset.card_insert_of_notMem (fun h => hw (Finset.mem_filter.mp h).1)
  · simp only [beq_false_ne hc, Bool.false_eq_true, ite_false, hc]
theorem flatSet_erase {cut w : Nat} {S : Finset Nat} :
    (flatSet cut S).card ≤ (flatSet cut (S.erase w)).card + (if canon cut w = 0 then 1 else 0) := by
  unfold flatSet; rw [Finset.filter_erase]
  by_cases hm : w ∈ S.filter (fun x => Nat.beq (canon cut x) 0)
  · have hcw : canon cut w = 0 := Nat.eq_of_beq_eq_true (Finset.mem_filter.mp hm).2
    have hcard := Finset.card_erase_add_one hm; simp only [hcw, ite_true]; omega
  · rw [Finset.erase_eq_of_notMem hm]; omega

def flatBitF (cut g : Nat) : Nat :=
  Bool.rec (let v := Nat.land g cut; Bool.rec (Bool.rec 0 1 (Nat.beq v cut)) 1 (Nat.beq v 0)) 0 (Nat.beq g 0)

theorem flatBitF_eq (cut g : Nat) :
    flatBitF cut g = if g ≠ 0 ∧ canon cut g = 0 then 1 else 0 := by
  unfold flatBitF
  by_cases hg : g = 0
  · simp [hg]
  · rw [beq_false_ne hg]; dsimp only
    rcases canon_cases cut g with ⟨h0, h1 | h2⟩ | ⟨hne, _⟩
    · have hb : Nat.beq (Nat.land g cut) 0 = true := Nat.beq_eq.mpr h1
      rw [hb]; simp [hg, h0]
    · have hb : Nat.beq (Nat.land g cut) cut = true := Nat.beq_eq.mpr h2
      rw [hb]; cases Nat.beq (Nat.land g cut) 0 <;> simp [hg, h0]
    · have h1 : Nat.beq (Nat.land g cut) 0 = false := beq_false_ne (fun e => by
        change g &&& cut = 0 at e; exact hne (by unfold canon; dsimp only; rw [e]; simp [bsel]))
      have h2 : Nat.beq (Nat.land g cut) cut = false := beq_false_ne (fun e => by
        change g &&& cut = cut at e; exact hne (by unfold canon; dsimp only; rw [e]; simp [bsel]))
      rw [h1, h2]; simp [hg, hne]

def flatSlack (cut g1 g2 : Nat) : Nat := Nat.add (flatBitF cut g1) (flatBitF cut g2)

theorem flatSet_goalSet_le (cut g1 g2 : Nat) : (flatSet cut (goalSet g1 g2)).card ≤ flatSlack cut g1 g2 := by
  unfold flatSet goalSet flatSlack
  rw [Finset.filter_union]
  have hu := Finset.card_union_le
    ((if g1 = 0 then (∅ : Finset Nat) else {g1}).filter (fun w => Nat.beq (canon cut w) 0))
    ((if g2 = 0 then (∅ : Finset Nat) else {g2}).filter (fun w => Nat.beq (canon cut w) 0))
  have h1 : ((if g1 = 0 then (∅ : Finset Nat) else {g1}).filter (fun w => Nat.beq (canon cut w) 0)).card ≤ flatBitF cut g1 := by
    rw [flatBitF_eq]
    by_cases hg : g1 = 0; simp [hg]
    by_cases hc : canon cut g1 = 0
    · simp only [hg, hc, ne_eq, not_false_eq_true, and_self, ite_true, ite_false]
      exact le_trans (Finset.card_filter_le _ _) (by simp)
    · simp [hg, hc, Nat.beq_eq]
  have h2 : ((if g2 = 0 then (∅ : Finset Nat) else {g2}).filter (fun w => Nat.beq (canon cut w) 0)).card ≤ flatBitF cut g2 := by
    rw [flatBitF_eq]
    by_cases hg : g2 = 0; simp [hg]
    by_cases hc : canon cut g2 = 0
    · simp only [hg, hc, ne_eq, not_false_eq_true, and_self, ite_true, ite_false]
      exact le_trans (Finset.card_filter_le _ _) (by simp)
    · simp [hg, hc, Nat.beq_eq]
  exact le_trans hu (Nat.add_le_add h1 h2)

theorem maskedBuildBin2 {mask cut g1 g2 k : Nat} {S : Finset Nat}
    (sub : mask &&& cut = cut) (h : LiveBin2 mask g1 g2 k S) :
    ∀ (bank : List Nat), (∀ w ∈ S, Avail bank (canon cut w)) →
      ∃ vs, vs.length + (flatSet cut S).card ≤ k + flatSlack cut g1 g2 ∧ BuildsBin cut bank vs ∧
        Avail (vs ++ bank) (canon cut g1) ∧ Avail (vs ++ bank) (canon cut g2) := by
  induction h with
  | done =>
    intro bank hsup
    have hfl := flatSet_goalSet_le cut g1 g2
    have ha1 : Avail bank (canon cut g1) := by
      by_cases h0 : g1 = 0; rw [h0, canon_zero]; exact Or.inl rfl
      exact hsup g1 (by unfold goalSet; simp [h0])
    have ha2 : Avail bank (canon cut g2) := by
      by_cases h0 : g2 = 0; rw [h0, canon_zero]; exact Or.inl rfl
      exact hsup g2 (by unfold goalSet; simp [h0])
    exact ⟨[], by simpa using hfl, trivial, ha1, ha2⟩
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB tail ih =>
    intro bank hsup
    set z := binOp mask op a b
    set S1 := dropIf (!keepB) b S
    set S2 := dropIf (!keepA) a S1
    set S' := insert z S2
    have hS2sub : S2 ⊆ S := Finset.Subset.trans (dropIf_subset _ _ _) (dropIf_subset _ _ _)
    have hzNotS2 : z ∉ S2 := fun hm => hf (hS2sub hm)
    have hfl1 : (flatSet cut S).card ≤ (flatSet cut S1).card + (if canon cut b = 0 then 1 else 0) := by
      unfold S1 dropIf; split; exact flatSet_erase; omega
    have hfl2 : (flatSet cut S1).card ≤ (flatSet cut S2).card + (if canon cut a = 0 then 1 else 0) := by
      unfold S2 dropIf; split; exact flatSet_erase; omega
    have hfl3 : (flatSet cut S').card = if canon cut z = 0 then (flatSet cut S2).card + 1 else (flatSet cut S2).card :=
      flatSet_insert_notMem hzNotS2
    have hcz := canon_sub_binOp (op := op) (a := a) (b := b) sub
    by_cases hfa : canon cut a = 0
    · by_cases hfb : canon cut b = 0
      · have hfz : canon cut z = 0 := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact h
          · exact h.trans hfa
          · exact h.trans hfb
          · rw [hfa, hfb] at h; rcases binOp_zero_left cut op' 0 with h0 | h0; exact h.trans h0; exact h.trans (h0.trans (canon_zero cut))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw; exact Or.inl hfz; exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, hhit1, hhit2⟩ := ih bank hsup'
        simp only [hfa, hfb, hfz, ite_true] at hfl1 hfl2 hfl3
        exact ⟨vs, by omega, hbd, hhit1, hhit2⟩
      · have hfz : canon cut z = 0 ∨ canon cut z = canon cut b := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact Or.inl h
          · exact Or.inl (h.trans hfa)
          · exact Or.inr h
          · rw [hfa] at h; rcases binOp_zero_left cut op' (canon cut b) with h0 | h0
            · exact Or.inl (h.trans h0)
            · exact Or.inr (h.trans (h0.trans (canon_idem cut b)))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
          · rcases hfz with h0 | hb'; exact Or.inl h0; rw [hb']; exact hsup b hb
          · exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, hhit1, hhit2⟩ := ih bank hsup'
        simp only [hfa, hfb, ite_true, ite_false] at hfl1 hfl2
        have : (flatSet cut S2).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        exact ⟨vs, by omega, hbd, hhit1, hhit2⟩
    · by_cases hfb : canon cut b = 0
      · have hfz : canon cut z = 0 ∨ canon cut z = canon cut a := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact Or.inl h
          · exact Or.inr h
          · exact Or.inl (h.trans hfb)
          · rw [hfb] at h; rcases binOp_zero_right cut op' (canon cut a) with h0 | h0
            · exact Or.inl (h.trans h0)
            · exact Or.inr (h.trans (h0.trans (canon_idem cut a)))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
          · rcases hfz with h0 | ha'; exact Or.inl h0; rw [ha']; exact hsup a ha
          · exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, hhit1, hhit2⟩ := ih bank hsup'
        simp only [hfa, hfb, ite_true, ite_false] at hfl1 hfl2
        have : (flatSet cut S2).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        exact ⟨vs, by omega, hbd, hhit1, hhit2⟩
      · simp only [hfa, hfb, ite_false] at hfl1 hfl2
        have hfl_le : (flatSet cut S).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        rcases hcz with h0 | ha' | hb' | ⟨op', hop', hbin⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw; exact Or.inl h0; exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, h1, h2⟩ := ih bank hsup'; exact ⟨vs, by omega, hbd, h1, h2⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw; rw [ha']; exact hsup a ha; exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, h1, h2⟩ := ih bank hsup'; exact ⟨vs, by omega, hbd, h1, h2⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw; rw [hb']; exact hsup b hb; exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, h1, h2⟩ := ih bank hsup'; exact ⟨vs, by omega, hbd, h1, h2⟩
        · set cz := canon cut z
          have hgate : GateBin cut bank cz := ⟨canon cut a, canon cut b, op', hop', hsup a ha, hsup b hb, hbin⟩
          have hsup' : ∀ w ∈ S', Avail (cz :: bank) (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · exact Or.inr List.mem_cons_self
            · exact avail_weaken (fun u hu => List.mem_cons_of_mem _ hu) (hsup w (hS2sub hw))
          obtain ⟨vs, hlen, hbd, h1, h2⟩ := ih (cz :: bank) hsup'
          refine ⟨cz :: vs, by simp only [List.length_cons]; omega, ⟨hgate, hbd⟩,
            avail_weaken (fun u hu => by simp only [List.mem_append, List.mem_cons] at hu ⊢; tauto) h1,
            avail_weaken (fun u hu => by simp only [List.mem_append, List.mem_cons] at hu ⊢; tauto) h2⟩

def memN (z : Nat) (l : List Nat) : Bool :=
  List.rec false (fun w _ ih => Bool.rec ih true (Nat.beq z w)) l

theorem memN_eq (z : Nat) (l : List Nat) : memN z l = l.contains z := by
  apply Bool.eq_iff_iff.mpr; rw [List.contains_iff_mem]
  induction l with
  | nil => simp [memN]
  | cons w ws ih =>
    change Bool.rec (memN z ws) true (Nat.beq z w) = true ↔ z ∈ w :: ws
    cases h : Nat.beq z w
    · simp [ih, ne_of_beq_false h]
    · simp [Nat.eq_of_beq_eq_true h]

def allN (p : Nat → Bool) (l : List Nat) : Bool :=
  List.rec true (fun w _ ih => Bool.rec false ih (p w)) l

theorem allN_eq (p : Nat → Bool) (l : List Nat) : allN p l = l.all p := by
  induction l with
  | nil => rfl
  | cons w ws ih => change Bool.rec false (allN p ws) (p w) = (p w && ws.all p); rw [ih]; cases p w <;> rfl

def lenN (l : List Nat) : Nat := List.rec 0 (fun _ _ ih => Nat.add ih 1) l
theorem lenN_eq (l : List Nat) : lenN l = l.length := by
  induction l with | nil => rfl | cons _ ws ih => change Nat.add (lenN ws) 1 = ws.length + 1; rw [ih]

def appN (l r : List Nat) : List Nat := List.rec r (fun w _ ih => w :: ih) l
theorem appN_eq (l r : List Nat) : appN l r = l ++ r := by
  induction l with | nil => rfl | cons w ws ih => change w :: appN ws r = w :: (ws ++ r); rw [ih]

def revAccN {α : Type} (l acc : List α) : List α :=
  (List.rec (motive := fun _ => List α → List α) (fun a => a) (fun w _ ih a => ih (w :: a)) l) acc
theorem revAccN_eq {α : Type} (l acc : List α) : revAccN l acc = l.reverse ++ acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons w ws ih => change revAccN ws (w :: acc) = (w :: ws).reverse ++ acc; rw [ih, List.reverse_cons, List.append_assoc]; rfl

def getDN (l : List Nat) (i : Nat) : Nat :=
  (List.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun w _ ih k => Nat.rec w (fun m _ => ih m) k) l) i
theorem getDN_eq (l : List Nat) (i : Nat) : getDN l i = l.getD i 0 := by
  induction l generalizing i with
  | nil => rfl
  | cons w ws ih => cases i with | zero => rfl | succ m => change getDN ws m = (w :: ws).getD (m + 1) 0; rw [ih]; rfl

def eqListN (l1 : List Nat) : List Nat → Bool :=
  List.rec (fun l2 => List.rec true (fun _ _ _ => false) l2)
    (fun x _ ih l2 => List.rec false (fun y ys _ => Bool.rec false (ih ys) (Nat.beq x y)) l2) l1
theorem eqListN_eq (l1 l2 : List Nat) : eqListN l1 l2 = (l1 == l2) := by
  induction l1 generalizing l2 with
  | nil => cases l2 <;> rfl
  | cons x xs ih =>
    cases l2 with
    | nil => rfl
    | cons y ys =>
      change Bool.rec false (eqListN xs ys) (Nat.beq x y) = ((x :: xs) == (y :: ys)); rw [ih]
      by_cases h : x = y
      · subst h; simp [Nat.beq_refl]
      · simp [beq_false_ne h, beq_false_of_ne h]

def canonF (mask w : Nat) : Nat :=
  let v := Nat.land w mask
  Bool.rec (Bool.rec (let iv := Nat.xor mask v; Bool.rec iv v (Nat.blt v iv)) 0 (Nat.beq v mask)) 0 (Nat.beq v 0)
theorem canonF_eq (mask w : Nat) : canonF mask w = canon mask w := by
  unfold canonF canon bsel; dsimp only
  change (Bool.rec (Bool.rec (Bool.rec (mask ^^^ (w &&& mask)) (w &&& mask) ((w &&& mask).blt (mask ^^^ (w &&& mask)))) 0 ((w &&& mask).beq mask)) 0 ((w &&& mask).beq 0) : Nat) = _
  cases Nat.beq (w &&& mask) 0 <;> cases Nat.beq (w &&& mask) mask <;> rfl

def binOpF (mask op a b : Nat) : Nat :=
  Bool.rec
    (Bool.rec
      (Bool.rec (canonF mask (Nat.land (Nat.xor mask a) b))
        (canonF mask (Nat.land a (Nat.xor mask b))) (Nat.beq op 2))
      (canonF mask (Nat.lor a b)) (Nat.beq op 1))
    (canonF mask (Nat.land a b)) (Nat.beq op 0)
theorem binOpF_eq (mask op a b : Nat) : binOpF mask op a b = binOp mask op a b := by
  unfold binOpF binOp bsel; simp only [canonF_eq]
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> rfl

def flatCountF (cut : Nat) (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ cnt =>
    let v := Nat.land w cut
    Bool.rec (Bool.rec cnt (Nat.add cnt 1) (Nat.beq v cut)) (Nat.add cnt 1) (Nat.beq v 0)) ws

theorem flatCountF_card (cut : Nat) {ws : List Nat} (nd : ws.Nodup) :
    flatCountF cut ws = (flatSet cut ws.toFinset).card := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hnd := List.nodup_cons.mp nd
    have fresh : w ∉ ws.toFinset := by simpa using hnd.1
    change (Bool.rec (Bool.rec (flatCountF cut ws) (Nat.add (flatCountF cut ws) 1) (Nat.beq (Nat.land w cut) cut) : Nat)
      (Nat.add (flatCountF cut ws) 1) (Nat.beq (Nat.land w cut) 0) : Nat) = _
    rw [List.toFinset_cons, flatSet_insert_notMem fresh, ih hnd.2]
    rcases canon_cases cut w with ⟨h0, h1 | h2⟩ | ⟨hne, _⟩
    · have hb : Nat.beq (Nat.land w cut) 0 = true := Nat.beq_eq.mpr h1
      rw [h0, hb]; simp
    · have hb : Nat.beq (Nat.land w cut) cut = true := Nat.beq_eq.mpr h2
      rw [h0, hb]; cases Nat.beq (Nat.land w cut) 0 <;> simp
    · have h1 : Nat.beq (Nat.land w cut) 0 = false := beq_false_ne (fun e => by
        change w &&& cut = 0 at e; exact hne (by unfold canon; dsimp only; rw [e]; simp [bsel]))
      have h2 : Nat.beq (Nat.land w cut) cut = false := beq_false_ne (fun e => by
        change w &&& cut = cut at e; exact hne (by unfold canon; dsimp only; rw [e]; simp [bsel]))
      rw [h1, h2]; simp [hne]

def availBF (bank : List Nat) (w : Nat) : Bool := Bool.rec (memN w bank) true (Nat.beq w 0)
theorem availBF_spec {bank : List Nat} {w : Nat} : availBF bank w = true ↔ Avail bank w := by
  unfold availBF Avail; rw [memN_eq]
  cases h : Nat.beq w 0
  · simp [ne_of_beq_false h, List.contains_iff_mem]
  · simp [Nat.eq_of_beq_eq_true h]

def recipeGateBinF (cut : Nat) (bank : List Nat) (vc ac bc : Nat) : Bool :=
  Bool.rec false
    (Bool.rec false
      (Bool.rec (Bool.rec (Bool.rec (Nat.beq vc (binOpF cut 3 ac bc)) true (Nat.beq vc (binOpF cut 2 ac bc)))
        true (Nat.beq vc (binOpF cut 1 ac bc))) true (Nat.beq vc (binOpF cut 0 ac bc)))
      (availBF bank bc))
    (availBF bank ac)

theorem recipeGateBinF_spec {cut : Nat} {bank : List Nat} {vc ac bc : Nat}
    (h : recipeGateBinF cut bank vc ac bc = true) : GateBin cut bank vc := by
  unfold recipeGateBinF at h
  cases ha : availBF bank ac; rw [ha] at h; contradiction
  cases hb : availBF bank bc; rw [ha, hb] at h; contradiction
  rw [ha, hb] at h; dsimp only at h
  have ha' := availBF_spec.mp ha; have hb' := availBF_spec.mp hb
  cases h0 : Nat.beq vc (binOpF cut 0 ac bc)
  · rw [h0] at h; dsimp only at h
    cases h1 : Nat.beq vc (binOpF cut 1 ac bc)
    · rw [h1] at h; dsimp only at h
      cases h2 : Nat.beq vc (binOpF cut 2 ac bc)
      · rw [h2] at h; dsimp only at h
        exact ⟨ac, bc, 3, by omega, ha', hb', (Nat.eq_of_beq_eq_true h).trans (binOpF_eq cut 3 ac bc)⟩
      · exact ⟨ac, bc, 2, by omega, ha', hb', (Nat.eq_of_beq_eq_true h2).trans (binOpF_eq cut 2 ac bc)⟩
    · exact ⟨ac, bc, 1, by omega, ha', hb', (Nat.eq_of_beq_eq_true h1).trans (binOpF_eq cut 1 ac bc)⟩
  · exact ⟨ac, bc, 0, by omega, ha', hb', (Nat.eq_of_beq_eq_true h0).trans (binOpF_eq cut 0 ac bc)⟩

def addUniqF (w : Nat) (l : List Nat) : List Nat := Bool.rec (w :: l) l (memN w l)
def recipeStartF (cut : Nat) (stock ws : List Nat) : List Nat :=
  List.rec [] (fun w _ acc => let v := canonF cut w; Bool.rec (addUniqF v acc) acc (availBF stock v)) ws
def recipeCloseF (cut : Nat) (stock : List Nat) (hist : List (Nat × Nat × Nat)) (needed : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun acc => acc)
    (fun (w, a, b) _ next acc =>
      let v := canonF cut w
      Bool.rec (next acc)
        (let va := canonF cut a; let vb := canonF cut b
         let acc1 := Bool.rec (addUniqF va acc) acc (availBF stock va)
         let acc2 := Bool.rec (addUniqF vb acc1) acc1 (availBF stock vb)
         next acc2)
        (memN v acc)) hist needed
def replayRecF (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := canonF cut w
      Bool.rec (next bank)
        (Bool.rec
          (Bool.rec (next bank) (v :: next (v :: bank))
            (recipeGateBinF cut bank v (canonF cut a) (canonF cut b)))
          (next bank) (availBF bank v))
        (memN v needed)) hist bank

theorem replayRecF_builds (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) :
    BuildsBin cut bank (replayRecF cut needed hist bank) := by
  induction hist generalizing bank with
  | nil => trivial
  | cons rec hist ih =>
    obtain ⟨w, a, b⟩ := rec
    change BuildsBin cut bank (Bool.rec (replayRecF cut needed hist bank)
      (Bool.rec (Bool.rec (replayRecF cut needed hist bank)
          (canonF cut w :: replayRecF cut needed hist (canonF cut w :: bank))
          (recipeGateBinF cut bank (canonF cut w) (canonF cut a) (canonF cut b)))
        (replayRecF cut needed hist bank) (availBF bank (canonF cut w)))
      (memN (canonF cut w) needed))
    cases memN (canonF cut w) needed
    · exact ih bank
    · cases availBF bank (canonF cut w)
      · cases hg : recipeGateBinF cut bank (canonF cut w) (canonF cut a) (canonF cut b)
        · exact ih bank
        · exact ⟨recipeGateBinF_spec hg, ih _⟩
      · exact ih bank

abbrev Bound2 := Nat × List Nat × Nat × Nat × Nat
def KnownBin2 (bounds : List Bound2) : Prop :=
  ∀ b ∈ bounds, LowerBin2 b.1 b.2.1 b.2.2.2.1 b.2.2.2.2 b.2.2.1

def boundCloses2F (g1 g2 : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat)) (b : Bound2) : Bool :=
  let (cut, stock, lower, bg1, bg2) := b
  let (fuel, ws, hist) := state
  let sl := Nat.add (Bool.rec 0 (flatBitF cut g1) (Nat.beq bg1 0)) (Bool.rec 0 (flatBitF cut g2) (Nat.beq bg2 0))
  forceW (Nat.sub (Nat.add fuel sl) (flatCountF cut ws)) (fun rem =>
    Bool.rec false
      (forceWs (recipeStartF cut stock ws) (fun start =>
        Bool.rec false
          (forceWs (recipeCloseF cut stock hist start) (fun needed =>
            Bool.rec false
              (forceWs (replayRecF cut needed (revAccN hist []) stock) (fun replay =>
                Bool.rec false
                  (allN (fun w => availBF (appN replay stock) (canonF cut w)) ws)
                  (Nat.blt (Nat.add (lenN replay) rem) lower)))
              (Nat.blt (Nat.add (lenN needed) rem) lower)))
          (Nat.blt (Nat.add (lenN start) rem) lower)))
      (Nat.blt rem lower))

def knownCloses2F (g1 g2 : Nat) (bounds : List Bound2) (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  List.rec false (fun b _ rest => Bool.rec rest true (boundCloses2F g1 g2 state b)) bounds

def BoundMatch (g1 g2 : Nat) (b : Bound2) : Prop :=
  (b.2.2.2.1 = 0 ∨ canon b.1 g1 = b.2.2.2.1) ∧ (b.2.2.2.2 = 0 ∨ canon b.1 g2 = b.2.2.2.2)

theorem flatSlack_le_bound {g1 g2 : Nat} {b : Bound2} (hm : BoundMatch g1 g2 b) :
    flatSlack b.1 g1 g2 ≤ Nat.add (Bool.rec 0 (flatBitF b.1 g1) (Nat.beq b.2.2.2.1 0)) (Bool.rec 0 (flatBitF b.1 g2) (Nat.beq b.2.2.2.2 0)) := by
  unfold flatSlack
  apply Nat.add_le_add
  · by_cases h0 : b.2.2.2.1 = 0
    · rw [Nat.beq_eq.mpr h0]
    · rw [beq_false_ne h0, flatBitF_eq]
      have hc : canon b.1 g1 ≠ 0 := by rcases hm.1 with h | h; exact absurd h h0; rwa [h]
      simp [hc]
  · by_cases h0 : b.2.2.2.2 = 0
    · rw [Nat.beq_eq.mpr h0]
    · rw [beq_false_ne h0, flatBitF_eq]
      have hc : canon b.1 g2 ≠ 0 := by rcases hm.2 with h | h; exact absurd h h0; rwa [h]
      simp [hc]

theorem boundCloses2F_extract {g1 g2 fuel : Nat} {ws : List Nat} {hist : List (Nat × Nat × Nat)} {b : Bound2}
    (hm : BoundMatch g1 g2 b) (hclose : boundCloses2F g1 g2 (fuel, ws, hist) b = true) :
    (b.2.2.2.1 = 0 ∨ canon b.1 g1 = b.2.2.2.1) ∧
    (b.2.2.2.2 = 0 ∨ canon b.1 g2 = b.2.2.2.2) ∧
    ∃ replay, BuildsBin b.1 b.2.1 replay ∧
      replay.length + (fuel + flatSlack b.1 g1 g2 - flatCountF b.1 ws) < b.2.2.1 ∧
      ∀ w ∈ ws, Avail (replay ++ b.2.1) (canon b.1 w) := by
  have hsl := flatSlack_le_bound hm
  obtain ⟨cut, stock, lower, bg1, bg2⟩ := b
  unfold boundCloses2F at hclose; dsimp only at hclose hsl hm
  simp only [forceW_eq, forceWs_eq] at hclose
  set sl := Nat.add (Bool.rec 0 (flatBitF cut g1) (Nat.beq bg1 0)) (Bool.rec 0 (flatBitF cut g2) (Nat.beq bg2 0))
  cases hlt1 : Nat.blt (Nat.sub (Nat.add fuel sl) (flatCountF cut ws)) lower; rw [hlt1] at hclose; contradiction
  rw [hlt1] at hclose; dsimp only at hclose
  cases hlt2 : Nat.blt (Nat.add (lenN (recipeStartF cut stock ws)) _) lower; rw [hlt2] at hclose; contradiction
  rw [hlt2] at hclose; dsimp only at hclose
  cases hlt3 : Nat.blt (Nat.add (lenN (recipeCloseF cut stock hist (recipeStartF cut stock ws))) _) lower; rw [hlt3] at hclose; contradiction
  rw [hlt3] at hclose; dsimp only at hclose
  set replay := replayRecF cut (recipeCloseF cut stock hist (recipeStartF cut stock ws)) (revAccN hist []) stock
  cases hlt4 : Nat.blt (Nat.add (lenN replay) _) lower; rw [hlt4] at hclose; contradiction
  rw [hlt4] at hclose; dsimp only at hclose
  refine ⟨hm.1, hm.2, replay, replayRecF_builds cut _ _ stock, ?_, ?_⟩
  · rw [lenN_eq] at hlt4
    have hlt' : replay.length + (fuel + sl - flatCountF cut ws) < lower := Nat.blt_eq.mp hlt4
    have hsl' : flatSlack cut g1 g2 ≤ sl := hsl
    dsimp only; omega
  · rw [allN_eq, List.all_eq_true] at hclose
    intro w hw; have h := hclose w hw; rw [appN_eq, canonF_eq] at h; exact availBF_spec.mp h

theorem boundCloses2F_sound {mask g1 g2 fuel k : Nat} {ws : List Nat} {hist : List (Nat × Nat × Nat)} {b : Bound2}
    (sub : mask &&& b.1 = b.1) (hm : BoundMatch g1 g2 b) (hnd : ws.Nodup) (hk : k ≤ fuel)
    (hlow : LowerBin2 b.1 b.2.1 b.2.2.2.1 b.2.2.2.2 b.2.2.1)
    (hclose : boundCloses2F g1 g2 (fuel, ws, hist) b = true) (hlive : LiveBin2 mask g1 g2 k ws.toFinset) : False := by
  obtain ⟨cut, stock, lower, bg1, bg2⟩ := b
  obtain ⟨hg1, hg2, replay, hbuild1, hlt, hsup0⟩ := boundCloses2F_extract hm hclose
  dsimp only at sub hlow hg1 hg2 hbuild1 hlt hsup0
  have hsup : ∀ w ∈ ws.toFinset, Avail (replay ++ stock) (canon cut w) := fun w hw => hsup0 w (List.mem_toFinset.mp hw)
  obtain ⟨vs2, hlen2, hbuild2, hhit1, hhit2⟩ := maskedBuildBin2 sub hlive (replay ++ stock) hsup
  have hfc : flatCountF cut ws = (flatSet cut ws.toFinset).card := flatCountF_card cut hnd
  have hall := builds_append hbuild1 hbuild2
  have ha1 : Avail ((replay ++ vs2) ++ stock) bg1 := by
    rcases hg1 with rfl | heq; exact Or.inl rfl
    rw [← heq]; exact avail_weaken (fun w hw => by simp only [List.mem_append] at hw ⊢; tauto) hhit1
  have ha2 : Avail ((replay ++ vs2) ++ stock) bg2 := by
    rcases hg2 with rfl | heq; exact Or.inl rfl
    rw [← heq]; exact avail_weaken (fun w hw => by simp only [List.mem_append] at hw ⊢; tauto) hhit2
  have hge := hlow (replay ++ vs2) hall ha1 ha2
  rw [List.length_append] at hge; omega

theorem knownCloses2F_sound {mask g1 g2 fuel k : Nat} {ws : List Nat} {hist : List (Nat × Nat × Nat)} {bounds : List Bound2}
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1 ∧ BoundMatch g1 g2 b) (hnd : ws.Nodup) (hk : k ≤ fuel) (hkn : KnownBin2 bounds)
    (hclose : knownCloses2F g1 g2 bounds (fuel, ws, hist) = true) (hlive : LiveBin2 mask g1 g2 k ws.toFinset) : False := by
  induction bounds with
  | nil => exact Bool.noConfusion hclose
  | cons b bs ih =>
    change Bool.rec (knownCloses2F g1 g2 bs (fuel, ws, hist)) true (boundCloses2F g1 g2 (fuel, ws, hist) b) = true at hclose
    cases hb : boundCloses2F g1 g2 (fuel, ws, hist) b
    · rw [hb] at hclose; exact ih (fun c hc => hsub c (List.mem_cons_of_mem _ hc)) (fun c hc => hkn c (List.mem_cons_of_mem _ hc)) hclose
    · exact boundCloses2F_sound (hsub b List.mem_cons_self).1 (hsub b List.mem_cons_self).2 hnd hk (hkn b List.mem_cons_self) hb hlive

def insertSortedF (x : Nat) (l : List Nat) : List Nat :=
  List.rec [x] (fun y ys ih => Bool.rec (y :: ih) (x :: y :: ys) (Nat.ble x y)) l

theorem insertSortedF_mem {x w : Nat} {l : List Nat} : w ∈ insertSortedF x l ↔ w = x ∨ w ∈ l := by
  induction l with
  | nil => simp [insertSortedF]
  | cons y ys ih =>
    change w ∈ (Bool.rec (y :: insertSortedF x ys) (x :: y :: ys) (Nat.ble x y) : List Nat) ↔ _
    cases Nat.ble x y
    · simp only [List.mem_cons, ih]; tauto
    · simp only [List.mem_cons]

theorem insertSortedF_nodup {x : Nat} {l : List Nat} (hx : x ∉ l) (nd : l.Nodup) : (insertSortedF x l).Nodup := by
  induction l with
  | nil => simp [insertSortedF]
  | cons y ys ih =>
    have hnd := List.nodup_cons.mp nd
    have hxy : x ≠ y := fun h => hx (h ▸ List.mem_cons_self)
    have hxs : x ∉ ys := fun h => hx (List.mem_cons_of_mem _ h)
    change (Bool.rec (y :: insertSortedF x ys) (x :: y :: ys) (Nat.ble x y) : List Nat).Nodup
    cases Nat.ble x y
    · refine List.nodup_cons.mpr ⟨fun hm => ?_, ih hxs hnd.2⟩
      rcases insertSortedF_mem.mp hm with h | h; exact hxy h.symm; exact hnd.1 h
    · exact List.nodup_cons.mpr ⟨hx, nd⟩

def dropValF (drop : Bool) (x : Nat) (l : List Nat) : List Nat :=
  Bool.rec l (List.rec [] (fun y _ ih => Bool.rec (y :: ih) ih (Nat.beq y x)) l) drop

theorem dropValF_mem {drop : Bool} {x w : Nat} {l : List Nat} :
    w ∈ dropValF drop x l ↔ w ∈ l ∧ (drop = true → w ≠ x) := by
  cases drop
  · simp [dropValF]
  · induction l with
    | nil => simp [dropValF]
    | cons y ys ih =>
      change w ∈ (Bool.rec (y :: dropValF true x ys) (dropValF true x ys) (Nat.beq y x) : List Nat) ↔ _
      cases hb : Nat.beq y x
      · have hne : y ≠ x := ne_of_beq_false hb
        simp only [List.mem_cons, ih, true_implies]
        constructor
        · rintro (rfl | ⟨hw, hwx⟩); exact ⟨Or.inl rfl, hne⟩; exact ⟨Or.inr hw, hwx⟩
        · rintro ⟨rfl | hw, hwx⟩; exact Or.inl rfl; exact Or.inr ⟨hw, hwx⟩
      · have heq : y = x := Nat.eq_of_beq_eq_true hb; subst heq
        simp only [List.mem_cons, ih, true_implies]
        constructor
        · rintro ⟨hw, hwx⟩; exact ⟨Or.inr hw, hwx⟩
        · rintro ⟨rfl | hw, hwx⟩; exact absurd rfl hwx; exact ⟨hw, hwx⟩

theorem dropValF_nodup {drop : Bool} {x : Nat} {l : List Nat} (nd : l.Nodup) : (dropValF drop x l).Nodup := by
  cases drop
  · exact nd
  · induction l with
    | nil => simp [dropValF]
    | cons y ys ih =>
      have hnd := List.nodup_cons.mp nd
      change (Bool.rec (y :: dropValF true x ys) (dropValF true x ys) (Nat.beq y x) : List Nat).Nodup
      cases Nat.beq y x
      · exact List.nodup_cons.mpr ⟨fun hm => hnd.1 (dropValF_mem.mp hm).1, ih hnd.2⟩
      · exact ih hnd.2

theorem dropValF_toFinset (drop : Bool) (x : Nat) (l : List Nat) :
    (dropValF drop x l).toFinset = dropIf drop x l.toFinset := by
  ext w; simp only [List.mem_toFinset, dropValF_mem, dropIf]
  cases drop <;> simp [Finset.mem_erase, and_comm]

theorem list_len_child {x y z : Nat} {ws : List Nat} {keepA keepB : Bool}
    (nd : ws.Nodup) (hx : x ∈ ws) (hy : y ∈ ws) (hxy : x ≠ y) (hz : z ∉ ws) :
    (insertSortedF z (dropValF (!keepA) x (dropValF (!keepB) y ws))).length =
      ws.length - 1 + (if keepA then 1 else 0) + (if keepB then 1 else 0) := by
  have nd' : (insertSortedF z (dropValF (!keepA) x (dropValF (!keepB) y ws))).Nodup :=
    insertSortedF_nodup (fun hm => hz (dropValF_mem.mp (dropValF_mem.mp hm).1).1) (dropValF_nodup (dropValF_nodup nd))
  have h1 := List.toFinset_card_of_nodup nd'
  have h2 := List.toFinset_card_of_nodup nd
  have hset : (insertSortedF z (dropValF (!keepA) x (dropValF (!keepB) y ws))).toFinset =
      insert z (dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset)) := by
    ext w; simp only [List.mem_toFinset, insertSortedF_mem, Finset.mem_insert, ← dropValF_toFinset]
  rw [hset] at h1
  have hz' : z ∉ dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset) :=
    fun hm => hz (List.mem_toFinset.mp (dropIf_subset _ _ _ (dropIf_subset _ _ _ hm)))
  rw [Finset.card_insert_of_notMem hz'] at h1
  set T := dropIf (!keepB) y ws.toFinset
  have hxb : x ∈ T := by unfold T dropIf; split; exact Finset.mem_erase.mpr ⟨hxy, List.mem_toFinset.mpr hx⟩; exact List.mem_toFinset.mpr hx
  have hcb : T.card = ws.toFinset.card - (if keepB then 0 else 1) := by
    unfold T dropIf; cases keepB; have := Finset.card_erase_add_one (List.mem_toFinset.mpr hy); simp; omega; simp
  have hca : (dropIf (!keepA) x T).card = T.card - (if keepA then 0 else 1) := by
    unfold dropIf; cases keepA
    · have := Finset.card_erase_add_one hxb; simp only [Bool.not_false, Bool.false_eq_true, ite_true, ite_false]; omega
    · simp
  have hlen2 : 2 ≤ ws.toFinset.card := by
    have hsub : ({x, y} : Finset Nat) ⊆ ws.toFinset := by
      intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
      · exact List.mem_toFinset.mpr hx
      · rw [Finset.mem_singleton.mp hw]; exact List.mem_toFinset.mpr hy
    have := Finset.card_le_card hsub; rw [Finset.card_pair hxy] at this; omega
  rw [← h1, hca, hcb, h2]; cases keepA <;> cases keepB <;> simp <;> omega

def subsetWordsF (stock : List Nat) (bits : Nat) : List Nat :=
  (List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun w _ ih b =>
      let rest := ih (Nat.shiftRight b 1)
      Bool.rec rest (insertSortedF w rest) (Nat.beq (Nat.land b 1) 1)) stock) bits

theorem subsetWordsF_subset (stock : List Nat) (bits : Nat) :
    ∀ w ∈ subsetWordsF stock bits, w ∈ stock := by
  induction stock generalizing bits with
  | nil => intro w hw; simp [subsetWordsF] at hw
  | cons x xs ih =>
    intro w hw
    change w ∈ (Bool.rec (subsetWordsF xs (Nat.shiftRight bits 1))
      (insertSortedF x (subsetWordsF xs (Nat.shiftRight bits 1))) (Nat.beq (Nat.land bits 1) 1) : List Nat) at hw
    cases hb : Nat.beq (Nat.land bits 1) 1
    · rw [hb] at hw; exact List.mem_cons_of_mem _ (ih _ w hw)
    · rw [hb] at hw; rcases insertSortedF_mem.mp hw with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ w hm)

theorem subsetWordsF_nodup {stock : List Nat} (nd : stock.Nodup) (bits : Nat) :
    (subsetWordsF stock bits).Nodup := by
  induction stock generalizing bits with
  | nil => simp [subsetWordsF]
  | cons x xs ih =>
    have hnd := List.nodup_cons.mp nd
    change (Bool.rec (subsetWordsF xs (Nat.shiftRight bits 1))
      (insertSortedF x (subsetWordsF xs (Nat.shiftRight bits 1))) (Nat.beq (Nat.land bits 1) 1) : List Nat).Nodup
    cases Nat.beq (Nat.land bits 1) 1
    · exact ih hnd.2 _
    · exact insertSortedF_nodup (fun hm => hnd.1 (subsetWordsF_subset xs _ x hm)) (ih hnd.2 _)

theorem exists_subsetToken (stock : List Nat) (S : Finset Nat) :
    ∃ bits < 2 ^ stock.length, (subsetWordsF stock bits).toFinset = S ∩ stock.toFinset := by
  induction stock with
  | nil => exact ⟨0, by simp, by simp [subsetWordsF]⟩
  | cons x xs ih =>
    obtain ⟨b, hb, heq⟩ := ih
    by_cases hx : x ∈ S
    · refine ⟨2 * b + 1, by simp only [List.length_cons, Nat.pow_succ]; omega, ?_⟩
      have hdiv : Nat.shiftRight (2 * b + 1) 1 = b := by change (2 * b + 1) / 2 = b; omega
      have hmod : Nat.land (2 * b + 1) 1 = 1 := by change (2 * b + 1) &&& 1 = 1; rw [Nat.and_one_is_mod]; omega
      change (Bool.rec (subsetWordsF xs (Nat.shiftRight (2 * b + 1) 1))
        (insertSortedF x (subsetWordsF xs (Nat.shiftRight (2 * b + 1) 1))) (Nat.beq (Nat.land (2 * b + 1) 1) 1) : List Nat).toFinset = _
      rw [hdiv, hmod, Nat.beq_refl]; dsimp only
      ext w; simp only [List.mem_toFinset, insertSortedF_mem, Finset.mem_inter, List.toFinset_cons, Finset.mem_insert]
      have hw : w ∈ subsetWordsF xs b ↔ w ∈ S ∧ w ∈ xs := by
        have e := congrArg (fun t => w ∈ t) heq; simpa [List.mem_toFinset] using e
      rw [hw]; constructor
      · rintro (rfl | ⟨hs, hxs⟩); exact ⟨hx, Or.inl rfl⟩; exact ⟨hs, Or.inr hxs⟩
      · rintro ⟨hs, rfl | hxs⟩; exact Or.inl rfl; exact Or.inr ⟨hs, hxs⟩
    · refine ⟨2 * b, by simp only [List.length_cons, Nat.pow_succ]; omega, ?_⟩
      have hdiv : Nat.shiftRight (2 * b) 1 = b := by change (2 * b) / 2 = b; omega
      have hmod : Nat.land (2 * b) 1 = 0 := by change (2 * b) &&& 1 = 0; rw [Nat.and_one_is_mod]; omega
      change (Bool.rec (subsetWordsF xs (Nat.shiftRight (2 * b) 1))
        (insertSortedF x (subsetWordsF xs (Nat.shiftRight (2 * b) 1))) (Nat.beq (Nat.land (2 * b) 1) 1) : List Nat).toFinset = _
      rw [hdiv, hmod]
      change (subsetWordsF xs b).toFinset = _
      ext w; simp only [List.mem_toFinset, Finset.mem_inter, List.toFinset_cons, Finset.mem_insert]
      have hw : w ∈ subsetWordsF xs b ↔ w ∈ S ∧ w ∈ xs := by
        have e := congrArg (fun t => w ∈ t) heq; simpa [List.mem_toFinset] using e
      rw [hw]; constructor
      · rintro ⟨hs, hxs⟩; exact ⟨hs, Or.inr hxs⟩
      · rintro ⟨hs, rfl | hxs⟩; exact absurd hs hx; exact ⟨hs, hxs⟩

def treeBlockF (lo hi : Nat) (f : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
    (fun _ next a b =>
      Bool.rec true
        (let m := Nat.shiftRight (Nat.add a b) 1
         Bool.rec (Bool.rec false (next m b) (next a m)) (f a) (Nat.beq a m))
        (Nat.blt a b)) (Nat.add (Nat.sub hi lo) 1)) lo hi

theorem treeBlockF_at {lo hi : Nat} {f : Nat → Bool} (h : treeBlockF lo hi f = true) :
    ∀ {i : Nat}, lo ≤ i → i < hi → f i = true := by
  unfold treeBlockF at h
  suffices ∀ steps a b, b - a ≤ steps →
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          Bool.rec true
            (let m := Nat.shiftRight (Nat.add x y) 1
             Bool.rec (Bool.rec false (next m y) (next x m)) (f x) (Nat.beq x m))
            (Nat.blt x y)) steps) a b = true →
      ∀ i, a ≤ i → i < b → f i = true by
    intro i h1 h2; exact this (hi - lo + 1) lo hi (by omega) h i h1 h2
  intro steps; induction steps with
  | zero => intro a b hba _ i h1 h2; omega
  | succ s ih =>
    intro a b hba h i h1 h2; dsimp only at h
    have hab : Nat.blt a b = true := Nat.blt_eq.mpr (by omega)
    rw [hab] at h; dsimp only at h
    have hdiv : Nat.shiftRight (Nat.add a b) 1 = (a + b) / 2 := by
      change (a + b) >>> 1 = (a + b) / 2; rw [Nat.shiftRight_eq_div_pow]
    rw [hdiv] at h
    set m := (a + b) / 2
    by_cases ham : a = m
    · have hbm : Nat.beq a ((a + b) / 2) = true := Nat.beq_eq.mpr ham
      rw [hbm] at h; dsimp only at h
      have hia : i = a := by omega
      subst hia; exact h
    · have hbm : Nat.beq a ((a + b) / 2) = false := beq_false_ne ham
      rw [hbm] at h; dsimp only at h
      cases hl : (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true) _ s) a m
      · rw [hl] at h; contradiction
      · rw [hl] at h; dsimp only at h
        by_cases him : i < m
        · exact ih a m (by omega) hl i h1 him
        · exact ih m b (by omega) h i (by omega) h2

theorem block_join {a m b : Nat} {f : Nat → Bool}
    (h1 : ∀ i, a ≤ i → i < m → f i = true)
    (h2 : ∀ i, m ≤ i → i < b → f i = true) :
    ∀ i, a ≤ i → i < b → f i = true := by
  intro i hi1 hi2; by_cases h : i < m; exact h1 i hi1 h; exact h2 i (by omega) hi2

def unpackF (data width idx : Nat) : Nat :=
  Nat.land (Nat.shiftRight data (Nat.mul idx width)) (Nat.sub (Nat.shiftLeft 1 width) 1)

def unpackForestF (data pBits tBits : Nat) : Nat → Nat × Nat := fun i =>
  let w := Nat.add pBits tBits
  let code := unpackF data w i
  (Nat.shiftRight code tBits, Nat.land code (Nat.sub (Nat.shiftLeft 1 tBits) 1))

def unpackLinksF (index data idxW sizeBits tokBits destBits steps : Nat) : Nat → Nat → Option Nat :=
  fun parent tok =>
    let entry := unpackF index idxW parent
    let sz := Nat.land entry (Nat.sub (Nat.shiftLeft 1 sizeBits) 1)
    let off := Nat.shiftRight entry sizeBits
    let w := Nat.add tokBits destBits
    (Nat.rec (motive := fun _ => Nat → Nat → Option Nat) (fun _ _ => none)
      (fun _ next lo hi =>
        Bool.rec none
          (let mid := Nat.shiftRight (Nat.add lo hi) 1
           let code := unpackF data w mid
           let key := Nat.land code (Nat.sub (Nat.shiftLeft 1 tokBits) 1)
           Bool.rec
             (Bool.rec (next (Nat.add mid 1) hi) (next lo mid) (Nat.blt tok key))
             (some (Nat.shiftRight code tokBits)) (Nat.beq tok key))
          (Nat.blt lo hi)) steps) off (Nat.add off sz)

theorem getElem_index_lt {l : List Nat} {x : Nat} (hx : x ∈ l) :
    ∃ i < l.length, l.getD i 0 = x := by
  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hx
  exact ⟨i, hi, by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, heq]⟩

def childState2F (mask token : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, hist) := state
  let keep := Nat.land token 3
  let op := Nat.land (Nat.shiftRight token 2) 3
  let b := Nat.land (Nat.shiftRight token 4) 15
  let a := Nat.shiftRight token 8
  Bool.rec
    (Bool.rec none
      (Bool.rec none
        (let x := getDN ws a; let y := getDN ws b; let z := binOpF mask op x y
         Bool.rec
           (Bool.rec
             (let keepA := Nat.beq (Nat.land keep 1) 1
              let keepB := Nat.beq (Nat.land (Nat.shiftRight keep 1) 1) 1
              let rest := dropValF (Bool.rec true false keepA) x (dropValF (Bool.rec true false keepB) y ws)
              some (Nat.sub fuel 1, insertSortedF z rest, (z, x, y) :: hist))
             none (memN z ws))
           none (Nat.beq z 0))
        (Nat.blt b (lenN ws)))
      (Nat.blt a b))
    none (Nat.beq fuel 0)

theorem childState2F_wf {mask token : Nat} {st ch : Nat × List Nat × List (Nat × Nat × Nat)}
    (nd : st.2.1.Nodup) (h : childState2F mask token st = some ch) : ch.1 < st.1 ∧ ch.2.1.Nodup := by
  obtain ⟨fuel, ws, hist⟩ := st
  unfold childState2F at h; dsimp only at h
  cases hf0 : Nat.beq fuel 0; swap; rw [hf0] at h; contradiction
  rw [hf0] at h; dsimp only at h
  cases hab : Nat.blt (Nat.shiftRight token 8) (Nat.land (Nat.shiftRight token 4) 15); rw [hab] at h; contradiction
  rw [hab] at h; dsimp only at h
  cases hbl : Nat.blt (Nat.land (Nat.shiftRight token 4) 15) (lenN ws); rw [hbl] at h; contradiction
  rw [hbl] at h; dsimp only at h
  set z := binOpF mask (Nat.land (Nat.shiftRight token 2) 3) (getDN ws (Nat.shiftRight token 8)) (getDN ws (Nat.land (Nat.shiftRight token 4) 15))
  cases hz0 : Nat.beq z 0; swap; rw [hz0] at h; contradiction
  rw [hz0] at h; dsimp only at h
  cases hzm : memN z ws; swap; rw [hzm] at h; contradiction
  rw [hzm] at h; dsimp only at h
  have heq := Option.some.inj h; subst ch
  have hfpos : fuel ≠ 0 := ne_of_beq_false hf0
  have hznm : z ∉ ws := fun hm => by rw [memN_eq, List.contains_iff_mem.mpr hm] at hzm; contradiction
  refine ⟨by dsimp; omega, insertSortedF_nodup (fun hm => hznm (dropValF_mem.mp (dropValF_mem.mp hm).1).1) (dropValF_nodup (dropValF_nodup nd))⟩

def dagTrace2F (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : Nat → Nat × Nat) (i : Nat) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ prev j =>
      let (parent, token) := forest j
      Bool.rec
        (match prev (Nat.sub parent 1) with | none => none | some st => childState2F mask token st)
        (Bool.rec none (some (fuel, subsetWordsF stock token, []))
          (Nat.blt token (Nat.shiftLeft 1 (lenN stock))))
        (Nat.beq parent 0)) (Nat.add fuel 1)) i

theorem dagTrace2F_nodup {mask fuel : Nat} {stock : List Nat} {forest : Nat → Nat × Nat}
    (nd : stock.Nodup) {i : Nat} {st : Nat × List Nat × List (Nat × Nat × Nat)}
    (h : dagTrace2F mask stock fuel forest i = some st) : st.2.1.Nodup := by
  unfold dagTrace2F at h
  suffices ∀ steps j s,
      (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          Bool.rec (match prev (Nat.sub parent 1) with | none => none | some st => childState2F mask token st)
            (Bool.rec none (some (fuel, subsetWordsF stock token, [])) (Nat.blt token (Nat.shiftLeft 1 (lenN stock))))
            (Nat.beq parent 0)) steps) j = some s → s.2.1.Nodup from this (fuel + 1) i st h
  intro steps; induction steps with
  | zero => intro j s h; contradiction
  | succ n ih =>
    intro j s h; dsimp only at h
    cases hp0 : Nat.beq (forest j).1 0
    · rw [hp0] at h; dsimp only at h
      cases hp : (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          Bool.rec (match prev (Nat.sub parent 1) with | none => none | some st => childState2F mask token st)
            (Bool.rec none (some (fuel, subsetWordsF stock token, [])) (Nat.blt token (Nat.shiftLeft 1 (lenN stock))))
            (Nat.beq parent 0)) n) (Nat.sub (forest j).1 1) with
      | none => rw [hp] at h; contradiction
      | some p => rw [hp] at h; exact (childState2F_wf (ih _ _ hp) h).2
    · rw [hp0] at h; dsimp only at h
      cases ht : Nat.blt (forest j).2 (Nat.shiftLeft 1 (lenN stock))
      · rw [ht] at h; contradiction
      · rw [ht] at h; have e := Option.some.inj h; subst s; exact subsetWordsF_nodup nd _

def dagRefF (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (parent token : Nat)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  match links parent token with
  | none => false
  | some dest =>
    Bool.rec false
      (match states dest with
       | none => false
       | some saved => Bool.rec false (eqListN saved.2.1 state.2.1) (Nat.beq saved.1 state.1))
      (Nat.blt dest count)

def missCount2F (g1 g2 : Nat) (ws : List Nat) : Nat :=
  Nat.add (Bool.rec (Bool.rec 1 0 (memN g1 ws)) 0 (Nat.beq g1 0))
    (Bool.rec (Bool.rec (Bool.rec 1 0 (memN g2 ws)) 0 (Nat.beq g2 g1)) 0 (Nat.beq g2 0))

theorem missCount2F_eq (g1 g2 : Nat) (ws : List Nat) :
    missCount2F g1 g2 ws =
      (if g1 ≠ 0 ∧ g1 ∉ ws.toFinset then 1 else 0) +
      (if g2 ≠ 0 ∧ g2 ≠ g1 ∧ g2 ∉ ws.toFinset then 1 else 0) := by
  unfold missCount2F; congr 1
  · by_cases h1 : g1 = 0
    · simp [h1]
    · rw [beq_false_ne h1, memN_eq]; by_cases hm : g1 ∈ ws
      · simp [h1, hm, List.contains_iff_mem.mpr hm]
      · have hcf : ws.contains g1 = false := by cases h : ws.contains g1; rfl; exact absurd (List.contains_iff_mem.mp h) hm
        simp [h1, hm, hcf]
  · by_cases h2 : g2 = 0
    · simp [h2]
    · rw [beq_false_ne h2]; by_cases heq : g2 = g1
      · simp [h2, heq]
      · rw [beq_false_ne heq, memN_eq]; by_cases hm : g2 ∈ ws
        · simp [h2, heq, hm, List.contains_iff_mem.mpr hm]
        · have hcf : ws.contains g2 = false := by cases h : ws.contains g2; rfl; exact absurd (List.contains_iff_mem.mp h) hm
          simp [h2, heq, hm, hcf]

def dagLocal2F (mask g1 g2 : Nat) (bounds : List Bound2)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  let (fuel, ws, _) := state
  Bool.rec
    (Bool.rec
      (Bool.rec true
        (Bool.rec true
          (knownCloses2F g1 g2 bounds state)
          (Bool.rec (dagPart ws g2 (Nat.xor mask g2)) true (Nat.beq g2 0)))
        (Bool.rec (dagPart ws g1 (Nat.xor mask g1)) true (Nat.beq g1 0)))
      true (Nat.blt (Nat.add fuel (numGoals g1 g2)) (lenN ws)))
    true (Nat.blt fuel (missCount2F g1 g2 ws))

theorem dagLocal2F_open {mask g1 g2 : Nat} {bounds : List Bound2}
    {state : Nat × List Nat × List (Nat × Nat × Nat)}
    (hgm1 : Masked mask g1) (hgm2 : Masked mask g2) (hknown : KnownBin2 bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1 ∧ BoundMatch g1 g2 b)
    (nd : state.2.1.Nodup) {k : Nat} (hk : k ≤ state.1)
    (hlive : LiveBin2 mask g1 g2 k state.2.1.toFinset) :
    dagLocal2F mask g1 g2 bounds state = false := by
  obtain ⟨fuel, ws, hist⟩ := state; dsimp only at nd hk hlive
  unfold dagLocal2F; dsimp only
  have hm1 : Nat.blt fuel (missCount2F g1 g2 ws) = false := by
    have hm := liveBin2_missing_le hlive; rw [← missCount2F_eq] at hm
    cases h : Nat.blt fuel (missCount2F g1 g2 ws); rfl; have := Nat.blt_eq.mp h; omega
  have hm2 : Nat.blt (Nat.add fuel (numGoals g1 g2)) (lenN ws) = false := by
    have hc := liveBin2_card_le hlive; rw [List.toFinset_card_of_nodup nd] at hc; rw [lenN_eq]
    cases h : Nat.blt (fuel + numGoals g1 g2) ws.length; rfl; have := Nat.blt_eq.mp h; omega
  have hp1 : Bool.rec (dagPart ws g1 (Nat.xor mask g1)) true (Nat.beq g1 0) = true := by
    by_cases h0 : g1 = 0; simp [h0]
    rw [beq_false_ne h0]; exact dagPart_live2 (by unfold goalSet; simp [h0]) hgm1 hlive
  have hp2 : Bool.rec (dagPart ws g2 (Nat.xor mask g2)) true (Nat.beq g2 0) = true := by
    by_cases h0 : g2 = 0; simp [h0]
    rw [beq_false_ne h0]; exact dagPart_live2 (by unfold goalSet; simp [h0]) hgm2 hlive
  have hk0 : knownCloses2F g1 g2 bounds (fuel, ws, hist) = false := by
    cases h : knownCloses2F g1 g2 bounds (fuel, ws, hist); rfl
    exact False.elim (knownCloses2F_sound hsub nd hk hknown h hlive)
  rw [hm1, hm2, hp1, hp2, hk0]

def goalsHit2F (g1 g2 : Nat) (ws : List Nat) : Bool :=
  Bool.rec false (Bool.rec (memN g2 ws) true (Nat.beq g2 0)) (Bool.rec (memN g1 ws) true (Nat.beq g1 0))

def dagCheckChildren2F (mask g1 g2 : Nat) (bounds : List Bound2)
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  let (fuel, ws, hist) := state
  let n := lenN ws
  let ng := numGoals g1 g2
  Bool.rec
    (Bool.rec
      (Bool.rec false
        (treeBlockF 0 n (fun a =>
          let x := getDN ws a
          treeBlockF (Nat.add a 1) n (fun b =>
            let y := getDN ws b
            treeBlockF 0 4 (fun op =>
              forceW (binOpF mask op x y) (fun z =>
                Bool.rec
                  (Bool.rec
                    (treeBlockF 0 4 (fun keep =>
                      let keepA := Nat.beq (Nat.land keep 1) 1
                      let keepB := Nat.beq (Nat.land (Nat.shiftRight keep 1) 1) 1
                      let newLen := Nat.add (Nat.add (Nat.sub n 1) (Bool.rec 0 1 keepA)) (Bool.rec 0 1 keepB)
                      Bool.rec
                        (forceWs (insertSortedF z (dropValF (Bool.rec true false keepA) x (dropValF (Bool.rec true false keepB) y ws))) (fun ws' =>
                          let ch := (Nat.sub fuel 1, ws', (z, x, y) :: hist)
                          let tok := Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft a 4) b) 2) op) 2) keep
                          Bool.rec (dagLocal2F mask g1 g2 bounds ch) true (ref tok ch)))
                        true (Nat.blt (Nat.add (Nat.sub fuel 1) ng) newLen)))
                    true (memN z ws))
                  true (Nat.beq z 0))))))
        (Nat.blt n 17))
      true (Nat.beq fuel 0))
    false (goalsHit2F g1 g2 ws)

def dagCheckNode2F (mask g1 g2 : Nat) (bounds : List Bound2)
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some st => dagCheckChildren2F mask g1 g2 bounds (dagRefF count states links (Nat.add i 1)) st

def dagCheckRoots2F (mask g1 g2 : Nat) (bounds : List Bound2)
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (stock : List Nat) (fuel : Nat) : Bool :=
  treeBlockF 0 (Nat.shiftLeft 1 (lenN stock)) (fun token =>
    forceWs (subsetWordsF stock token) (fun ws =>
      let st := (fuel, ws, [])
      Bool.rec (dagLocal2F mask g1 g2 bounds st) true (ref token st)))

theorem dagAllNodes2F {mask g1 g2 fuel count : Nat} {stock : List Nat}
    {bounds : List Bound2} {forest : Nat → Nat × Nat} {links : Nat → Nat → Option Nat}
    (hgm1 : Masked mask g1) (hgm2 : Masked mask g2) (hknown : KnownBin2 bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1 ∧ BoundMatch g1 g2 b) (snd : stock.Nodup)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNode2F mask g1 g2 bounds count
      (dagTrace2F mask stock fuel forest) links i = true) :
    ∀ cap i st, i < count → dagTrace2F mask stock fuel forest i = some st →
      st.1 = cap → ∀ k, k ≤ cap → ¬LiveBin2 mask g1 g2 k st.2.1.toFinset := by
  intro cap; induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i st hi htr hcap k hk hlive
    obtain ⟨rem, ws, hist⟩ := st; dsimp only at hcap hlive
    have nd : ws.Nodup := dagTrace2F_nodup snd htr
    have hchk := hnodes i (Nat.zero_le i) hi
    unfold dagCheckNode2F at hchk; rw [htr] at hchk
    unfold dagCheckChildren2F at hchk; dsimp only at hchk
    cases hhit : goalsHit2F g1 g2 ws; swap; rw [hhit] at hchk; contradiction
    rw [hhit] at hchk; dsimp only at hchk
    generalize hS : ws.toFinset = S at hlive
    cases hlive with
    | done =>
      have hg1 : Bool.rec (memN g1 ws) true (Nat.beq g1 0) = true := by
        by_cases h0 : g1 = 0; simp [h0]
        rw [beq_false_ne h0, memN_eq, List.contains_iff_mem]
        exact List.mem_toFinset.mp (hS.symm ▸ (by unfold goalSet; simp [h0]))
      have hg2 : Bool.rec (memN g2 ws) true (Nat.beq g2 0) = true := by
        by_cases h0 : g2 = 0; simp [h0]
        rw [beq_false_ne h0, memN_eq, List.contains_iff_mem]
        exact List.mem_toFinset.mp (hS.symm ▸ (by unfold goalSet; simp [h0]))
      unfold goalsHit2F at hhit; rw [hg1, hg2] at hhit; contradiction
    | @step k' _ a0 b0 op0 ha0 hb0 hab0 _ _ hop0 hz0 hf0 keepA0 keepB0 tail0 =>
      rw [← hS] at ha0 hb0 hf0 tail0
      have hrem_ne : rem ≠ 0 := by omega
      have hrem_pos : Nat.beq rem 0 = false := beq_false_ne hrem_ne
      rw [hrem_pos] at hchk; dsimp only at hchk
      cases hn17 : Nat.blt (lenN ws) 17; rw [hn17] at hchk; contradiction
      rw [hn17] at hchk; dsimp only at hchk
      have haM : a0 ∈ ws := List.mem_toFinset.mp ha0
      have hbM : b0 ∈ ws := List.mem_toFinset.mp hb0
      obtain ⟨ia0, hia0, hea0⟩ := getElem_index_lt haM
      obtain ⟨ib0, hib0, heb0⟩ := getElem_index_lt hbM
      have hiab_ne : ia0 ≠ ib0 := fun heq => hab0 (hea0.symm.trans (heq ▸ heb0))
      have ⟨a, b, op, keepA, keepB, ha_lt, hab_lt, hb_lt, hop_lt, hax, hby, hzeq, htail⟩ :
          ∃ a b op keepA keepB, a < ws.length ∧ a < b ∧ b < ws.length ∧ op < 4 ∧
            ws.getD a 0 = (if ia0 < ib0 then a0 else b0) ∧
            ws.getD b 0 = (if ia0 < ib0 then b0 else a0) ∧
            binOp mask op (ws.getD a 0) (ws.getD b 0) = binOp mask op0 a0 b0 ∧
            LiveBin2 mask g1 g2 k' (insert (binOp mask op (ws.getD a 0) (ws.getD b 0))
              (dropIf (!keepA) (ws.getD a 0) (dropIf (!keepB) (ws.getD b 0) ws.toFinset))) := by
        by_cases hlt : ia0 < ib0
        · exact ⟨ia0, ib0, op0, keepA0, keepB0, hia0, hlt, hib0, hop0,
            by simp only [hlt, ite_true]; exact hea0, by simp only [hlt, ite_true]; exact heb0,
            by rw [hea0, heb0], by rw [hea0, heb0]; exact tail0⟩
        · obtain ⟨op1, hop1, hopEq⟩ := binOp_comm mask op0 a0 b0 hop0
          have hswap : dropIf (!keepB0) b0 (dropIf (!keepA0) a0 ws.toFinset) =
              dropIf (!keepA0) a0 (dropIf (!keepB0) b0 ws.toFinset) := by
            ext w; simp only [dropIf]; cases keepA0 <;> cases keepB0 <;> simp [Finset.mem_erase, and_left_comm]
          exact ⟨ib0, ia0, op1, keepB0, keepA0, hib0, by omega, hia0, hop1,
            by simp only [hlt, ite_false]; exact heb0, by simp only [hlt, ite_false]; exact hea0,
            by rw [hea0, heb0, hopEq], by rw [hea0, heb0, ← hopEq, hswap]; exact tail0⟩
      set x := ws.getD a 0; set y := ws.getD b 0; set z := binOp mask op x y
      set keep := (if keepA then 1 else 0) + (if keepB then 2 else 0)
      have hkeep_lt : keep < 4 := by cases keepA <;> cases keepB <;> simp [keep]
      have hkA : Nat.beq (Nat.land keep 1) 1 = keepA := by cases keepA <;> cases keepB <;> decide
      have hkB : Nat.beq (Nat.land (Nat.shiftRight keep 1) 1) 1 = keepB := by cases keepA <;> cases keepB <;> decide
      have hA := treeBlockF_at hchk (Nat.zero_le a) (by rw [lenN_eq]; exact ha_lt)
      have hB := treeBlockF_at hA (by omega : a + 1 ≤ b) (by rw [lenN_eq]; exact hb_lt)
      have hO := treeBlockF_at hB (Nat.zero_le op) hop_lt
      simp only [getDN_eq, binOpF_eq, forceW_eq] at hO
      have hznz : Nat.beq z 0 = false := beq_false_ne (hzeq.symm ▸ hz0)
      have hznm : memN z ws = false := by
        rw [memN_eq]; cases h : ws.contains z; rfl
        exact absurd (List.mem_toFinset.mpr (List.contains_iff_mem.mp h)) (hzeq.symm ▸ hf0)
      rw [hznz, hznm] at hO; dsimp only at hO
      have hKe := treeBlockF_at hO (Nat.zero_le keep) hkeep_lt
      simp only [hkA, hkB, lenN_eq, forceWs_eq] at hKe
      have hnotA : Bool.rec true false keepA = !keepA := by cases keepA <;> rfl
      have hnotB : Bool.rec true false keepB = !keepB := by cases keepB <;> rfl
      have hiteA : (Bool.rec 0 1 keepA : Nat) = if keepA then 1 else 0 := by cases keepA <;> rfl
      have hiteB : (Bool.rec 0 1 keepB : Nat) = if keepB then 1 else 0 := by cases keepB <;> rfl
      rw [hnotA, hnotB, hiteA, hiteB] at hKe
      set ws' := insertSortedF z (dropValF (!keepA) x (dropValF (!keepB) y ws))
      have hxM : x ∈ ws := by simp only [x, hax]; split; exact haM; exact hbM
      have hyM : y ∈ ws := by simp only [y, hby]; split; exact hbM; exact haM
      have hxy : x ≠ y := by simp only [x, y, hax, hby]; split; exact hab0; exact hab0.symm
      have hzNotW : z ∉ ws := fun hm => by rw [memN_eq, List.contains_iff_mem.mpr hm] at hznm; contradiction
      have hnd' : ws'.Nodup := insertSortedF_nodup (fun hm => hzNotW (dropValF_mem.mp (dropValF_mem.mp hm).1).1) (dropValF_nodup (dropValF_nodup nd))
      have hset' : ws'.toFinset = insert z (dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset)) := by
        ext w; simp only [ws', List.mem_toFinset, insertSortedF_mem, Finset.mem_insert, ← dropValF_toFinset]
      have hlive' : LiveBin2 mask g1 g2 k' ws'.toFinset := by rwa [hset']
      have hlen' := list_len_child (z := z) (keepA := keepA) (keepB := keepB) nd hxM hyM hxy hzNotW
      have hcard' : ws'.length ≤ rem - 1 + numGoals g1 g2 := by
        have := liveBin2_card_le hlive'; rw [List.toFinset_card_of_nodup hnd'] at this; omega
      have hwide : Nat.blt (Nat.add (Nat.sub rem 1) (numGoals g1 g2))
          (Nat.add (Nat.add (Nat.sub ws.length 1) (if keepA then 1 else 0)) (if keepB then 1 else 0)) = false := by
        change Nat.blt (rem - 1 + numGoals g1 g2) (ws.length - 1 + (if keepA then 1 else 0) + (if keepB then 1 else 0)) = false
        rw [← hlen']; cases h : Nat.blt (rem - 1 + numGoals g1 g2) ws'.length; rfl; have := Nat.blt_eq.mp h; omega
      rw [hwide] at hKe; dsimp only at hKe
      set tok := Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft a 4) b) 2) op) 2) keep
      cases href : dagRefF count (dagTrace2F mask stock fuel forest) links (Nat.add i 1) tok (Nat.sub rem 1, ws', (z, x, y) :: hist)
      · rw [href] at hKe; dsimp only at hKe
        have hopen := dagLocal2F_open (state := (Nat.sub rem 1, ws', (z, x, y) :: hist)) hgm1 hgm2 hknown hsub hnd' (k := k') (show k' ≤ Nat.sub rem 1 by change k' ≤ rem - 1; omega) hlive'
        rw [hopen] at hKe; contradiction
      · unfold dagRefF at href
        cases hlk : links (Nat.add i 1) tok with
        | none => rw [hlk] at href; contradiction
        | some dest =>
          rw [hlk] at href; dsimp only at href
          cases hdest : Nat.blt dest count; rw [hdest] at href; contradiction
          rw [hdest] at href; dsimp only at href
          cases htr2 : dagTrace2F mask stock fuel forest dest with
          | none => rw [htr2] at href; contradiction
          | some saved =>
            rw [htr2] at href; dsimp only at href
            cases hfEq : Nat.beq saved.1 (Nat.sub rem 1); rw [hfEq] at href; contradiction
            rw [hfEq] at href; dsimp only at href
            rw [eqListN_eq, beq_iff_eq] at href
            exact ih (rem - 1) (by omega) dest saved (Nat.blt_eq.mp hdest) htr2 (Nat.eq_of_beq_eq_true hfEq) k' (by omega) (href ▸ hlive')

theorem lowerDag2F {mask g1 g2 fuel count : Nat} {stock : List Nat}
    {bounds : List Bound2} {forest : Nat → Nat × Nat} {links : Nat → Nat → Option Nat}
    (hgm1 : Masked mask g1) (hgm2 : Masked mask g2)
    (hcs : stock.all (fun w => Nat.beq (canon mask w) w) = true) (snd : stock.Nodup)
    (hknown : KnownBin2 bounds) (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1 ∧ BoundMatch g1 g2 b)
    (hroots : dagCheckRoots2F mask g1 g2 bounds
      (dagRefF count (dagTrace2F mask stock fuel forest) links 0) stock fuel = true)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNode2F mask g1 g2 bounds count
      (dagTrace2F mask stock fuel forest) links i = true) :
    LowerBin2 mask stock g1 g2 (fuel + 1) := by
  intro vs hbuild hhit1 hhit2
  by_contra! hlt
  have hcs' : ∀ w ∈ stock, canon mask w = w := fun w hw => Nat.beq_eq.mp (List.all_eq_true.mp hcs w hw)
  obtain ⟨k, S, hk, hSsub, hlive⟩ := extractLiveBin2 hcs' hbuild hhit1 hhit2
  obtain ⟨tok, htok, hteq⟩ := exists_subsetToken stock S
  rw [Finset.inter_eq_left.mpr hSsub] at hteq
  have hpow : Nat.shiftLeft 1 (lenN stock) = 2 ^ stock.length := by
    rw [lenN_eq]; change 1 <<< stock.length = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hchk := treeBlockF_at hroots (Nat.zero_le tok) (by rw [hpow]; exact htok)
  simp only [forceWs_eq] at hchk
  have hnd : (subsetWordsF stock tok).Nodup := subsetWordsF_nodup snd tok
  have hlive' : LiveBin2 mask g1 g2 k (subsetWordsF stock tok).toFinset := by rwa [hteq]
  cases href : dagRefF count (dagTrace2F mask stock fuel forest) links 0 tok (fuel, subsetWordsF stock tok, [])
  · rw [href] at hchk; dsimp only at hchk
    have hopen := dagLocal2F_open (state := (fuel, subsetWordsF stock tok, [])) hgm1 hgm2 hknown hsub hnd (k := k) (by omega) hlive'
    rw [hopen] at hchk; contradiction
  · unfold dagRefF at href
    cases hlk : links 0 tok with
    | none => rw [hlk] at href; contradiction
    | some dest =>
      rw [hlk] at href; dsimp only at href
      cases hdest : Nat.blt dest count; rw [hdest] at href; contradiction
      rw [hdest] at href; dsimp only at href
      cases htr : dagTrace2F mask stock fuel forest dest with
      | none => rw [htr] at href; contradiction
      | some saved =>
        rw [htr] at href; dsimp only at href
        cases hfEq : Nat.beq saved.1 fuel; rw [hfEq] at href; contradiction
        rw [hfEq] at href; dsimp only at href
        rw [eqListN_eq, beq_iff_eq] at href
        exact dagAllNodes2F hgm1 hgm2 hknown hsub snd hnodes fuel dest saved (Nat.blt_eq.mp hdest) htr (Nat.eq_of_beq_eq_true hfEq) k (by omega) (href ▸ hlive')

theorem knownBin2_nil : KnownBin2 [] := by intro _ h; cases h
theorem knownBin2_cons {b : Bound2} {bs : List Bound2}
    (hb : LowerBin2 b.1 b.2.1 b.2.2.2.1 b.2.2.2.2 b.2.2.1) (hbs : KnownBin2 bs) :
    KnownBin2 (b :: bs) := by
  intro c hc; rcases List.mem_cons.mp hc with rfl | hc; exact hb; exact hbs c hc

def boundOK (mask g1 g2 : Nat) (b : Bound2) : Bool :=
  Nat.beq (mask &&& b.1) b.1 &&
  (Nat.beq b.2.2.2.1 0 || Nat.beq (canon b.1 g1) b.2.2.2.1) &&
  (Nat.beq b.2.2.2.2 0 || Nat.beq (canon b.1 g2) b.2.2.2.2)

theorem submask_all {mask g1 g2 : Nat} {bs : List Bound2}
    (h : bs.all (boundOK mask g1 g2) = true) :
    ∀ b ∈ bs, mask &&& b.1 = b.1 ∧ BoundMatch g1 g2 b := by
  intro b hb
  have h1 := List.all_eq_true.mp h b hb
  unfold boundOK at h1
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at h1
  exact ⟨h1.1.1, h1.1.2, h1.2⟩

theorem mkE {m g1 g2 f c : Nat} {s : List Nat} {d : List Bound2} {fr : Nat → Nat × Nat} {lk : Nat → Nat → Option Nat}
    (h1 : Masked m g1) (h2 : Masked m g2)
    (h3 : s.all (fun w => Nat.beq (canon m w) w) = true) (h4 : s.Nodup)
    (hk : KnownBin2 d) (hs : d.all (boundOK m g1 g2) = true)
    (hr : dagCheckRoots2F m g1 g2 d (dagRefF c (dagTrace2F m s f fr) lk 0) s f = true)
    (hn : treeBlockF 0 c (dagCheckNode2F m g1 g2 d c (dagTrace2F m s f fr) lk) = true) :
    LowerBin2 m s g1 g2 (f + 1) :=
  lowerDag2F h1 h2 h3 h4 hk (submask_all hs) hr (fun _ a b => treeBlockF_at hn a b)

def monoOp (op a b : Nat) : Nat := Bool.rec (Nat.lor a b) (Nat.land a b) (Nat.beq op 0)

theorem monoOp_comm (op a b : Nat) (hop : op < 2) : monoOp op a b = monoOp op b a := by
  cases (show op = 0 ∨ op = 1 by omega) with
  | inl h => subst h; change a &&& b = b &&& a; apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  | inr h => subst h; change a ||| b = b ||| a; apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_or, Bool.or_comm]

inductive Live1Not5 (fullMask T : Nat) : Bool → Nat → Finset Nat → Prop
  | done : Live1Not5 fullMask T true 0 {T}
  | flip {k : Nat} {S : Finset Nat} {a : Nat}
      (ha : a ∈ S) (hz0 : (fullMask ^^^ a) ≠ 0) (hzf : (fullMask ^^^ a) ≠ fullMask)
      (hf : (fullMask ^^^ a) ∉ S) (keepA : Bool) :
      Live1Not5 fullMask T true k (insert (fullMask ^^^ a) (dropIf (!keepA) a S)) →
      Live1Not5 fullMask T false k S
  | step {fl : Bool} {k : Nat} {S : Finset Nat} {a b op : Nat}
      (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
      (ha0 : a ≠ 0) (haf : a ≠ fullMask) (hb0 : b ≠ 0) (hbf : b ≠ fullMask)
      (hop : op < 2) (hz0 : monoOp op a b ≠ 0) (hzf : monoOp op a b ≠ fullMask)
      (hf : monoOp op a b ∉ S) (keepA keepB : Bool) :
      Live1Not5 fullMask T fl k (insert (monoOp op a b) (dropIf (!keepA) a (dropIf (!keepB) b S))) →
      Live1Not5 fullMask T fl (k + 1) S

theorem live1Not5_card_le {fullMask T : Nat} {fl : Bool} {k : Nat} {S : Finset Nat}
    (h : Live1Not5 fullMask T fl k S) : S.card ≤ k + 1 := by
  induction h with
  | done => simp
  | @flip k S a ha _ _ hf keepA _ ih =>
    have h1 := dropIf_card_le (!keepA) a S
    have hz' : (fullMask ^^^ a) ∉ dropIf (!keepA) a S := fun hm => hf (dropIf_subset _ _ _ hm)
    have h2 := Finset.card_insert_of_notMem hz'
    omega
  | @step fl k S a b op _ _ _ _ _ _ _ _ _ _ hf keepA keepB _ ih =>
    set z := monoOp op a b
    have h1 := dropIf_card_le (!keepB) b S
    have h2 := dropIf_card_le (!keepA) a (dropIf (!keepB) b S)
    have hz' : z ∉ dropIf (!keepA) a (dropIf (!keepB) b S) := fun hm => hf (dropIf_subset _ _ _ (dropIf_subset _ _ _ hm))
    have h3 := Finset.card_insert_of_notMem hz'
    omega

theorem live1Not5_agrees {fullMask T p n : Nat} {fl : Bool} {k : Nat} {S : Finset Nat}
    (hp : fullMask.testBit p = true) (hn : fullMask.testBit n = true)
    (h : Live1Not5 fullMask T fl k S) (hag : ∀ w ∈ S, w.testBit p = w.testBit n) :
    T.testBit p = T.testBit n := by
  induction h with
  | done => exact hag T (by simp)
  | @flip k S a ha _ _ _ keepA _ ih =>
    apply ih; intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
    · have ea := hag a ha; simp [Nat.testBit_xor, hp, hn, ea]
    · exact hag w (dropIf_subset _ _ _ hw)
  | @step fl k S a b op ha hb _ _ _ _ _ _ _ _ _ keepA keepB _ ih =>
    apply ih; intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
    · have ea := hag a ha; have eb := hag b hb
      cases hop0 : Nat.beq op 0
      · simp only [monoOp, hop0]; change (a ||| b).testBit p = (a ||| b).testBit n; simp [Nat.testBit_or, ea, eb]
      · simp only [monoOp, hop0]; change (a &&& b).testBit p = (a &&& b).testBit n; simp [Nat.testBit_and, ea, eb]
    · exact hag w (dropIf_subset _ _ _ (dropIf_subset _ _ _ hw))

theorem live1Not5_mono {fullMask T p n : Nat} {fl : Bool} {k : Nat} {S : Finset Nat}
    (hfl : fl = true) (h : Live1Not5 fullMask T fl k S)
    (himp : ∀ w ∈ S, w.testBit p = true → w.testBit n = true) :
    T.testBit p = true → T.testBit n = true := by
  induction h with
  | done => exact himp T (by simp)
  | flip => cases hfl
  | @step fl k S a b op ha hb _ _ _ _ _ _ _ _ _ keepA keepB _ ih =>
    apply ih hfl; intro w hw hwp; rcases Finset.mem_insert.mp hw with rfl | hw
    · cases hop0 : Nat.beq op 0
      · simp only [monoOp, hop0] at hwp ⊢
        change (a ||| b).testBit p = true at hwp; change (a ||| b).testBit n = true
        simp only [Nat.testBit_or, Bool.or_eq_true] at hwp ⊢
        rcases hwp with h1 | h2; exact Or.inl (himp a ha h1); exact Or.inr (himp b hb h2)
      · simp only [monoOp, hop0] at hwp ⊢
        change (a &&& b).testBit p = true at hwp; change (a &&& b).testBit n = true
        simp only [Nat.testBit_and, Bool.and_eq_true] at hwp ⊢
        exact ⟨himp a ha hwp.1, himp b hb hwp.2⟩
    · exact himp w (dropIf_subset _ _ _ (dropIf_subset _ _ _ hw)) hwp

theorem dagPart_live1Not5 {fullMask T k : Nat} {fl : Bool} {ws : List Nat}
    (hgm : Masked fullMask T) (hlive : Live1Not5 fullMask T fl k ws.toFinset) :
    dagPart ws T (fullMask ^^^ T) = true := by
  by_contra hf
  have hfalse : dagPart ws T (fullMask ^^^ T) = false := by cases h : dagPart ws T (fullMask ^^^ T) <;> simp_all
  obtain ⟨p, n, hp, hn, ag⟩ := dagPart_sound hfalse
  have hpm : fullMask.testBit p = true := by
    have e := congrArg (fun x => x.testBit p) hgm; simp only [Nat.testBit_and, hp, Bool.true_and] at e; exact e
  have hnm : fullMask.testBit n = true ∧ T.testBit n = false := by
    rw [Nat.testBit_xor] at hn
    have imp : T.testBit n = true → fullMask.testBit n = true := by
      intro hg; have e := congrArg (fun x => x.testBit n) hgm; simp only [Nat.testBit_and, hg, Bool.true_and] at e; exact e
    cases hm : fullMask.testBit n <;> cases hg : T.testBit n <;> simp_all
  have eq := live1Not5_agrees hpm hnm.1 hlive (fun w hw => ag w (List.mem_toFinset.mp hw))
  rw [hp, hnm.2] at eq; exact Bool.noConfusion eq

def monoPart2 (ws : List Nat) : Nat → Nat → Bool :=
  List.rec (fun p n => Bool.rec (Nat.beq n 0) true (Nat.beq p 0))
    (fun w _ rest p n =>
      Bool.rec
        (Bool.rec
          (forceW (Nat.land p w) (fun p1 =>
            forceW (Nat.land n w) (fun n1 =>
              Bool.rec false
                (forceW (Nat.xor p p1) (fun p0 => rest p0 n))
                (rest p1 n1))))
          true (Nat.beq n 0))
        true (Nat.beq p 0)) ws

theorem monoPart2_sound {ws : List Nat} {pos neg : Nat} (fail : monoPart2 ws pos neg = false) :
    ∃ p n, pos.testBit p = true ∧ neg.testBit n = true ∧
      ∀ w ∈ ws, w.testBit p = true → w.testBit n = true := by
  have nonempty {w : Nat} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
    by_contra h; apply hn; apply Nat.eq_of_testBit_eq; intro j
    cases hb : w.testBit j; exact (Nat.zero_testBit j).symm; exact False.elim (h ⟨j, hb⟩)
  induction ws generalizing pos neg with
  | nil =>
    unfold monoPart2 at fail; dsimp only at fail
    cases hp : Nat.beq pos 0
    · rw [hp] at fail; dsimp only at fail
      cases hn : Nat.beq neg 0
      · obtain ⟨p, hp'⟩ := nonempty (ne_of_beq_false hp)
        obtain ⟨n, hn'⟩ := nonempty (ne_of_beq_false hn)
        exact ⟨p, n, hp', hn', fun _ h => by cases h⟩
      · rw [hn] at fail; contradiction
    · rw [hp] at fail; contradiction
  | cons w ws ih =>
    unfold monoPart2 at fail; dsimp only at fail
    cases hp : Nat.beq pos 0; swap; rw [hp] at fail; contradiction
    rw [hp] at fail; dsimp only at fail
    cases hn : Nat.beq neg 0; swap; rw [hn] at fail; contradiction
    rw [hn] at fail; dsimp only at fail; rw [forceW_eq, forceW_eq] at fail
    change Bool.rec false (forceW (Nat.xor pos (Nat.land pos w)) (fun p0 => monoPart2 ws p0 neg)) (monoPart2 ws (Nat.land pos w) (Nat.land neg w)) = false at fail
    rw [forceW_eq] at fail
    cases h1 : monoPart2 ws (Nat.land pos w) (Nat.land neg w)
    · obtain ⟨p, n, hp1, hn1, hall⟩ := ih h1
      change (pos &&& w).testBit p = true at hp1
      change (neg &&& w).testBit n = true at hn1
      simp only [Nat.testBit_and, Bool.and_eq_true] at hp1 hn1
      refine ⟨p, n, hp1.1, hn1.1, fun u hu hup => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hn1.2
      · exact hall u hu hup
    · rw [h1] at fail; dsimp only at fail
      obtain ⟨p, n, hp0, hn0, hall⟩ := ih fail
      change (pos ^^^ (pos &&& w)).testBit p = true at hp0
      simp only [Nat.testBit_xor, Nat.testBit_and] at hp0
      have hpw : pos.testBit p = true ∧ w.testBit p = false := by
        cases h1 : pos.testBit p <;> cases h2 : w.testBit p <;> simp_all
      refine ⟨p, n, hpw.1, hn0, fun u hu hup => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · rw [hpw.2] at hup; contradiction
      · exact hall u hu hup

theorem monoPart_live1Not5 {fullMask T k : Nat} {ws : List Nat}
    (hgm : Masked fullMask T) (hlive : Live1Not5 fullMask T true k ws.toFinset) :
    monoPart2 ws T (fullMask ^^^ T) = true := by
  by_contra hf
  have hfalse : monoPart2 ws T (fullMask ^^^ T) = false := by cases h : monoPart2 ws T (fullMask ^^^ T) <;> simp_all
  obtain ⟨p, n, hp, hn, ag⟩ := monoPart2_sound hfalse
  have hnm : T.testBit n = false := by
    rw [Nat.testBit_xor] at hn
    have imp : T.testBit n = true → fullMask.testBit n = true := by
      intro hg; have e := congrArg (fun x => x.testBit n) hgm; simp only [Nat.testBit_and, hg, Bool.true_and] at e; exact e
    cases hm : fullMask.testBit n <;> cases hg : T.testBit n <;> simp_all
  have hres := live1Not5_mono rfl hlive (fun w hw => ag w (List.mem_toFinset.mp hw)) hp
  rw [hnm] at hres; exact Bool.noConfusion hres

theorem maskedBuild1Not5 {fullMask cut T : Nat} {fl : Bool} {k : Nat} {S : Finset Nat}
    (sub : fullMask &&& cut = cut) (hcg : canon cut T ≠ 0)
    (h : Live1Not5 fullMask T fl k S) :
    ∀ (bank : List Nat), (∀ w ∈ S, Avail bank (canon cut w)) →
      ∃ vs, vs.length + (flatSet cut S).card ≤ k ∧
        BuildsBin cut bank vs ∧ Avail (vs ++ bank) (canon cut (canon fullMask T)) := by
  have hc : canon cut (canon fullMask T) = canon cut T := canon_submask_any sub
  induction h with
  | done =>
    intro bank hsup
    rw [hc]
    have hfl : (flatSet cut ({T} : Finset Nat)).card = 0 := by unfold flatSet; simp [hcg]
    exact ⟨[], by simp [hfl], trivial, hsup T (by simp)⟩
  | @flip k S a ha _ _ hf keepA _ ih =>
    intro bank hsup
    set S1 := dropIf (!keepA) a S
    set S' := insert (fullMask ^^^ a) S1
    have hceq : canon cut (fullMask ^^^ a) = canon cut a := canon_sub_xor sub
    have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
      intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
      · rw [hceq]; exact hsup a ha
      · exact hsup w (dropIf_subset _ _ _ hw)
    have hfl1 : (flatSet cut S).card ≤ (flatSet cut S1).card + (if canon cut a = 0 then 1 else 0) := by
      unfold S1 dropIf; split; exact flatSet_erase; omega
    have hnot : (fullMask ^^^ a) ∉ S1 := fun hm => hf (dropIf_subset _ _ _ hm)
    have hfl2 : (flatSet cut S').card = if canon cut (fullMask ^^^ a) = 0 then (flatSet cut S1).card + 1 else (flatSet cut S1).card :=
      flatSet_insert_notMem hnot
    have hfl_le : (flatSet cut S).card ≤ (flatSet cut S').card := by rw [hceq] at hfl2; split at hfl2 <;> simp_all <;> omega
    obtain ⟨vs, hlen, hbd, h1⟩ := ih bank hsup'
    exact ⟨vs, by omega, hbd, h1⟩
  | @step fl k S a b op ha hb _ _ _ _ _ _ _ _ hf keepA keepB _ ih =>
    intro bank hsup
    set z := monoOp op a b
    set S1 := dropIf (!keepB) b S
    set S2 := dropIf (!keepA) a S1
    set S' := insert z S2
    have hS2sub : S2 ⊆ S := Finset.Subset.trans (dropIf_subset _ _ _) (dropIf_subset _ _ _)
    have hzNotS2 : z ∉ S2 := fun hm => hf (hS2sub hm)
    have hfl1 : (flatSet cut S).card ≤ (flatSet cut S1).card + (if canon cut b = 0 then 1 else 0) := by
      unfold S1 dropIf; split; exact flatSet_erase; omega
    have hfl2 : (flatSet cut S1).card ≤ (flatSet cut S2).card + (if canon cut a = 0 then 1 else 0) := by
      unfold S2 dropIf; split; exact flatSet_erase; omega
    have hfl3 : (flatSet cut S').card = if canon cut z = 0 then (flatSet cut S2).card + 1 else (flatSet cut S2).card :=
      flatSet_insert_notMem hzNotS2
    have hcz : canon cut z = 0 ∨ canon cut z = canon cut a ∨ canon cut z = canon cut b ∨
        ∃ op' < 4, canon cut z = binOp cut op' (canon cut a) (canon cut b) := by
      unfold z monoOp; cases Nat.beq op 0; exact canon_or_in_binOp cut a b; exact canon_and_in_binOp cut a b
    by_cases hfa : canon cut a = 0
    · by_cases hfb : canon cut b = 0
      · have hfz : canon cut z = 0 := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact h
          · exact h.trans hfa
          · exact h.trans hfb
          · rw [hfa, hfb] at h; rcases binOp_zero_left cut op' 0 with h0 | h0; exact h.trans h0; exact h.trans (h0.trans (canon_zero cut))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw; exact Or.inl hfz; exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, h1⟩ := ih bank hsup'
        simp only [hfa, hfb, hfz, ite_true] at hfl1 hfl2 hfl3
        exact ⟨vs, by omega, hbd, h1⟩
      · have hfz : canon cut z = 0 ∨ canon cut z = canon cut b := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact Or.inl h
          · exact Or.inl (h.trans hfa)
          · exact Or.inr h
          · rw [hfa] at h; rcases binOp_zero_left cut op' (canon cut b) with h0 | h0
            · exact Or.inl (h.trans h0)
            · exact Or.inr (h.trans (h0.trans (canon_idem cut b)))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
          · rcases hfz with h0 | hb'; exact Or.inl h0; rw [hb']; exact hsup b hb
          · exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, h1⟩ := ih bank hsup'
        simp only [hfa, hfb, ite_true, ite_false] at hfl1 hfl2
        have : (flatSet cut S2).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        exact ⟨vs, by omega, hbd, h1⟩
    · by_cases hfb : canon cut b = 0
      · have hfz : canon cut z = 0 ∨ canon cut z = canon cut a := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact Or.inl h
          · exact Or.inr h
          · exact Or.inl (h.trans hfb)
          · rw [hfb] at h; rcases binOp_zero_right cut op' (canon cut a) with h0 | h0
            · exact Or.inl (h.trans h0)
            · exact Or.inr (h.trans (h0.trans (canon_idem cut a)))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
          · rcases hfz with h0 | ha'; exact Or.inl h0; rw [ha']; exact hsup a ha
          · exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, h1⟩ := ih bank hsup'
        simp only [hfa, hfb, ite_true, ite_false] at hfl1 hfl2
        have : (flatSet cut S2).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        exact ⟨vs, by omega, hbd, h1⟩
      · simp only [hfa, hfb, ite_false] at hfl1 hfl2
        have hfl_le : (flatSet cut S).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        rcases hcz with h0 | ha' | hb' | ⟨op', hop', hbin⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw; exact Or.inl h0; exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, h1⟩ := ih bank hsup'
          exact ⟨vs, by omega, hbd, h1⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw; rw [ha']; exact hsup a ha; exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, h1⟩ := ih bank hsup'
          exact ⟨vs, by omega, hbd, h1⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw; rw [hb']; exact hsup b hb; exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, h1⟩ := ih bank hsup'
          exact ⟨vs, by omega, hbd, h1⟩
        · set cz := canon cut z
          have hgate : GateBin cut bank cz := ⟨canon cut a, canon cut b, op', hop', hsup a ha, hsup b hb, hbin⟩
          have hsup' : ∀ w ∈ S', Avail (cz :: bank) (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw; exact Or.inr List.mem_cons_self
            exact avail_weaken (fun u hu => List.mem_cons_of_mem _ hu) (hsup w (hS2sub hw))
          obtain ⟨vs, hlen, hbd, h1⟩ := ih (cz :: bank) hsup'
          refine ⟨cz :: vs, by simp only [List.length_cons]; omega, ⟨hgate, hbd⟩, ?_⟩
          exact avail_weaken (fun u hu => by simp only [List.mem_append, List.mem_cons] at hu ⊢; tauto) h1

theorem boundCloses2F_sound_1N5 {fullMask T fuel k : Nat} {fl : Bool} {ws : List Nat} {hist : List (Nat × Nat × Nat)} {b : Bound2}
    (sub : fullMask &&& b.1 = b.1) (hm : BoundMatch (canon fullMask T) 0 b) (hnd : ws.Nodup) (hk : k ≤ fuel)
    (hlow : LowerBin2 b.1 b.2.1 b.2.2.2.1 b.2.2.2.2 b.2.2.1)
    (hbg1 : b.2.2.2.1 ≠ 0) (hbg2 : b.2.2.2.2 = 0)
    (hclose : boundCloses2F (canon fullMask T) 0 (fuel, ws, hist) b = true)
    (hlive : Live1Not5 fullMask T fl k ws.toFinset) : False := by
  obtain ⟨cut, stock, lower, bg1, bg2⟩ := b
  dsimp only at sub hm hlow hbg1 hbg2
  subst hbg2
  have hcg_eq : canon cut (canon fullMask T) = bg1 := hm.1.resolve_left hbg1
  have hcgT : canon cut T ≠ 0 := by rwa [← canon_submask_any sub, hcg_eq]
  obtain ⟨hg1, _, replay, hbuild1, hlt, hsup0⟩ := boundCloses2F_extract hm hclose
  dsimp only at hlt hsup0
  have hsup : ∀ w ∈ ws.toFinset, Avail (replay ++ stock) (canon cut w) := fun w hw => hsup0 w (List.mem_toFinset.mp hw)
  obtain ⟨vs2, hlen2, hbuild2, hhit1⟩ := maskedBuild1Not5 sub hcgT hlive (replay ++ stock) hsup
  have hfc : flatCountF cut ws = (flatSet cut ws.toFinset).card := flatCountF_card cut hnd
  have hsl0 : flatSlack cut (canon fullMask T) 0 = 0 := by
    unfold flatSlack; rw [flatBitF_eq, flatBitF_eq, hcg_eq]; simp [hbg1]
  rw [hsl0] at hlt
  have hall := builds_append hbuild1 hbuild2
  have ha1 : Avail ((replay ++ vs2) ++ stock) bg1 := by
    rw [← hcg_eq]; exact avail_weaken (fun w hw => by simp only [List.mem_append] at hw ⊢; tauto) hhit1
  have hge := hlow (replay ++ vs2) hall ha1 (Or.inl rfl)
  rw [List.length_append] at hge; omega

theorem knownCloses2F_sound_1N5 {fullMask T fuel k : Nat} {fl : Bool} {ws : List Nat} {hist : List (Nat × Nat × Nat)} {bounds : List Bound2}
    (hsub : ∀ b ∈ bounds, fullMask &&& b.1 = b.1 ∧ BoundMatch (canon fullMask T) 0 b ∧ b.2.2.2.1 ≠ 0 ∧ b.2.2.2.2 = 0)
    (hnd : ws.Nodup) (hk : k ≤ fuel) (hkn : KnownBin2 bounds)
    (hclose : knownCloses2F (canon fullMask T) 0 bounds (fuel, ws, hist) = true)
    (hlive : Live1Not5 fullMask T fl k ws.toFinset) : False := by
  induction bounds with
  | nil => exact Bool.noConfusion hclose
  | cons b bs ih =>
    change Bool.rec (knownCloses2F (canon fullMask T) 0 bs (fuel, ws, hist)) true (boundCloses2F (canon fullMask T) 0 (fuel, ws, hist) b) = true at hclose
    cases hb : boundCloses2F (canon fullMask T) 0 (fuel, ws, hist) b
    · rw [hb] at hclose; exact ih (fun c hc => hsub c (List.mem_cons_of_mem _ hc)) (fun c hc => hkn c (List.mem_cons_of_mem _ hc)) hclose
    · have h0 := hsub b List.mem_cons_self
      exact boundCloses2F_sound_1N5 h0.1 h0.2.1 hnd hk (hkn b List.mem_cons_self) h0.2.2.1 h0.2.2.2 hb hlive

abbrev St1N5 := Nat × Bool × List Nat × List (Nat × Nat × Nat)

def childState1N5 (fullMask token : Nat) (st : St1N5) : Option St1N5 :=
  let (fuel, fl, ws, hist) := st
  Bool.rec

    (let t1 := Nat.shiftRight token 1
     let keep := Nat.land t1 3
     let op := Nat.land (Nat.shiftRight t1 2) 1
     let b := Nat.land (Nat.shiftRight t1 3) 15
     let a := Nat.shiftRight t1 7
     Bool.rec
       (Bool.rec none
         (Bool.rec none
           (let x := getDN ws a; let y := getDN ws b; let z := monoOp op x y
            Bool.rec
              (Bool.rec
                (Bool.rec
                  (let keepA := Nat.beq (Nat.land keep 1) 1
                   let keepB := Nat.beq (Nat.land (Nat.shiftRight keep 1) 1) 1
                   let rest := dropValF (Bool.rec true false keepA) x (dropValF (Bool.rec true false keepB) y ws)
                   some (Nat.sub fuel 1, fl, insertSortedF z rest, (z, x, y) :: hist))
                  none (memN z ws))
                none (Nat.beq z fullMask))
              none (Nat.beq z 0))
           (Nat.blt b (lenN ws)))
         (Nat.blt a b))
       none (Nat.beq fuel 0))

    (Bool.rec
      (let t1 := Nat.shiftRight token 1
       let keepA := Nat.beq (Nat.land t1 1) 1
       let a := Nat.shiftRight t1 1
       Bool.rec none
         (let x := getDN ws a; let z := Nat.xor fullMask x
          Bool.rec
            (Bool.rec
              (Bool.rec
                (let rest := dropValF (Bool.rec true false keepA) x ws
                 some (fuel, true, insertSortedF z rest, hist))
                none (memN z ws))
              none (Nat.beq z fullMask))
            none (Nat.beq z 0))
         (Nat.blt a (lenN ws)))
      none fl)
    (Nat.beq (Nat.land token 1) 1)

theorem childState1N5_wf {fullMask token : Nat} {st ch : St1N5}
    (nd : st.2.2.1.Nodup) (h : childState1N5 fullMask token st = some ch) :
    ch.2.2.1.Nodup := by
  obtain ⟨fuel, fl, ws, hist⟩ := st
  unfold childState1N5 at h; dsimp only at h
  cases hbit : Nat.beq (Nat.land token 1) 1
  · rw [hbit] at h; dsimp only at h
    cases hf0 : Nat.beq fuel 0; swap; rw [hf0] at h; contradiction
    rw [hf0] at h; dsimp only at h
    cases hab : Nat.blt (Nat.shiftRight (Nat.shiftRight token 1) 7) (Nat.land (Nat.shiftRight (Nat.shiftRight token 1) 3) 15); rw [hab] at h; contradiction
    rw [hab] at h; dsimp only at h
    cases hbl : Nat.blt (Nat.land (Nat.shiftRight (Nat.shiftRight token 1) 3) 15) (lenN ws); rw [hbl] at h; contradiction
    rw [hbl] at h; dsimp only at h
    set z := monoOp (Nat.land (Nat.shiftRight (Nat.shiftRight token 1) 2) 1) (getDN ws (Nat.shiftRight (Nat.shiftRight token 1) 7)) (getDN ws (Nat.land (Nat.shiftRight (Nat.shiftRight token 1) 3) 15))
    cases hz0 : Nat.beq z 0; swap; rw [hz0] at h; contradiction
    rw [hz0] at h; dsimp only at h
    cases hzf : Nat.beq z fullMask; swap; rw [hzf] at h; contradiction
    rw [hzf] at h; dsimp only at h
    cases hzm : memN z ws; swap; rw [hzm] at h; contradiction
    rw [hzm] at h; dsimp only at h
    have heq := Option.some.inj h; subst ch
    have hznm : z ∉ ws := fun hm => by rw [memN_eq, List.contains_iff_mem.mpr hm] at hzm; contradiction
    exact insertSortedF_nodup (fun hm => hznm (dropValF_mem.mp (dropValF_mem.mp hm).1).1) (dropValF_nodup (dropValF_nodup nd))
  · rw [hbit] at h; dsimp only at h
    cases fl; swap; contradiction
    dsimp only at h
    cases hal : Nat.blt (Nat.shiftRight (Nat.shiftRight token 1) 1) (lenN ws); rw [hal] at h; contradiction
    rw [hal] at h; dsimp only at h
    set z := Nat.xor fullMask (getDN ws (Nat.shiftRight (Nat.shiftRight token 1) 1))
    cases hz0 : Nat.beq z 0; swap; rw [hz0] at h; contradiction
    rw [hz0] at h; dsimp only at h
    cases hzf : Nat.beq z fullMask; swap; rw [hzf] at h; contradiction
    rw [hzf] at h; dsimp only at h
    cases hzm : memN z ws; swap; rw [hzm] at h; contradiction
    rw [hzm] at h; dsimp only at h
    have heq := Option.some.inj h; subst ch
    have hznm : z ∉ ws := fun hm => by rw [memN_eq, List.contains_iff_mem.mpr hm] at hzm; contradiction
    exact insertSortedF_nodup (fun hm => hznm (dropValF_mem.mp hm).1) (dropValF_nodup nd)

def dagTrace1N5 (fullMask : Nat) (stock : List Nat) (fuel : Nat) (forest : Nat → Nat × Nat) (i : Nat) : Option St1N5 :=
  (Nat.rec (motive := fun _ => Nat → Option St1N5) (fun _ => none)
    (fun _ prev j =>
      let (parent, token) := forest j
      Bool.rec
        (match prev (Nat.sub parent 1) with | none => none | some st => childState1N5 fullMask token st)
        (Bool.rec none (some (fuel, false, subsetWordsF stock token, []))
          (Nat.blt token (Nat.shiftLeft 1 (lenN stock))))
        (Nat.beq parent 0)) (Nat.add fuel 2)) i

theorem dagTrace1N5_nodup {fullMask fuel : Nat} {stock : List Nat} {forest : Nat → Nat × Nat}
    (nd : stock.Nodup) {i : Nat} {st : St1N5} (h : dagTrace1N5 fullMask stock fuel forest i = some st) :
    st.2.2.1.Nodup := by
  unfold dagTrace1N5 at h
  suffices ∀ steps j s,
      (Nat.rec (motive := fun _ => Nat → Option St1N5) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          Bool.rec (match prev (Nat.sub parent 1) with | none => none | some st => childState1N5 fullMask token st)
            (Bool.rec none (some (fuel, false, subsetWordsF stock token, [])) (Nat.blt token (Nat.shiftLeft 1 (lenN stock))))
            (Nat.beq parent 0)) steps) j = some s → s.2.2.1.Nodup from this (fuel + 2) i st h
  intro steps; induction steps with
  | zero => intro j s h; contradiction
  | succ n ih =>
    intro j s h; dsimp only at h
    cases hp0 : Nat.beq (forest j).1 0
    · rw [hp0] at h; dsimp only at h
      cases hp : (Nat.rec (motive := fun _ => Nat → Option St1N5) (fun _ => none) _ n) (Nat.sub (forest j).1 1) with
      | none => rw [hp] at h; contradiction
      | some p => rw [hp] at h; exact childState1N5_wf (ih _ _ hp) h
    · rw [hp0] at h; dsimp only at h
      cases ht : Nat.blt (forest j).2 (Nat.shiftLeft 1 (lenN stock))
      · rw [ht] at h; contradiction
      · rw [ht] at h; have e := Option.some.inj h; subst s; exact subsetWordsF_nodup nd _

def dagRef1N5 (count : Nat) (states : Nat → Option St1N5)
    (links : Nat → Nat → Option Nat) (parent token : Nat) (st : St1N5) : Bool :=
  match links parent token with
  | none => false
  | some dest =>
    Bool.rec false
      (match states dest with
       | none => false
       | some saved =>
         Bool.rec false
           (Bool.rec false (eqListN saved.2.2.1 st.2.2.1) (Bool.rec (Bool.rec true false st.2.1) (Bool.rec false true st.2.1) saved.2.1))
           (Nat.beq saved.1 st.1))
      (Nat.blt dest count)

def dagLocal1N5 (fullMask T cg : Nat) (bounds : List Bound2) (st : St1N5) : Bool :=
  let (fuel, fl, ws, hist) := st
  Bool.rec
    (Bool.rec
      (Bool.rec true (knownCloses2F cg 0 bounds (fuel, ws, hist)) (dagPart ws T (Nat.xor fullMask T)))
      (Bool.rec true (knownCloses2F cg 0 bounds (fuel, ws, hist)) (monoPart2 ws T (Nat.xor fullMask T)))
      fl)
    true (Nat.blt (Nat.add fuel 1) (lenN ws))

theorem dagLocal1N5_open {fullMask T : Nat} {bounds : List Bound2} {st : St1N5}
    (hgm : Masked fullMask T) (hknown : KnownBin2 bounds)
    (hsub : ∀ b ∈ bounds, fullMask &&& b.1 = b.1 ∧ BoundMatch (canon fullMask T) 0 b ∧ b.2.2.2.1 ≠ 0 ∧ b.2.2.2.2 = 0)
    (nd : st.2.2.1.Nodup) {k : Nat} (hk : k ≤ st.1)
    (hlive : Live1Not5 fullMask T st.2.1 k st.2.2.1.toFinset) :
    dagLocal1N5 fullMask T (canon fullMask T) bounds st = false := by
  obtain ⟨fuel, fl, ws, hist⟩ := st; dsimp only at nd hk hlive
  unfold dagLocal1N5; dsimp only
  have hm : Nat.blt (Nat.add fuel 1) (lenN ws) = false := by
    have hc := live1Not5_card_le hlive; rw [List.toFinset_card_of_nodup nd] at hc; rw [lenN_eq]
    cases h : Nat.blt (fuel + 1) ws.length; rfl; have := Nat.blt_eq.mp h; omega
  have hk0 : knownCloses2F (canon fullMask T) 0 bounds (fuel, ws, hist) = false := by
    cases h : knownCloses2F (canon fullMask T) 0 bounds (fuel, ws, hist); rfl
    exact False.elim (knownCloses2F_sound_1N5 hsub nd hk hknown h hlive)
  rw [hm]; dsimp only
  cases fl
  · have hdp : dagPart ws T (Nat.xor fullMask T) = true := dagPart_live1Not5 hgm hlive
    rw [hdp]; exact hk0
  · have hmp : monoPart2 ws T (Nat.xor fullMask T) = true := monoPart_live1Not5 hgm hlive
    rw [hmp]; exact hk0

def dagCheckChildren1N5 (fullMask T cg : Nat) (bounds : List Bound2)
    (ref : Nat → St1N5 → Bool) (st : St1N5) : Bool :=
  let (fuel, fl, ws, hist) := st
  let n := lenN ws
  let binOK :=
    Bool.rec
      (treeBlockF 0 n (fun a =>
        let x := getDN ws a
        treeBlockF (Nat.add a 1) n (fun b =>
          let y := getDN ws b
          treeBlockF 0 2 (fun op =>
            forceW (monoOp op x y) (fun z =>
              Bool.rec
                (Bool.rec
                  (Bool.rec
                    (treeBlockF 0 4 (fun keep =>
                      let keepA := Nat.beq (Nat.land keep 1) 1
                      let keepB := Nat.beq (Nat.land (Nat.shiftRight keep 1) 1) 1
                      let newLen := Nat.add (Nat.add (Nat.sub n 1) (Bool.rec 0 1 keepA)) (Bool.rec 0 1 keepB)
                      Bool.rec
                        (forceWs (insertSortedF z (dropValF (Bool.rec true false keepA) x (dropValF (Bool.rec true false keepB) y ws))) (fun ws' =>
                          let ch : St1N5 := (Nat.sub fuel 1, fl, ws', (z, x, y) :: hist)
                          let tok := Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft a 4) b) 1) op) 2) keep) 1
                          Bool.rec (dagLocal1N5 fullMask T cg bounds ch) true (ref tok ch)))
                        true (Nat.blt fuel newLen)))
                    true (memN z ws))
                  true (Nat.beq z fullMask))
                true (Nat.beq z 0))))))
      true (Nat.beq fuel 0)
  let flipOK :=
    Bool.rec
      (treeBlockF 0 n (fun a =>
        let x := getDN ws a
        forceW (Nat.xor fullMask x) (fun z =>
          Bool.rec
            (Bool.rec
              (Bool.rec
                (treeBlockF 0 2 (fun keep =>
                  let keepA := Nat.beq keep 1
                  let newLen := Nat.add n (Bool.rec 0 1 keepA)
                  Bool.rec
                    (forceWs (insertSortedF z (dropValF (Bool.rec true false keepA) x ws)) (fun ws' =>
                      let ch : St1N5 := (fuel, true, ws', hist)
                      let tok := Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft a 1) keep) 1) 1
                      Bool.rec (dagLocal1N5 fullMask T cg bounds ch) true (ref tok ch)))
                    true (Nat.blt (Nat.add fuel 1) newLen)))
                true (memN z ws))
              true (Nat.beq z fullMask))
            true (Nat.beq z 0))))
      true fl
  Bool.rec
    (Bool.rec false (Bool.rec false flipOK binOK) (Nat.blt n 17))
    false (Bool.rec false (memN T ws) fl)

def dagCheckNode1N5 (fullMask T cg : Nat) (bounds : List Bound2)
    (count : Nat) (states : Nat → Option St1N5) (links : Nat → Nat → Option Nat) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some st => dagCheckChildren1N5 fullMask T cg bounds (dagRef1N5 count states links (Nat.add i 1)) st

def dagCheckRoots1N5 (fullMask T cg : Nat) (bounds : List Bound2)
    (ref : Nat → St1N5 → Bool) (stock : List Nat) (fuel : Nat) : Bool :=
  treeBlockF 0 (Nat.shiftLeft 1 (lenN stock)) (fun token =>
    forceWs (subsetWordsF stock token) (fun ws =>
      let st : St1N5 := (fuel, false, ws, [])
      Bool.rec (dagLocal1N5 fullMask T cg bounds st) true (ref token st)))

def rankSt (rem : Nat) (fl : Bool) : Nat := 2 * rem + (if fl then 0 else 1)

theorem dagAllNodes1N5 {fullMask T fuel count : Nat} {stock : List Nat}
    {bounds : List Bound2} {forest : Nat → Nat × Nat} {links : Nat → Nat → Option Nat}
    (hgm : Masked fullMask T) (hknown : KnownBin2 bounds)
    (hsub : ∀ b ∈ bounds, fullMask &&& b.1 = b.1 ∧ BoundMatch (canon fullMask T) 0 b ∧ b.2.2.2.1 ≠ 0 ∧ b.2.2.2.2 = 0)
    (snd : stock.Nodup)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNode1N5 fullMask T (canon fullMask T) bounds count
      (dagTrace1N5 fullMask stock fuel forest) links i = true) :
    ∀ rk i st, i < count → dagTrace1N5 fullMask stock fuel forest i = some st →
      rankSt st.1 st.2.1 = rk → ∀ k, k ≤ st.1 → ¬Live1Not5 fullMask T st.2.1 k st.2.2.1.toFinset := by
  intro rk; induction rk using Nat.strong_induction_on with
  | ind rk ih =>
    intro i st hi htr hrk k hk hlive
    obtain ⟨rem, fl, ws, hist⟩ := st; dsimp only at hrk hk hlive
    have nd : ws.Nodup := dagTrace1N5_nodup snd htr
    have hchk := hnodes i (Nat.zero_le i) hi
    unfold dagCheckNode1N5 at hchk; rw [htr] at hchk
    unfold dagCheckChildren1N5 at hchk; dsimp only at hchk
    cases hhit : (Bool.rec false (memN T ws) fl : Bool); swap; rw [hhit] at hchk; contradiction
    rw [hhit] at hchk; dsimp only at hchk
    cases hn17 : Nat.blt (lenN ws) 17; rw [hn17] at hchk; contradiction
    rw [hn17] at hchk; dsimp only at hchk
    have hbinOK : (Bool.rec (treeBlockF 0 (lenN ws) fun a =>
        treeBlockF (Nat.add a 1) (lenN ws) fun b =>
          treeBlockF 0 2 fun op =>
            forceW (monoOp op (getDN ws a) (getDN ws b)) fun z =>
              Bool.rec (Bool.rec (Bool.rec (treeBlockF 0 4 fun keep =>
                let keepA := Nat.beq (Nat.land keep 1) 1
                let keepB := Nat.beq (Nat.land (Nat.shiftRight keep 1) 1) 1
                let newLen := Nat.add (Nat.add (Nat.sub (lenN ws) 1) (Bool.rec 0 1 keepA)) (Bool.rec 0 1 keepB)
                Bool.rec (forceWs (insertSortedF z (dropValF (Bool.rec true false keepA) (getDN ws a) (dropValF (Bool.rec true false keepB) (getDN ws b) ws))) fun ws' =>
                  let ch : St1N5 := (Nat.sub rem 1, fl, ws', (z, getDN ws a, getDN ws b) :: hist)
                  let tok := Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft a 4) b) 1) op) 2) keep) 1
                  Bool.rec (dagLocal1N5 fullMask T (canon fullMask T) bounds ch) true (dagRef1N5 count (dagTrace1N5 fullMask stock fuel forest) links (Nat.add i 1) tok ch))
                  true (Nat.blt rem newLen))
                true (memN z ws)) true (Nat.beq z fullMask)) true (Nat.beq z 0))
        true (Nat.beq rem 0)) = true := by
      cases h : (Bool.rec _ true (Nat.beq rem 0) : Bool); rw [h] at hchk; contradiction; rfl
    have hflipOK : (Bool.rec (treeBlockF 0 (lenN ws) fun a =>
        forceW (Nat.xor fullMask (getDN ws a)) fun z =>
          Bool.rec (Bool.rec (Bool.rec (treeBlockF 0 2 fun keep =>
            let keepA := Nat.beq keep 1
            let newLen := Nat.add (lenN ws) (Bool.rec 0 1 keepA)
            Bool.rec (forceWs (insertSortedF z (dropValF (Bool.rec true false keepA) (getDN ws a) ws)) fun ws' =>
              let ch : St1N5 := (rem, true, ws', hist)
              let tok := Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft a 1) keep) 1) 1
              Bool.rec (dagLocal1N5 fullMask T (canon fullMask T) bounds ch) true (dagRef1N5 count (dagTrace1N5 fullMask stock fuel forest) links (Nat.add i 1) tok ch))
              true (Nat.blt (Nat.add rem 1) newLen))
            true (memN z ws)) true (Nat.beq z fullMask)) true (Nat.beq z 0))
        true fl) = true := by
      rw [hbinOK] at hchk; exact hchk
    generalize hS : ws.toFinset = S at hlive
    cases hlive with
    | done =>
      have hT : T ∈ ws := List.mem_toFinset.mp (hS.symm ▸ Finset.mem_singleton_self T)
      have hmt : memN T ws = true := by rw [memN_eq, List.contains_iff_mem]; exact hT
      simp [hmt] at hhit
    | @flip _ _ a0 ha0 hz0 hzf hf0 keepA0 tail0 =>
      rw [← hS] at ha0 hf0 tail0
      dsimp only at hflipOK
      have haM : a0 ∈ ws := List.mem_toFinset.mp ha0
      obtain ⟨ia, hia, hea⟩ := getElem_index_lt haM
      have hA := treeBlockF_at hflipOK (Nat.zero_le ia) (by rw [lenN_eq]; exact hia)
      rw [getDN_eq, hea, forceW_eq] at hA
      have hz0' : Nat.beq (Nat.xor fullMask a0) 0 = false := beq_false_ne hz0
      have hzf' : Nat.beq (Nat.xor fullMask a0) fullMask = false := beq_false_ne hzf
      have hznm : memN (Nat.xor fullMask a0) ws = false := by
        rw [memN_eq]; cases h : ws.contains (Nat.xor fullMask a0); rfl
        exact absurd (List.mem_toFinset.mpr (List.contains_iff_mem.mp h)) hf0
      rw [hz0', hzf', hznm] at hA; dsimp only at hA
      let kp : Nat := if keepA0 then 1 else 0
      have hkp_lt : kp < 2 := by cases keepA0 <;> simp [kp]
      have hK := treeBlockF_at hA (Nat.zero_le kp) hkp_lt
      have hkA : Nat.beq kp 1 = keepA0 := by cases keepA0 <;> rfl
      have hnotA : Bool.rec true false keepA0 = !keepA0 := by cases keepA0 <;> rfl
      have hiteA : (Bool.rec 0 1 keepA0 : Nat) = if keepA0 then 1 else 0 := by cases keepA0 <;> rfl
      simp only [hkA, lenN_eq, forceWs_eq, hnotA, hiteA] at hK
      set z := Nat.xor fullMask a0
      set ws' := insertSortedF z (dropValF (!keepA0) a0 ws)
      have hzNotW : z ∉ ws := fun hm => hf0 (List.mem_toFinset.mpr hm)
      have hnd' : ws'.Nodup := insertSortedF_nodup (fun hm => hzNotW (dropValF_mem.mp hm).1) (dropValF_nodup nd)
      have hset' : ws'.toFinset = insert z (dropIf (!keepA0) a0 ws.toFinset) := by
        ext w; simp only [ws', List.mem_toFinset, insertSortedF_mem, Finset.mem_insert, ← dropValF_toFinset]
      have hlive' : Live1Not5 fullMask T true k ws'.toFinset := by
        rw [hset']; exact tail0
      have hlen' : ws'.length = ws.length + (if keepA0 then 1 else 0) := by
        have h1 : ws'.toFinset.card = ws'.length := List.toFinset_card_of_nodup hnd'
        have h2 : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup nd
        rw [hset'] at h1
        have hz2 : z ∉ dropIf (!keepA0) a0 ws.toFinset := fun hm => hf0 (dropIf_subset _ _ _ hm)
        rw [Finset.card_insert_of_notMem hz2] at h1
        unfold dropIf at h1
        cases keepA0
        · simp only [Bool.not_false, ite_true, ite_false, Nat.add_zero] at h1 ⊢
          rw [← h1, ← h2]; exact Finset.card_erase_add_one ha0
        · simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at h1 ⊢; omega
      have hcard' : ws'.length ≤ rem + 1 := by
        have := live1Not5_card_le hlive'; rw [List.toFinset_card_of_nodup hnd'] at this; omega
      have hwide : Nat.blt (Nat.add rem 1) (Nat.add ws.length (if keepA0 then 1 else 0)) = false := by
        change Nat.blt (rem + 1) (ws.length + (if keepA0 then 1 else 0)) = false
        rw [← hlen']; cases h : Nat.blt (rem + 1) ws'.length; rfl; have := Nat.blt_eq.mp h; omega
      rw [hwide] at hK; dsimp only at hK
      set tok := Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft ia 1) kp) 1) 1
      cases href : dagRef1N5 count (dagTrace1N5 fullMask stock fuel forest) links (Nat.add i 1) tok (rem, true, ws', hist)
      · rw [href] at hK; dsimp only at hK
        have hopen := dagLocal1N5_open (st := (rem, true, ws', hist)) hgm hknown hsub hnd' (k := k) hk hlive'
        rw [hopen] at hK; contradiction
      · unfold dagRef1N5 at href
        cases hlk : links (Nat.add i 1) tok with
        | none => rw [hlk] at href; contradiction
        | some dest =>
          rw [hlk] at href; dsimp only at href
          cases hdest : Nat.blt dest count; rw [hdest] at href; contradiction
          rw [hdest] at href; dsimp only at href
          cases htr2 : dagTrace1N5 fullMask stock fuel forest dest with
          | none => rw [htr2] at href; contradiction
          | some saved =>
            rw [htr2] at href; dsimp only at href
            cases hfEq : Nat.beq saved.1 rem; rw [hfEq] at href; contradiction
            rw [hfEq] at href; dsimp only at href
            cases hfl2 : saved.2.1; rw [hfl2] at href; contradiction
            rw [hfl2] at href; dsimp only at href
            rw [eqListN_eq, beq_iff_eq] at href
            have hrk' : rankSt saved.1 saved.2.1 < rk := by
              rw [Nat.eq_of_beq_eq_true hfEq, hfl2, ← hrk]; unfold rankSt; simp
            exact ih (rankSt saved.1 saved.2.1) hrk' dest saved (Nat.blt_eq.mp hdest) htr2 rfl k
              (by rw [Nat.eq_of_beq_eq_true hfEq]; omega) (by rw [hfl2, href]; exact hlive')
    | @step _ k' _ a0 b0 op0 ha0 hb0 hab0 _ _ _ _ hop0 hz0 hzf hf0 keepA0 keepB0 tail0 =>
      rw [← hS] at ha0 hb0 hf0 tail0
      have hrem_ne : rem ≠ 0 := by omega
      rw [beq_false_ne hrem_ne] at hbinOK; dsimp only at hbinOK
      have haM : a0 ∈ ws := List.mem_toFinset.mp ha0
      have hbM : b0 ∈ ws := List.mem_toFinset.mp hb0
      obtain ⟨ia0, hia0, hea0⟩ := getElem_index_lt haM
      obtain ⟨ib0, hib0, heb0⟩ := getElem_index_lt hbM
      have hiab_ne : ia0 ≠ ib0 := fun heq => hab0 (hea0.symm.trans (heq ▸ heb0))
      let a := if ia0 < ib0 then ia0 else ib0
      let b := if ia0 < ib0 then ib0 else ia0
      let keepA := if ia0 < ib0 then keepA0 else keepB0
      let keepB := if ia0 < ib0 then keepB0 else keepA0
      have ha_lt : a < ws.length := by dsimp [a]; split <;> assumption
      have hab_lt : a < b := by dsimp [a, b]; split <;> omega
      have hb_lt : b < ws.length := by dsimp [b]; split <;> assumption
      have hax : ws.getD a 0 = if ia0 < ib0 then a0 else b0 := by dsimp [a]; split <;> assumption
      have hby : ws.getD b 0 = if ia0 < ib0 then b0 else a0 := by dsimp [b]; split <;> assumption
      have hzeq : monoOp op0 (ws.getD a 0) (ws.getD b 0) = monoOp op0 a0 b0 := by
        rw [hax, hby]; split; rfl; exact monoOp_comm op0 b0 a0 hop0
      have htail : Live1Not5 fullMask T fl k' (insert (monoOp op0 (ws.getD a 0) (ws.getD b 0))
          (dropIf (!keepA) (ws.getD a 0) (dropIf (!keepB) (ws.getD b 0) ws.toFinset))) := by
        rw [hzeq, hax, hby]; dsimp [keepA, keepB]; split
        · exact tail0
        · have hsw : dropIf (!keepB0) b0 (dropIf (!keepA0) a0 ws.toFinset) =
              dropIf (!keepA0) a0 (dropIf (!keepB0) b0 ws.toFinset) := by
            ext w; unfold dropIf; cases keepA0 <;> cases keepB0 <;> simp <;> tauto
          rwa [hsw]
      have hA := treeBlockF_at hbinOK (Nat.zero_le a) (by rw [lenN_eq]; exact ha_lt)
      have hB := treeBlockF_at hA (by change a + 1 ≤ b; omega) (by rw [lenN_eq]; exact hb_lt)
      have hO := treeBlockF_at hB (Nat.zero_le op0) hop0
      rw [getDN_eq, getDN_eq, forceW_eq] at hO
      set x := ws.getD a 0; set y := ws.getD b 0; set z := monoOp op0 x y
      have hz0' : Nat.beq z 0 = false := beq_false_ne (hzeq ▸ hz0)
      have hzf' : Nat.beq z fullMask = false := beq_false_ne (hzeq ▸ hzf)
      have hznm : memN z ws = false := by
        rw [memN_eq]; cases h : ws.contains z; rfl
        exact absurd (List.mem_toFinset.mpr (List.contains_iff_mem.mp h)) (hzeq ▸ hf0)
      rw [hz0', hzf', hznm] at hO; dsimp only at hO
      let keep : Nat := (if keepA then 1 else 0) + 2 * (if keepB then 1 else 0)
      have hkeep_lt : keep < 4 := by dsimp [keep]; cases keepA <;> cases keepB <;> decide
      have hKe := treeBlockF_at hO (Nat.zero_le keep) hkeep_lt
      have hkA : Nat.beq (Nat.land keep 1) 1 = keepA := by dsimp [keep]; cases keepA <;> cases keepB <;> decide
      have hkB : Nat.beq (Nat.land (Nat.shiftRight keep 1) 1) 1 = keepB := by dsimp [keep]; cases keepA <;> cases keepB <;> decide
      have hnotA : Bool.rec true false keepA = !keepA := by cases keepA <;> rfl
      have hnotB : Bool.rec true false keepB = !keepB := by cases keepB <;> rfl
      have hiteA : (Bool.rec 0 1 keepA : Nat) = if keepA then 1 else 0 := by cases keepA <;> rfl
      have hiteB : (Bool.rec 0 1 keepB : Nat) = if keepB then 1 else 0 := by cases keepB <;> rfl
      simp only [hkA, hkB, lenN_eq, forceWs_eq, hnotA, hnotB, hiteA, hiteB] at hKe
      set ws' := insertSortedF z (dropValF (!keepA) x (dropValF (!keepB) y ws))
      have hxM : x ∈ ws := by simp only [x, hax]; split; exact haM; exact hbM
      have hyM : y ∈ ws := by simp only [y, hby]; split; exact hbM; exact haM
      have hxy : x ≠ y := by simp only [x, y, hax, hby]; split; exact hab0; exact hab0.symm
      have hzNotW : z ∉ ws := fun hm => by rw [memN_eq, List.contains_iff_mem.mpr hm] at hznm; contradiction
      have hnd' : ws'.Nodup := insertSortedF_nodup (fun hm => hzNotW (dropValF_mem.mp (dropValF_mem.mp hm).1).1) (dropValF_nodup (dropValF_nodup nd))
      have hset' : ws'.toFinset = insert z (dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset)) := by
        ext w; simp only [ws', List.mem_toFinset, insertSortedF_mem, Finset.mem_insert, ← dropValF_toFinset]
      have hlive' : Live1Not5 fullMask T fl k' ws'.toFinset := by rwa [hset']
      have hlen' := list_len_child (z := z) (keepA := keepA) (keepB := keepB) nd hxM hyM hxy hzNotW
      have hcard' : ws'.length ≤ rem := by
        have := live1Not5_card_le hlive'; rw [List.toFinset_card_of_nodup hnd'] at this; omega
      have hwide : Nat.blt rem (Nat.add (Nat.add (Nat.sub ws.length 1) (if keepA then 1 else 0)) (if keepB then 1 else 0)) = false := by
        change Nat.blt rem (ws.length - 1 + (if keepA then 1 else 0) + (if keepB then 1 else 0)) = false
        rw [← hlen']; cases h : Nat.blt rem ws'.length; rfl; have := Nat.blt_eq.mp h; omega
      rw [hwide] at hKe; dsimp only at hKe
      set tok := Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft a 4) b) 1) op0) 2) keep) 1
      cases href : dagRef1N5 count (dagTrace1N5 fullMask stock fuel forest) links (Nat.add i 1) tok (Nat.sub rem 1, fl, ws', (z, x, y) :: hist)
      · rw [href] at hKe; dsimp only at hKe
        have hopen := dagLocal1N5_open (st := (Nat.sub rem 1, fl, ws', (z, x, y) :: hist)) hgm hknown hsub hnd'
          (k := k') (show k' ≤ Nat.sub rem 1 by change k' ≤ rem - 1; omega) hlive'
        rw [hopen] at hKe; contradiction
      · unfold dagRef1N5 at href
        cases hlk : links (Nat.add i 1) tok with
        | none => rw [hlk] at href; contradiction
        | some dest =>
          rw [hlk] at href; dsimp only at href
          cases hdest : Nat.blt dest count; rw [hdest] at href; contradiction
          rw [hdest] at href; dsimp only at href
          cases htr2 : dagTrace1N5 fullMask stock fuel forest dest with
          | none => rw [htr2] at href; contradiction
          | some saved =>
            rw [htr2] at href; dsimp only at href
            cases hfEq : Nat.beq saved.1 (Nat.sub rem 1); rw [hfEq] at href; contradiction
            rw [hfEq] at href; dsimp only at href
            have hflEq : saved.2.1 = fl := by
              cases h1 : saved.2.1 <;> cases h2 : fl <;> simp [h1, h2] at href ⊢
            rw [hflEq] at href
            have hbe : (Bool.rec (Bool.rec true false fl) (Bool.rec false true fl) fl : Bool) = true := by cases fl <;> rfl
            rw [hbe] at href; dsimp only at href
            rw [eqListN_eq, beq_iff_eq] at href
            have hrk' : rankSt saved.1 saved.2.1 < rk := by
              rw [Nat.eq_of_beq_eq_true hfEq, hflEq, ← hrk]; unfold rankSt; change 2 * (rem - 1) + _ < _; omega
            exact ih (rankSt saved.1 saved.2.1) hrk' dest saved (Nat.blt_eq.mp hdest) htr2 rfl k'
              (by rw [Nat.eq_of_beq_eq_true hfEq]; change k' ≤ rem - 1; omega) (by rw [hflEq, href]; exact hlive')

theorem lowerDag1N5 {fullMask T fuel count : Nat} {stock : List Nat}
    {bounds : List Bound2} {forest : Nat → Nat × Nat} {links : Nat → Nat → Option Nat}
    (hgm : Masked fullMask T) (snd : stock.Nodup)
    (hknown : KnownBin2 bounds)
    (hsub : ∀ b ∈ bounds, fullMask &&& b.1 = b.1 ∧ BoundMatch (canon fullMask T) 0 b ∧ b.2.2.2.1 ≠ 0 ∧ b.2.2.2.2 = 0)
    (hroots : dagCheckRoots1N5 fullMask T (canon fullMask T) bounds
      (dagRef1N5 count (dagTrace1N5 fullMask stock fuel forest) links 0) stock fuel = true)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNode1N5 fullMask T (canon fullMask T) bounds count
      (dagTrace1N5 fullMask stock fuel forest) links i = true) :
    ∀ k S, k ≤ fuel → S ⊆ stock.toFinset → ¬Live1Not5 fullMask T false k S := by
  intro k S hk hSsub hlive
  obtain ⟨tok, htok, hteq⟩ := exists_subsetToken stock S
  rw [Finset.inter_eq_left.mpr hSsub] at hteq
  have hpow : Nat.shiftLeft 1 (lenN stock) = 2 ^ stock.length := by
    rw [lenN_eq]; change 1 <<< stock.length = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hchk := treeBlockF_at hroots (Nat.zero_le tok) (by rw [hpow]; exact htok)
  simp only [forceWs_eq] at hchk
  have hnd : (subsetWordsF stock tok).Nodup := subsetWordsF_nodup snd tok
  have hlive' : Live1Not5 fullMask T false k (subsetWordsF stock tok).toFinset := by rwa [hteq]
  cases href : dagRef1N5 count (dagTrace1N5 fullMask stock fuel forest) links 0 tok (fuel, false, subsetWordsF stock tok, [])
  · rw [href] at hchk; dsimp only at hchk
    have hopen := dagLocal1N5_open (st := (fuel, false, subsetWordsF stock tok, [])) hgm hknown hsub hnd hk hlive'
    rw [hopen] at hchk; contradiction
  · unfold dagRef1N5 at href
    cases hlk : links 0 tok with
    | none => rw [hlk] at href; contradiction
    | some dest =>
      rw [hlk] at href; dsimp only at href
      cases hdest : Nat.blt dest count; rw [hdest] at href; contradiction
      rw [hdest] at href; dsimp only at href
      cases htr2 : dagTrace1N5 fullMask stock fuel forest dest with
      | none => rw [htr2] at href; contradiction
      | some saved =>
        rw [htr2] at href; dsimp only at href
        cases hfEq : Nat.beq saved.1 fuel; rw [hfEq] at href; contradiction
        rw [hfEq] at href; dsimp only at href
        cases hfl2 : saved.2.1; swap; rw [hfl2] at href; contradiction
        rw [hfl2] at href; dsimp only at href
        rw [eqListN_eq, beq_iff_eq] at href
        exact dagAllNodes1N5 hgm hknown hsub snd hnodes (rankSt saved.1 saved.2.1) dest saved
          (Nat.blt_eq.mp hdest) htr2 rfl k (by rw [Nat.eq_of_beq_eq_true hfEq]; omega) (by rw [hfl2, href]; exact hlive')

def fm5 : Nat := 0xffffffff
def varWord5 : Nat → Nat
  | 0 => 0xaaaaaaaa
  | 1 => 0xcccccccc
  | 2 => 0xf0f0f0f0
  | 3 => 0xff00ff00
  | 4 => 0xffff0000
  | _ => 0
def rawStock5 : List Nat := [varWord5 0, varWord5 1, varWord5 2, varWord5 3, varWord5 4]
def crootStock5 : List Nat := rawStock5.map (canon fm5)
def target5 : Nat := 4008241824

def legal5 (g : Gate) : Prop := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2
def isBinary5 (g : Gate) : Bool := match g.op with | .and => true | .or => true | _ => false
def binaryCost5 (gs : List Gate) : Nat := (gs.filter isBinary5).length
def notCount5 (gs : List Gate) : Nat := (gs.filter (fun g => !isBinary5 g)).length

def actionWord5 (w : List Nat) (g : Gate) : Nat :=
  let args := g.inputs.map fun i => w.getD i 0
  match g.op with
  | .and => args.foldr (· &&& ·) fm5
  | .or => args.foldr (· ||| ·) 0
  | .not => fm5 ^^^ (args.head?.getD 0)
  | _ => 0

def stepBool5 (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem actionWord5_bit {w : List Nat} {wb : List Bool} {g : Gate} {r : Nat}
    (hr : r < 32) (hg : legal5 g) (_hlen : w.length = wb.length)
    (hmatch : ∀ i, (w.getD i 0).testBit r = wb.getD i false) :
    (actionWord5 w g).testBit r = g.op.eval (g.inputs.map fun i => wb.getD i false) := by
  have hfm : fm5.testBit r = true := (by decide : ∀ r < 32, fm5.testBit r = true) r hr
  obtain ⟨op, args⟩ := g; obtain ⟨hop, hcap⟩ := hg; clear hcap
  rcases hop with rfl | rfl | rfl
  · simp only [actionWord5, GateOp.eval]
    induction args with
    | nil => simp [hfm]
    | cons a as ih => simp only [List.map_cons, List.foldr_cons, List.all_cons, id_eq, Nat.testBit_and, hmatch a, ih]
  · simp only [actionWord5, GateOp.eval]
    induction args with
    | nil => simp
    | cons a as ih => simp only [List.map_cons, List.foldr_cons, List.any_cons, id_eq, Nat.testBit_or, hmatch a, ih]
  · simp only [actionWord5, GateOp.eval]
    cases args with
    | nil => simp [hfm]
    | cons a _ => simp only [List.head?_cons, List.map_cons, List.headD_cons, Option.map_some, Option.getD_some, Nat.testBit_xor, hfm, hmatch a, Bool.true_xor]

theorem foldl_actionWord5_bit (gs : List Gate) (hgs : ∀ g ∈ gs, legal5 g) (w : List Nat) (wb : List Bool) {r : Nat}
    (hr : r < 32) (hlen : w.length = wb.length)
    (hmatch : ∀ i, (w.getD i 0).testBit r = wb.getD i false) :
    (gs.foldl (fun acc g => acc ++ [actionWord5 acc g]) w).length = (gs.foldl stepBool5 wb).length ∧
    ∀ i, ((gs.foldl (fun acc g => acc ++ [actionWord5 acc g]) w).getD i 0).testBit r =
      (gs.foldl stepBool5 wb).getD i false := by
  induction gs generalizing w wb with
  | nil => exact ⟨hlen, hmatch⟩
  | cons g gs ih =>
    have hg0 := hgs g List.mem_cons_self
    have hrest := fun x hx => hgs x (List.mem_cons_of_mem _ hx)
    apply ih hrest (w ++ [actionWord5 w g]) (stepBool5 wb g) (by simp [stepBool5, hlen])
    intro i
    by_cases hi : i < w.length
    · have hi' : i < wb.length := hlen ▸ hi
      simp only [stepBool5, List.getD_eq_getElem?_getD, List.getElem?_append_left hi, List.getElem?_append_left hi']
      simpa [List.getD_eq_getElem?_getD] using hmatch i
    · by_cases heq : i = w.length
      · subst heq
        have h1 : (w ++ [actionWord5 w g]).getD w.length 0 = actionWord5 w g := by
          simp [List.getD_eq_getElem?_getD]
        have h2 : (stepBool5 wb g).getD w.length false = g.op.eval (g.inputs.map fun i => wb.getD i false) := by
          simp [stepBool5, List.getD_eq_getElem?_getD, hlen]
        rw [h1, h2]; exact actionWord5_bit hr hg0 hlen hmatch
      · have hgt1 : (w ++ [actionWord5 w g]).length ≤ i := by simp; omega
        have hgt2 : (stepBool5 wb g).length ≤ i := by simp [stepBool5]; omega
        rw [List.getD_eq_default _ _ hgt1, List.getD_eq_default _ _ hgt2]; simp

theorem tableIndex5_lt32 (x : Fin 5 → Bool) : tableIndex x < 32 := by
  unfold tableIndex
  have h1 : ∀ i : Fin 5, (if x i = true then 2 ^ (i : ℕ) else 0) ≤ 2 ^ (i : ℕ) := by intro i; split; exact Nat.le_refl _; exact Nat.zero_le _
  have h2 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 5))) (fun i _ => h1 i)
  have h3 : Finset.univ.sum (fun i : Fin 5 => 2 ^ (i : ℕ)) = 31 := by decide
  omega

theorem tableIndex5_testBit (x : Fin 5 → Bool) (j : Fin 5) : (tableIndex x).testBit j.1 = x j := by
  unfold tableIndex
  have hsum : Finset.univ.sum (fun i : Fin 5 => if x i = true then 2 ^ (i : ℕ) else 0) =
      (if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0) +
      (if x 3 then 8 else 0) + (if x 4 then 16 else 0) := by
    rw [Fin.sum_univ_five]; simp
  rw [hsum]
  fin_cases j <;> dsimp only <;>
    cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3 <;> cases h4 : x 4 <;>
    simp [h0, h1, h2, h3, h4] <;> decide

theorem rawStock5_bit (x : Fin 5 → Bool) (i : Nat) :
    (rawStock5.getD i 0).testBit (tableIndex x) = (List.ofFn x).getD i false := by
  have hr : tableIndex x < 32 := tableIndex5_lt32 x
  have hvw : ∀ j < 5, ∀ r < 32, (varWord5 j).testBit r = r.testBit j := by decide
  match i with
  | 0 => change (varWord5 0).testBit (tableIndex x) = _; rw [hvw 0 (by omega) _ hr, tableIndex5_testBit x ⟨0, by omega⟩]; simp [List.ofFn_succ]
  | 1 => change (varWord5 1).testBit (tableIndex x) = _; rw [hvw 1 (by omega) _ hr, tableIndex5_testBit x ⟨1, by omega⟩]; simp [List.ofFn_succ]
  | 2 => change (varWord5 2).testBit (tableIndex x) = _; rw [hvw 2 (by omega) _ hr, tableIndex5_testBit x ⟨2, by omega⟩]; simp [List.ofFn_succ]
  | 3 => change (varWord5 3).testBit (tableIndex x) = _; rw [hvw 3 (by omega) _ hr, tableIndex5_testBit x ⟨3, by omega⟩]; simp [List.ofFn_succ]
  | 4 => change (varWord5 4).testBit (tableIndex x) = _; rw [hvw 4 (by omega) _ hr, tableIndex5_testBit x ⟨4, by omega⟩]; simp [List.ofFn_succ]
  | k + 5 =>
    rw [List.getD_eq_default rawStock5 0 (by simp [rawStock5]),
      List.getD_eq_default (List.ofFn x) false (by rw [List.length_ofFn]; omega)]; simp

theorem getD_mem5 {w : List Nat} {i : Nat} (hi : i < w.length) : w.getD i 0 ∈ w := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact List.getElem_mem hi

theorem actionWord5_masked {w : List Nat} {g : Gate} (hw : ∀ u ∈ w, Masked fm5 u) (hg : legal5 g) :
    Masked fm5 (actionWord5 w g) := by
  have hread : ∀ i, Masked fm5 (w.getD i 0) := fun i => by
    by_cases hi : i < w.length
    · exact hw _ (getD_mem5 hi)
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi)]; exact masked_zero fm5
  obtain ⟨op, args⟩ := g; obtain ⟨hop, hcap⟩ := hg; clear hcap
  rcases hop with rfl | rfl | rfl
  · simp only [actionWord5]
    induction args with
    | nil => exact masked_self fm5
    | cons a as ih =>
      simp only [List.map_cons, List.foldr_cons]
      unfold Masked at ih ⊢; apply Nat.eq_of_testBit_eq; intro k
      have e := congrArg (fun u => u.testBit k) ih; simp only [Nat.testBit_and] at e ⊢
      cases h1 : (w.getD a 0).testBit k <;> cases h2 : fm5.testBit k
      · simp
      · simp
      · rw [h2] at e; simp only [Bool.and_false, Bool.true_and] at e ⊢; exact e
      · simp
  · simp only [actionWord5]
    induction args with
    | nil => exact masked_zero fm5
    | cons a as ih =>
      simp only [List.map_cons, List.foldr_cons]
      have ha := hread a
      unfold Masked at ha ih ⊢; apply Nat.eq_of_testBit_eq; intro k
      have ea := congrArg (fun u => u.testBit k) ha; have eb := congrArg (fun u => u.testBit k) ih
      simp only [Nat.testBit_and, Nat.testBit_or] at ea eb ⊢
      cases h2 : fm5.testBit k
      · rw [h2] at ea eb; simp only [Bool.and_false] at ea eb ⊢; rw [← ea, ← eb]; rfl
      · simp only [Bool.and_true]
  · simp only [actionWord5]
    cases args with
    | nil => exact masked_xor (masked_self fm5) (masked_zero fm5)
    | cons a _ => exact masked_xor (masked_self fm5) (hread a)

theorem foldl_actionWord5_masked (gs : List Gate) (hgs : ∀ g ∈ gs, legal5 g) (w : List Nat)
    (hw : ∀ u ∈ w, Masked fm5 u) :
    ∀ u ∈ gs.foldl (fun acc g => acc ++ [actionWord5 acc g]) w, Masked fm5 u := by
  induction gs generalizing w with
  | nil => exact hw
  | cons g gs ih =>
    apply ih (fun x hx => hgs x (List.mem_cons_of_mem _ hx)) (w ++ [actionWord5 w g])
    intro u hu; rcases List.mem_append.mp hu with hu | hu
    · exact hw u hu
    · rw [List.mem_singleton.mp hu]; exact actionWord5_masked hw (hgs g List.mem_cons_self)

theorem word5_eq_of_eval {w T : Nat} (hw : Masked fm5 w) (hT : Masked fm5 T)
    (heq : ∀ x : Fin 5 → Bool, w.testBit (tableIndex x) = T.testBit (tableIndex x)) : w = T := by
  apply Nat.eq_of_testBit_eq; intro r
  by_cases hr : r < 32
  · let x : Fin 5 → Bool := fun j => r.testBit j.1
    have hti : tableIndex x = r := by
      apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < 5
      · exact tableIndex5_testBit x ⟨k, hk⟩
      · have h5 : (32 : Nat) ≤ 2 ^ k := by have : (2 : Nat) ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega); omega
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (tableIndex5_lt32 x) h5),
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hr h5)]
    rw [← hti]; exact heq x
  · have hfm : fm5.testBit r = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : fm5 < 2 ^ 32) (Nat.pow_le_pow_right (by omega) (by omega)))
    have e1 := congrArg (fun u => u.testBit r) hw
    have e2 := congrArg (fun u => u.testBit r) hT
    simp only [Nat.testBit_and, hfm, Bool.and_false] at e1 e2; rw [← e1, ← e2]

theorem compileBin5_aux (gs : List Gate) (hg : ∀ g ∈ gs, legal5 g) (w bank : List Nat)
    (hw : ∀ u ∈ w, Avail bank (canon fm5 u)) :
    ∃ vs, vs.length ≤ binaryCost5 gs ∧ BuildsBin fm5 bank vs ∧
      ∀ u ∈ gs.foldl (fun acc g => acc ++ [actionWord5 acc g]) w, Avail (vs ++ bank) (canon fm5 u) := by
  induction gs generalizing w bank with
  | nil => exact ⟨[], Nat.le_refl _, trivial, by simpa using hw⟩
  | cons g gs ih =>
    have hg0 := hg g List.mem_cons_self
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    set z := actionWord5 w g
    have hread (i : Nat) : Avail bank (canon fm5 (w.getD i 0)) := by
      by_cases hi : i < w.length
      · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi), canon_zero]; exact Or.inl rfl
    have hstep : Avail bank (canon fm5 z) ∨ (isBinary5 g = true ∧ GateBin fm5 bank (canon fm5 z)) := by
      obtain ⟨op, args⟩ := g; obtain ⟨hop, hcap⟩ := hg0
      rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at hcap
      · rcases hop with rfl | rfl | rfl
        · left; simp [z, actionWord5, canon_self]; exact Or.inl rfl
        · left; simp [z, actionWord5, canon_zero]; exact Or.inl rfl
        · left; simp [z, actionWord5, canon_self]; exact Or.inl rfl
      · rcases hop with rfl | rfl | rfl
        · left; simp only [z, actionWord5, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]; rw [canon_land]; exact hread i
        · left; simp only [z, actionWord5, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.or_zero]; exact hread i
        · left; simp only [z, actionWord5, List.head?_cons, Option.map_some, Option.getD_some]; rw [canon_xor_mask]; exact hread i
      · rcases hop with rfl | rfl | rfl
        · simp only [z, actionWord5, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
          have h1 : canon fm5 (w.getD i 0 &&& (w.getD j 0 &&& fm5)) = canon fm5 (w.getD i 0 &&& w.getD j 0) := by
            rw [← canon_land fm5 (w.getD i 0 &&& (w.getD j 0 &&& fm5)), ← canon_land fm5 (w.getD i 0 &&& w.getD j 0)]
            congr 1; apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_and]
            cases (w.getD i 0).testBit k <;> cases (w.getD j 0).testBit k <;> cases fm5.testBit k <;> rfl
          rw [h1]
          rcases canon_and_in_binOp fm5 (w.getD i 0) (w.getD j 0) with h0 | hi' | hj' | ⟨op', hop', hbin⟩
          · left; exact Or.inl h0
          · left; rw [hi']; exact hread i
          · left; rw [hj']; exact hread j
          · right; exact ⟨rfl, canon fm5 (w.getD i 0), canon fm5 (w.getD j 0), op', hop', hread i, hread j, hbin⟩
        · simp only [z, actionWord5, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.or_zero]
          rcases canon_or_in_binOp fm5 (w.getD i 0) (w.getD j 0) with h0 | hi' | hj' | ⟨op', hop', hbin⟩
          · left; exact Or.inl h0
          · left; rw [hi']; exact hread i
          · left; rw [hj']; exact hread j
          · right; exact ⟨rfl, canon fm5 (w.getD i 0), canon fm5 (w.getD j 0), op', hop', hread i, hread j, hbin⟩
        · left; simp only [z, actionWord5, List.head?_cons, Option.map_some, Option.getD_some]; rw [canon_xor_mask]; exact hread i
    rcases hstep with hav | ⟨hbin, hgate⟩
    · have hw' : ∀ u ∈ w ++ [z], Avail bank (canon fm5 u) := by
        intro u hu; rcases List.mem_append.mp hu with hu | hu; exact hw u hu; rw [List.mem_singleton.mp hu]; exact hav
      obtain ⟨vs, hlen, hbd, hall⟩ := ih hgs (w ++ [z]) bank hw'
      have hbc : binaryCost5 gs ≤ binaryCost5 (g :: gs) := by unfold binaryCost5; simp only [List.filter]; cases isBinary5 g <;> simp
      exact ⟨vs, Nat.le_trans hlen hbc, hbd, hall⟩
    · set cz := canon fm5 z
      have hw' : ∀ u ∈ w ++ [z], Avail (cz :: bank) (canon fm5 u) := by
        intro u hu; rcases List.mem_append.mp hu with hu | hu
        · exact avail_weaken (fun a ha => List.mem_cons_of_mem _ ha) (hw u hu)
        · rw [List.mem_singleton.mp hu]; exact Or.inr List.mem_cons_self
      obtain ⟨vs, hlen, hbd, hall⟩ := ih hgs (w ++ [z]) (cz :: bank) hw'
      have hbc : binaryCost5 (g :: gs) = binaryCost5 gs + 1 := by unfold binaryCost5; simp [hbin]
      refine ⟨cz :: vs, by simp only [List.length_cons, hbc]; omega, ⟨hgate, hbd⟩, ?_⟩
      intro u hu; exact avail_weaken (fun a ha => by simp only [List.mem_append, List.mem_cons] at ha ⊢; tauto) (hall u hu)

theorem compileBin5_drop_one (pre : List Gate) (g : Gate) (post : List Gate)
    (hg : ∀ x ∈ pre ++ g :: post, legal5 x) (hgbin : isBinary5 g = true)
    (w bank : List Nat) (hw : ∀ u ∈ w, Avail bank (canon fm5 u))
    (hred : ∀ w0 bank0, w0 = pre.foldl (fun acc x => acc ++ [actionWord5 acc x]) w →
      (∀ u ∈ w0, Avail bank0 (canon fm5 u)) → Avail bank0 (canon fm5 (actionWord5 w0 g))) :
    ∃ vs, vs.length + 1 ≤ binaryCost5 (pre ++ g :: post) ∧ BuildsBin fm5 bank vs ∧
      ∀ u ∈ (pre ++ g :: post).foldl (fun acc x => acc ++ [actionWord5 acc x]) w, Avail (vs ++ bank) (canon fm5 u) := by
  have hpre : ∀ x ∈ pre, legal5 x := fun x hx => hg x (List.mem_append_left _ hx)
  have hpost : ∀ x ∈ post, legal5 x := fun x hx => hg x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
  obtain ⟨vs1, hlen1, hbd1, hall1⟩ := compileBin5_aux pre hpre w bank hw
  set w1 := pre.foldl (fun acc x => acc ++ [actionWord5 acc x]) w
  set z := actionWord5 w1 g
  have hav : Avail (vs1 ++ bank) (canon fm5 z) := hred w1 (vs1 ++ bank) rfl hall1
  have hw2 : ∀ u ∈ w1 ++ [z], Avail (vs1 ++ bank) (canon fm5 u) := by
    intro u hu; rcases List.mem_append.mp hu with hu | hu; exact hall1 u hu; rw [List.mem_singleton.mp hu]; exact hav
  obtain ⟨vs2, hlen2, hbd2, hall2⟩ := compileBin5_aux post hpost (w1 ++ [z]) (vs1 ++ bank) hw2
  have hbc : binaryCost5 (pre ++ g :: post) = binaryCost5 pre + 1 + binaryCost5 post := by
    unfold binaryCost5; simp [List.filter_append, List.filter_cons, hgbin]; omega
  refine ⟨vs1 ++ vs2, by rw [List.length_append, hbc]; omega, builds_append hbd1 hbd2, ?_⟩
  intro u hu
  rw [List.foldl_append, List.foldl_cons] at hu
  exact avail_weaken (fun a ha => by simp only [List.mem_append] at ha ⊢; tauto) (hall2 u hu)

theorem every_bin_strict (C : Circuit) (hfan : PEqualNP.MetaComplexity.FanInTwo C)
    (hbc : binaryCost5 C.gates ≤ 8) (hT : target5 ∈ C.gates.foldl (fun acc g => acc ++ [actionWord5 acc g]) rawStock5)
    (hlb8 : LowerBin2 fm5 crootStock5 (canon fm5 target5) 0 8)
    (pre post : List Gate) (g : Gate) (hsplit : C.gates = pre ++ g :: post) (hgbin : isBinary5 g = true) :
    let w1 := pre.foldl (fun acc x => acc ++ [actionWord5 acc x]) rawStock5
    ∃ a b, g.inputs = [a, b] ∧
      w1.getD a 0 ≠ 0 ∧ w1.getD a 0 ≠ fm5 ∧
      w1.getD b 0 ≠ 0 ∧ w1.getD b 0 ≠ fm5 ∧
      w1.getD a 0 ≠ w1.getD b 0 ∧
      actionWord5 w1 g ≠ 0 ∧ actionWord5 w1 g ≠ fm5 ∧
      actionWord5 w1 g ∉ w1 := by
  have hlegal : ∀ x ∈ C.gates, legal5 x := fun x hx => by
    have h := hfan x hx; exact ⟨by simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using h.1, h.2⟩
  have hw0 : ∀ u ∈ rawStock5, Avail crootStock5 (canon fm5 u) := fun u hu => Or.inr (List.mem_map.mpr ⟨u, hu, rfl⟩)
  have hmk : ∀ u ∈ pre.foldl (fun acc x => acc ++ [actionWord5 acc x]) rawStock5, Masked fm5 u :=
    foldl_actionWord5_masked pre (fun x hx => hlegal x (hsplit ▸ List.mem_append_left _ hx)) rawStock5 (by decide)
  have hmk_get : ∀ i, Masked fm5 ((pre.foldl (fun acc x => acc ++ [actionWord5 acc x]) rawStock5).getD i 0) := fun i => by
    set w1 := pre.foldl (fun acc x => acc ++ [actionWord5 acc x]) rawStock5
    by_cases hi : i < w1.length
    · exact hmk _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi)]; exact masked_zero fm5
  have hcontra : ∀ (hred : ∀ w0 bank0, w0 = pre.foldl (fun acc x => acc ++ [actionWord5 acc x]) rawStock5 →
      (∀ u ∈ w0, Avail bank0 (canon fm5 u)) → Avail bank0 (canon fm5 (actionWord5 w0 g))), False := by
    intro hred
    obtain ⟨vs, hlen, hbd, hall⟩ := compileBin5_drop_one pre g post (hsplit ▸ hlegal) hgbin rawStock5 crootStock5 hw0 hred
    have hge := hlb8 vs hbd (hall target5 (hsplit ▸ hT)) (Or.inl rfl)
    rw [← hsplit] at hlen; omega
  set w1 := pre.foldl (fun acc x => acc ++ [actionWord5 acc x]) rawStock5
  have hg0 : legal5 g := hlegal g (hsplit ▸ List.mem_append_right _ List.mem_cons_self)
  obtain ⟨op, args⟩ := g; obtain ⟨hop, hcap⟩ := hg0
  have hop_bin : op = .and ∨ op = .or := by
    rcases hop with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · simp [isBinary5] at hgbin
  have hlen2 : ∃ a b, args = [a, b] := by
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩ <;> simp at hcap
    · exfalso; apply hcontra; intro w0 bank0 _ _
      rcases hop_bin with rfl | rfl <;> simp [actionWord5, canon_self, canon_zero]; exact Or.inl rfl; exact Or.inl rfl
    · exfalso; apply hcontra; intro w0 bank0 _ hall0
      have hr : Avail bank0 (canon fm5 (w0.getD a 0)) := by
        by_cases hi : a < w0.length; exact hall0 _ (getD_mem5 hi)
        rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi), canon_zero]; exact Or.inl rfl
      rcases hop_bin with rfl | rfl
      · simp only [actionWord5, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]; rwa [canon_land]
      · simp only [actionWord5, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.or_zero]; exact hr
    · exact ⟨a, b, rfl⟩
  obtain ⟨a, b, rfl⟩ := hlen2
  have hact_eq : actionWord5 w1 ⟨op, [a, b]⟩ = match op with | .and => (w1.getD a 0 &&& w1.getD b 0) | _ => (w1.getD a 0 ||| w1.getD b 0) := by
    rcases hop_bin with rfl | rfl
    · simp only [actionWord5, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
      have hmb := hmk_get b; unfold Masked at hmb; rw [hmb]
    · simp only [actionWord5, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.or_zero]
  have hne_z0 : actionWord5 w1 ⟨op, [a, b]⟩ ≠ 0 := fun h0 => hcontra (fun w0 _ hw0 _ => by subst hw0; rw [h0, canon_zero]; exact Or.inl rfl)
  have hne_zf : actionWord5 w1 ⟨op, [a, b]⟩ ≠ fm5 := fun hf => hcontra (fun w0 _ hw0 _ => by subst hw0; rw [hf, canon_self]; exact Or.inl rfl)
  have hnot_mem : actionWord5 w1 ⟨op, [a, b]⟩ ∉ w1 := fun hm => hcontra (fun w0 _ hw0 hall0 => by subst hw0; exact hall0 _ hm)
  have ha0 : w1.getD a 0 ≠ 0 := fun h0 => hcontra (fun w0 bank0 hw0 hall0 => by
    subst hw0; rw [hact_eq, h0]; rcases hop_bin with rfl | rfl
    · simp [canon_zero]; exact Or.inl rfl
    · simp only [Nat.zero_or]
      by_cases hi : b < w1.length; exact hall0 _ (getD_mem5 hi)
      rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi), canon_zero]; exact Or.inl rfl)
  have haf : w1.getD a 0 ≠ fm5 := fun hf => hcontra (fun w0 bank0 hw0 hall0 => by
    subst hw0; rw [hact_eq, hf]; rcases hop_bin with rfl | rfl
    · have hmb := hmk_get b; unfold Masked at hmb
      have : fm5 &&& w1.getD b 0 = w1.getD b 0 := by
        apply Nat.eq_of_testBit_eq; intro k; have e := congrArg (fun u => u.testBit k) hmb; simp only [Nat.testBit_and] at e ⊢; rw [Bool.and_comm]; exact e
      rw [this]
      by_cases hi : b < w1.length; exact hall0 _ (getD_mem5 hi)
      rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi), canon_zero]; exact Or.inl rfl
    · have : canon fm5 (fm5 ||| w1.getD b 0) = 0 := by
        rw [← canon_land]
        have : (fm5 ||| w1.getD b 0) &&& fm5 = fm5 := by
          apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_and, Nat.testBit_or]; cases fm5.testBit k <;> simp
        rw [this, canon_self]
      rw [this]; exact Or.inl rfl)
  have hb0 : w1.getD b 0 ≠ 0 := fun h0 => hcontra (fun w0 bank0 hw0 hall0 => by
    subst hw0; rw [hact_eq, h0]; rcases hop_bin with rfl | rfl
    · simp [canon_zero]; exact Or.inl rfl
    · simp only [Nat.or_zero]
      by_cases hi : a < w1.length; exact hall0 _ (getD_mem5 hi)
      rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi), canon_zero]; exact Or.inl rfl)
  have hbf : w1.getD b 0 ≠ fm5 := fun hf => hcontra (fun w0 bank0 hw0 hall0 => by
    subst hw0; rw [hact_eq, hf]; rcases hop_bin with rfl | rfl
    · have hma := hmk_get a; unfold Masked at hma; rw [hma]
      by_cases hi : a < w1.length; exact hall0 _ (getD_mem5 hi)
      rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi), canon_zero]; exact Or.inl rfl
    · have : canon fm5 (w1.getD a 0 ||| fm5) = 0 := by
        rw [← canon_land]
        have : (w1.getD a 0 ||| fm5) &&& fm5 = fm5 := by
          apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_and, Nat.testBit_or]; cases fm5.testBit k <;> simp
        rw [this, canon_self]
      rw [this]; exact Or.inl rfl)
  have hab : w1.getD a 0 ≠ w1.getD b 0 := fun heq => hcontra (fun w0 bank0 hw0 hall0 => by
    subst hw0; rw [hact_eq, heq]; rcases hop_bin with rfl | rfl
    · simp only [Nat.and_self]
      by_cases hi : b < w1.length; exact hall0 _ (getD_mem5 hi)
      rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi), canon_zero]; exact Or.inl rfl
    · simp only [Nat.or_self]
      by_cases hi : b < w1.length; exact hall0 _ (getD_mem5 hi)
      rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi), canon_zero]; exact Or.inl rfl)
  exact ⟨a, b, rfl, ha0, haf, hb0, hbf, hab, hne_z0, hne_zf, hnot_mem⟩

theorem foldl_mono_endpoints (gs : List Gate) (w : List Nat)
    (hw : ∀ u ∈ w, u.testBit 0 = false ∧ u.testBit 31 = true)
    (hgs : ∀ pre g post, gs = pre ++ g :: post →
      let w1 := pre.foldl (fun acc x => acc ++ [actionWord5 acc x]) w
      (g.op = .and ∨ g.op = .or) ∧ ∃ a b, g.inputs = [a, b] ∧ a < w1.length ∧ b < w1.length) :
    ∀ u ∈ gs.foldl (fun acc x => acc ++ [actionWord5 acc x]) w, u.testBit 0 = false ∧ u.testBit 31 = true := by
  induction gs generalizing w with
  | nil => exact hw
  | cons g gs ih =>
    obtain ⟨hop, a, b, hargs, ha, hb⟩ := hgs [] g gs rfl
    have hwa := hw (w.getD a 0) (getD_mem5 ha)
    have hwb := hw (w.getD b 0) (getD_mem5 hb)
    have hz : (actionWord5 w g).testBit 0 = false ∧ (actionWord5 w g).testBit 31 = true := by
      rcases hop with h | h <;> simp only [actionWord5, h, hargs, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
      · exact ⟨by simp only [Nat.testBit_and, hwa.1, hwb.1, Bool.false_and], by simp only [Nat.testBit_and, hwa.2, hwb.2, (by decide : fm5.testBit 31 = true), Bool.and_true]⟩
      · exact ⟨by simp only [Nat.testBit_or, hwa.1, hwb.1, Nat.zero_testBit, Bool.or_false], by simp only [Nat.testBit_or, hwa.2, hwb.2, Bool.true_or]⟩
    apply ih (w ++ [actionWord5 w g])
    · intro u hu; rcases List.mem_append.mp hu with hu | hu; exact hw u hu; rw [List.mem_singleton.mp hu]; exact hz
    · intro pre' g' post' heq
      have h' := hgs (g :: pre') g' post' (by simp [heq])
      simpa [List.foldl_cons] using h'

theorem foldl_getD_prefix (gs : List Gate) (w : List Nat) {i : Nat} (hi : i < w.length) :
    (gs.foldl (fun acc g => acc ++ [actionWord5 acc g]) w).getD i 0 = w.getD i 0 := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [ih (w ++ [actionWord5 w g]) (by simp; omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem foldl_len5 (gs : List Gate) (w : List Nat) :
    (gs.foldl (fun acc g => acc ++ [actionWord5 acc g]) w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega

def usedInputs5 (g : Gate) : Finset Nat :=
  match g.op with
  | .not => {g.inputs.headD 0}
  | _ => g.inputs.toFinset

def idxSet5 (gs : List Gate) (out : Nat) : Nat → Finset Nat
  | 0 => {out}
  | d + 1 =>
    let k := gs.length - (d + 1)
    let prev := idxSet5 gs out d
    if (5 + k) ∈ prev then (prev.erase (5 + k)) ∪ usedInputs5 (gs.getD k ⟨.and, []⟩) else prev

theorem idxSet5_persists (gs : List Gate) (out x d1 d2 : Nat)
    (hd : d1 ≤ d2) (hx : x < 5 + (gs.length - d2)) (hmem : x ∈ idxSet5 gs out d1) :
    x ∈ idxSet5 gs out d2 := by
  induction d2 with
  | zero =>
    have h0 : d1 = 0 := by omega
    subst h0; exact hmem
  | succ d ih =>
    by_cases hle : d1 ≤ d
    · have hprev := ih hle (by omega)
      unfold idxSet5; dsimp only
      split
      · apply Finset.mem_union_left; exact Finset.mem_erase.mpr ⟨by omega, hprev⟩
      · exact hprev
    · have h1 : d1 = d + 1 := by omega
      subst h1; exact hmem

theorem idxSet5_live_ge (gs : List Gate) (out p : Nat)
    (hnd : ∀ j < gs.length, out = 5 + j ∨ ∃ i < gs.length, j < i ∧ 5 + j ∈ (gs.getD i ⟨.and, []⟩).inputs)
    (hbin : ∀ i < gs.length, p < i → (gs.getD i ⟨.and, []⟩).op ≠ .not) :
    ∀ d < gs.length, p ≤ gs.length - 1 - d → 5 + (gs.length - 1 - d) ∈ idxSet5 gs out d := by
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd hge
    set j := gs.length - 1 - d
    have hj : j < gs.length := by omega
    rcases hnd j hj with hout | ⟨i, hi, hji, hin⟩
    · apply idxSet5_persists gs out (5 + j) 0 d (Nat.zero_le d) (by omega)
      simp [idxSet5, hout]
    · set di := gs.length - 1 - i
      have hdi_lt : di < d := by omega
      have hmem_i : 5 + i ∈ idxSet5 gs out di := by
        have := ih di hdi_lt (by omega) (by omega)
        have heq : gs.length - 1 - di = i := by omega
        rwa [heq] at this
      have hnot_i : (gs.getD i ⟨.and, []⟩).op ≠ .not := hbin i hi (by omega)
      have hstep : 5 + j ∈ idxSet5 gs out (di + 1) := by
        unfold idxSet5; dsimp only
        have hk : gs.length - (di + 1) = i := by omega
        rw [hk, if_pos hmem_i]
        apply Finset.mem_union_right
        unfold usedInputs5
        cases hop : (gs.getD i ⟨.and, []⟩).op
        · exact List.mem_toFinset.mpr hin
        · exact List.mem_toFinset.mpr hin
        · exact absurd hop hnot_i
        · exact List.mem_toFinset.mpr hin
        · exact List.mem_toFinset.mpr hin
      exact idxSet5_persists gs out (5 + j) (di + 1) d (by omega) (by omega) hstep

theorem idxSet5_lt (gs : List Gate) (out : Nat) (hout : out < 5 + gs.length)
    (hrb : ∀ (k : Nat) (g : Gate), gs[k]? = some g → ∀ a ∈ g.inputs, a < 5 + k)
    (hnonempty : ∀ (k : Nat) (g : Gate), gs[k]? = some g → g.op = .not → g.inputs ≠ []) :
    ∀ d ≤ gs.length, ∀ x ∈ idxSet5 gs out d, x < 5 + (gs.length - d) := by
  intro d; induction d with
  | zero => intro _ x hx; simp [idxSet5] at hx; subst hx; simpa using hout
  | succ d ih =>
    intro hd x hx
    unfold idxSet5 at hx; dsimp only at hx
    set k := gs.length - (d + 1)
    have hk : k < gs.length := by omega
    have hprev := ih (by omega)
    split at hx
    · rcases Finset.mem_union.mp hx with hx1 | hx2
      · obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hx1
        have hlt := hprev x hm; omega
      · have hg : gs[k]? = some (gs.getD k ⟨.and, []⟩) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
        unfold usedInputs5 at hx2
        cases hnot : (gs.getD k ⟨.and, []⟩).op
        · rw [hnot] at hx2; exact hrb k _ hg x (List.mem_toFinset.mp hx2)
        · rw [hnot] at hx2; exact hrb k _ hg x (List.mem_toFinset.mp hx2)
        · rw [hnot] at hx2
          have hne := hnonempty k _ hg hnot
          have hx_eq : x = (gs.getD k ⟨.and, []⟩).inputs.headD 0 := Finset.mem_singleton.mp hx2
          cases hgi : (gs.getD k ⟨.and, []⟩).inputs with
          | nil => exact absurd hgi hne
          | cons a as =>
            rw [hgi] at hx_eq; simp only [List.headD_cons] at hx_eq; subst hx_eq
            exact hrb k _ hg x (by rw [hgi]; exact List.mem_cons_self)
        · rw [hnot] at hx2; exact hrb k _ hg x (List.mem_toFinset.mp hx2)
        · rw [hnot] at hx2; exact hrb k _ hg x (List.mem_toFinset.mp hx2)
    · rename_i hnot
      have hlt := hprev x hx
      have hne : x ≠ 5 + k := fun e => hnot (e ▸ hx)
      omega

theorem dropIf_insert2 (a b : Nat) (P' : Finset Nat) (hab : a ≠ b) :
    dropIf (!decide (a ∈ P')) a (dropIf (!decide (b ∈ P')) b (insert a (insert b P'))) = P' := by
  ext w; unfold dropIf
  by_cases hka : a ∈ P' <;> by_cases hkb : b ∈ P'
  · simp [hka, hkb]
  · simp [hka, hkb]
  · simp [hka, hkb]
  · simp only [hka, hkb, decide_false, Bool.not_false, ite_true, Finset.mem_erase, Finset.mem_insert]; constructor
    · rintro ⟨hwa, hwb, rfl | rfl | hw⟩; exact absurd rfl hwa; exact absurd rfl hwb; exact hw
    · intro hw; exact ⟨fun e => hka (e ▸ hw), fun e => hkb (e ▸ hw), Or.inr (Or.inr hw)⟩

theorem nat_sub8_iff {d p : Nat} (hd : d ≤ 8) (hp : p < 9) : 8 - d = p ↔ d = 8 - p := by omega
theorem nat_lt_sub8 {x d : Nat} (hx : x < 5 + (9 - (d + 1))) : x < 5 + (8 - d) := by omega
theorem union_pair_eq (s : Finset Nat) (a b : Nat) : s ∪ ([a, b] : List Nat).toFinset = insert a (insert b s) := by
  ext x; simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert]; tauto
theorem finset_image_sub5 {S : Finset Nat} {W : Nat → Nat}
    (hlt : ∀ x ∈ S, x < 5) (hW : ∀ x < 5, W x ∈ rawStock5) :
    S.image W ⊆ rawStock5.toFinset := by
  intro w hw; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
  exact List.mem_toFinset.mpr (hW x (hlt x hx))

set_option maxHeartbeats 400000 in
theorem refute_100309
    (hlb8 : LowerBin2 fm5 crootStock5 (canon fm5 target5) 0 8)
    (h1not : ∀ k S, k ≤ 8 → S ⊆ rawStock5.toFinset → ¬Live1Not5 fm5 target5 false k S) :
    ¬ (∃ C : Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 5 C ∧
      C.size ≤ 9 ∧
      (∀ x : Fin 5 → Bool, C.eval (List.ofFn x) = PEqualNP.MetaComplexity.tableFun 5 (([0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1] : List ℕ).map (fun b => b == 1)) x) ∧
      (∀ j < C.size, C.output = 5 + j ∨ ∃ i < C.size, j < i ∧ 5 + j ∈ (C.gates.getD i ⟨.and, []⟩).inputs) ∧
      (∀ g ∈ C.gates, g.op = .not → 5 ≤ g.inputs.headD 0 → (C.gates.getD (g.inputs.headD 0 - 5) ⟨.and, []⟩).op ≠ .not) ∧
      (∃ g ∈ C.gates, g.op = .not ∧ 5 ≤ g.inputs.headD 0)) := by
  rintro ⟨C, hfan, hrb, hsz, heval, hnd, _, gnot0, hgnot0_mem, hgnot0_op, hgnot0_in⟩
  have hrb' : ∀ (k : Nat) (g : Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 5 + k := by
    intro k g hget a ha
    have hk : k < C.gates.length := by
      by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget; contradiction
    have hga : PEqualNP.MetaComplexity.NestedCover.gateAt C k = g := by
      unfold PEqualNP.MetaComplexity.NestedCover.gateAt
      rw [List.getD_eq_getElem?_getD, hget]; rfl
    exact hrb k hk a (hga.symm ▸ ha)
  have hlegal : ∀ g ∈ C.gates, legal5 g := fun g hg => by
    have h := hfan g hg; exact ⟨by simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using h.1, h.2⟩
  set wall := C.gates.foldl (fun acc g => acc ++ [actionWord5 acc g]) rawStock5
  have hlen_wall : wall.length = 5 + C.gates.length := by
    change (C.gates.foldl (fun acc g => acc ++ [actionWord5 acc g]) rawStock5).length = 5 + C.gates.length
    rw [foldl_len5]; rfl
  have htab_eq : ∀ x : Fin 5 → Bool,
      PEqualNP.MetaComplexity.tableFun 5 (([0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1] : List ℕ).map (fun b => b == 1)) x =
      target5.testBit (tableIndex x) := by
    intro x
    have hr := tableIndex5_lt32 x
    unfold PEqualNP.MetaComplexity.tableFun
    generalize tableIndex x = r at hr ⊢
    revert r hr; decide
  have hW_out : wall.getD C.output 0 = target5 := by
    apply word5_eq_of_eval
    · by_cases hi : C.output < wall.length
      · exact foldl_actionWord5_masked C.gates hlegal rawStock5 (by decide) _ (getD_mem5 hi)
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi)]; exact masked_zero fm5
    · decide
    · intro x
      have hf := (foldl_actionWord5_bit C.gates hlegal rawStock5 (List.ofFn x) (tableIndex5_lt32 x)
        (by simp [rawStock5]) (rawStock5_bit x)).2 C.output
      rw [hf]
      have he := heval x; rw [htab_eq x] at he; exact he
  have hout_lt : C.output < 5 + C.gates.length := by
    by_contra hge
    have h0 : wall.getD C.output 0 = 0 := List.getD_eq_default _ _ (by omega)
    rw [h0] at hW_out; exact absurd hW_out (by decide)
  have hT_mem : target5 ∈ wall := by
    rw [← hW_out]; exact getD_mem5 (by omega)
  have hsum : binaryCost5 C.gates + notCount5 C.gates = C.gates.length := by
    unfold binaryCost5 notCount5
    induction C.gates with
    | nil => simp
    | cons g gs ih => simp only [List.filter_cons, List.length_cons]; cases isBinary5 g <;> simp <;> omega
  have hnot_pos : 1 ≤ notCount5 C.gates := by
    have : gnot0 ∈ C.gates.filter (fun g => !isBinary5 g) := List.mem_filter.mpr ⟨hgnot0_mem, by simp [isBinary5, hgnot0_op]⟩
    exact List.length_pos_of_mem this
  have hcsz : C.gates.length ≤ 9 := hsz
  have hbc_le8 : binaryCost5 C.gates ≤ 8 := by omega
  by_cases hbc_le7 : binaryCost5 C.gates ≤ 7
  · have hw0 : ∀ u ∈ rawStock5, Avail crootStock5 (canon fm5 u) := fun u hu => Or.inr (List.mem_map.mpr ⟨u, hu, rfl⟩)
    obtain ⟨vs, hlen, hbd, hall⟩ := compileBin5_aux C.gates hlegal rawStock5 crootStock5 hw0
    have hge := hlb8 vs hbd (hall target5 hT_mem) (Or.inl rfl)
    omega
  · have hbc8 : binaryCost5 C.gates = 8 := by omega
    have hnc1 : notCount5 C.gates = 1 := by omega
    have hgl9 : C.gates.length = 9 := by omega

    have hsplit_lem : ∀ gs : List Gate, (∀ g ∈ gs, legal5 g) → (gs.filter (fun g => !isBinary5 g)).length = 1 →
        ∃ pre gnot post, gs = pre ++ gnot :: post ∧ gnot.op = .not ∧
          (∀ g ∈ pre, isBinary5 g = true) ∧ (∀ g ∈ post, isBinary5 g = true) := by
      intro gs; induction gs with
      | nil => intro _ hfilt; simp at hfilt
      | cons g gs ih =>
        intro hleg hfilt
        cases hb : isBinary5 g
        · have hrest0 : (gs.filter (fun x => !isBinary5 x)).length = 0 := by
            simp only [List.filter_cons, hb, Bool.not_false, ite_true, List.length_cons] at hfilt; omega
          have hgop : g.op = .not := by
            obtain ⟨hop, _⟩ := hleg g List.mem_cons_self
            rcases hop with h | h | h <;> simp [isBinary5, h] at hb ⊢
          refine ⟨[], g, gs, rfl, hgop, by simp, fun x hx => ?_⟩
          cases hx_b : isBinary5 x; swap; rfl
          have : 0 < (gs.filter (fun y => !isBinary5 y)).length := List.length_pos_of_mem (List.mem_filter.mpr ⟨hx, by simp [hx_b]⟩)
          omega
        · have hrest1 : (gs.filter (fun x => !isBinary5 x)).length = 1 := by
            simpa [List.filter_cons, hb] using hfilt
          obtain ⟨p, gn, q, hs, hop, hp, hq⟩ := ih (fun x hx => hleg x (List.mem_cons_of_mem _ hx)) hrest1
          refine ⟨g :: p, gn, q, by simp [hs], hop, fun x hx => ?_, hq⟩
          rcases List.mem_cons.mp hx with rfl | hx; exact hb; exact hp x hx
    obtain ⟨pre, gnot, post, hsplit, hgnot_op, hpre_bin, hpost_bin⟩ := hsplit_lem C.gates hlegal hnc1

    have hgnot_eq : gnot = gnot0 := by
      rw [hsplit] at hgnot0_mem
      rcases List.mem_append.mp hgnot0_mem with h1 | h1
      · have := hpre_bin gnot0 h1; simp [isBinary5, hgnot0_op] at this
      · rcases List.mem_cons.mp h1 with rfl | h2
        · rfl
        · have := hpost_bin gnot0 h2; simp [isBinary5, hgnot0_op] at this
    have hgnot_in : 5 ≤ gnot.inputs.headD 0 := hgnot_eq ▸ hgnot0_in

    have hW_prefix : ∀ k ≤ 9, (C.gates.take k).foldl (fun acc x => acc ++ [actionWord5 acc x]) rawStock5 = wall.take (5 + k) := by
      intro k hk
      have hsp : C.gates = C.gates.take k ++ C.gates.drop k := (List.take_append_drop k C.gates).symm
      set wk := (C.gates.take k).foldl (fun acc x => acc ++ [actionWord5 acc x]) rawStock5
      have hwk_len : wk.length = 5 + k := by
        rw [foldl_len5]; simp [rawStock5, List.length_take]; omega
      apply List.ext_getElem (by rw [List.length_take]; omega)
      intro i hi1 hi2
      rw [List.getElem_take]
      have h1 : wall.getD i 0 = wk.getD i 0 := by
        change (C.gates.foldl _ rawStock5).getD i 0 = wk.getD i 0
        rw [hsp, List.foldl_append]; exact foldl_getD_prefix (C.gates.drop k) wk hi1
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem (by omega : i < wall.length)] using h1.symm
    have hbin_at : ∀ k < 9, k ≠ pre.length →
        let wk := (C.gates.take k).foldl (fun acc x => acc ++ [actionWord5 acc x]) rawStock5
        let gk := C.gates.getD k ⟨.and, []⟩
        isBinary5 gk = true ∧ ∃ a b, gk.inputs = [a, b] ∧
          wk.getD a 0 ≠ 0 ∧ wk.getD a 0 ≠ fm5 ∧ wk.getD b 0 ≠ 0 ∧ wk.getD b 0 ≠ fm5 ∧
          wk.getD a 0 ≠ wk.getD b 0 ∧ actionWord5 wk gk ≠ 0 ∧ actionWord5 wk gk ≠ fm5 ∧ actionWord5 wk gk ∉ wk := by
      intro k hk hne
      have hsp : C.gates = C.gates.take k ++ C.gates.getD k ⟨.and, []⟩ :: C.gates.drop (k + 1) := by
        have hklen : k < C.gates.length := by omega
        have := List.take_append_drop k C.gates
        rw [List.drop_eq_getElem_cons hklen] at this
        have hget : C.gates[k]'hklen = C.gates.getD k ⟨.and, []⟩ := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklen]
        rw [hget] at this; exact this.symm
      have hgbin : isBinary5 (C.gates.getD k ⟨.and, []⟩) = true := by
        have hklen : k < C.gates.length := by omega
        have hgk_eq : C.gates[k]'hklen = C.gates.getD k ⟨.and, []⟩ := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklen]
        rw [← hgk_eq]
        have hsp_len : pre.length + 1 + post.length = 9 := by
          have := congrArg List.length hsplit; simp only [List.length_append, List.length_cons] at this; omega
        by_cases hlt : k < pre.length
        · have hm : C.gates[k]'hklen ∈ pre := by
            have h1 : (pre ++ gnot :: post)[k]'(by rw [← hsplit]; exact hklen) = pre[k] := List.getElem_append_left hlt
            simpa [hsplit, h1] using List.getElem_mem hlt
          exact hpre_bin _ hm
        · have hgt : pre.length < k := by omega
          have hm : C.gates[k]'hklen ∈ post := by
            have h1 : (pre ++ gnot :: post)[k]'(by rw [← hsplit]; exact hklen) =
                (gnot :: post)[k - pre.length]'(by simp; omega) := List.getElem_append_right (by omega)
            have h2 : (gnot :: post)[k - pre.length]'(by simp; omega) =
                post[k - pre.length - 1]'(by omega) := by
              obtain ⟨m, hm⟩ : ∃ m, k - pre.length = m + 1 := ⟨k - pre.length - 1, by omega⟩
              simp [hm]
            simpa [hsplit, h1, h2] using List.getElem_mem (n := k - pre.length - 1) (by omega)
          exact hpost_bin _ hm
      exact ⟨hgbin, every_bin_strict C hfan hbc_le8 hT_mem hlb8 (C.gates.take k) (C.gates.drop (k + 1)) _ hsp hgbin⟩

    have hpre_lt : pre.length < 9 := by have := congrArg List.length hsplit; simp at this; omega
    have hpre_end : ∀ u ∈ pre.foldl (fun acc x => acc ++ [actionWord5 acc x]) rawStock5, u.testBit 0 = false ∧ u.testBit 31 = true := by
      apply foldl_mono_endpoints pre rawStock5 (by decide)
      intro p1 gx p2 hpeq
      have hk : p1.length < pre.length := by have := congrArg List.length hpeq; simp at this; omega
      have hgx_eq : C.gates.getD p1.length ⟨.and, []⟩ = gx := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : p1.length < C.gates.length)]
        simp only [Option.getD_some]
        have h1 : (pre ++ gnot :: post)[p1.length]'(by rw [← hsplit]; omega) = pre[p1.length] := List.getElem_append_left hk
        have h2 : (p1 ++ gx :: p2)[p1.length]'(by rw [← hpeq]; exact hk) = gx := by simp
        simp only [hsplit] at h1 ⊢; rw [h1]; simp [hpeq]
      have htake : C.gates.take p1.length = p1 := by
        rw [hsplit, hpeq, List.take_append_of_le_length (by simp)]
        simp
      obtain ⟨hgb, a, b, hargs, _, _, _, _, _, _, _, _⟩ := hbin_at p1.length (by omega) (by omega)
      rw [hgx_eq] at hgb hargs
      have hop : gx.op = .and ∨ gx.op = .or := by
        obtain ⟨h, _⟩ := hlegal gx (hsplit ▸ List.mem_append_left _ (hpeq ▸ List.mem_append_right _ List.mem_cons_self))
        rcases h with h | h | h; exact Or.inl h; exact Or.inr h; simp [isBinary5, h] at hgb
      have ha_lt : a < 5 + p1.length := hrb' p1.length gx (by rw [← hgx_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : p1.length < C.gates.length)]; rfl) a (by simp [hargs])
      have hb_lt : b < 5 + p1.length := hrb' p1.length gx (by rw [← hgx_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : p1.length < C.gates.length)]; rfl) b (by simp [hargs])
      have hlen_p1 : (p1.foldl (fun acc x => acc ++ [actionWord5 acc x]) rawStock5).length = 5 + p1.length := by
        simpa [rawStock5] using foldl_len5 p1 rawStock5
      exact ⟨hop, a, b, hargs, by omega, by omega⟩

    have hgnot_ne : gnot.inputs ≠ [] := by
      intro hnil; rw [hnil] at hgnot_in; simp at hgnot_in
    have hgnot_a_mem : gnot.inputs.headD 0 ∈ gnot.inputs := by
      cases hgi : gnot.inputs with
      | nil => exact absurd hgi hgnot_ne
      | cons a as => simp
    have hgnot_at : C.gates.getD pre.length ⟨.and, []⟩ = gnot := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : pre.length < C.gates.length)]
      simp only [Option.getD_some]
      have h1 : (pre ++ gnot :: post)[pre.length]'(by rw [← hsplit]; omega) = gnot := by simp
      simpa [hsplit] using h1
    have hgnot_a_lt : gnot.inputs.headD 0 < 5 + pre.length := by
      apply hrb' pre.length gnot _ _ hgnot_a_mem
      rw [← hgnot_at, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : pre.length < C.gates.length)]; rfl
    have hnonempty : ∀ (k : Nat) (g : Gate), C.gates[k]? = some g → g.op = .not → g.inputs ≠ [] := by
      intro k g hget hnot
      have hk : k < 9 := by
        by_contra hge; rw [List.getElem?_eq_none (by omega)] at hget; contradiction
      by_cases hkp : k = pre.length
      · subst hkp
        have h1 : C.gates[pre.length]? = some gnot := by
          rw [← hgnot_at, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : pre.length < C.gates.length)]; rfl
        rw [h1] at hget; cases hget; exact hgnot_ne
      · have hgbin := (hbin_at k hk hkp).1
        have hge : C.gates.getD k ⟨.and, []⟩ = g := by simp [List.getD_eq_getElem?_getD, hget]
        rw [hge] at hgbin; simp [isBinary5, hnot] at hgbin
    have hwall_gate : ∀ j < 9,
        let wj := (C.gates.take j).foldl (fun acc x => acc ++ [actionWord5 acc x]) rawStock5
        wall.getD (5 + j) 0 = actionWord5 wj (C.gates.getD j ⟨.and, []⟩) ∧
        (∀ x < 5 + j, wall.getD x 0 = wj.getD x 0 ∧ wall.getD x 0 ∈ wj) := by
      intro j hj
      have hjlen : j < C.gates.length := by omega
      set wj := (C.gates.take j).foldl (fun acc x => acc ++ [actionWord5 acc x]) rawStock5
      have hwj_len : wj.length = 5 + j := by rw [foldl_len5]; simp [rawStock5, List.length_take]; omega
      have hsp : C.gates = C.gates.take j ++ C.gates.getD j ⟨.and, []⟩ :: C.gates.drop (j + 1) := by
        have := List.take_append_drop j C.gates
        rw [List.drop_eq_getElem_cons hjlen] at this
        have hget : C.gates[j]'hjlen = C.gates.getD j ⟨.and, []⟩ := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlen]
        rw [hget] at this; exact this.symm
      constructor
      · change (C.gates.foldl _ rawStock5).getD (5 + j) 0 = _
        conv_lhs => rw [hsp, List.foldl_append, List.foldl_cons]
        rw [foldl_getD_prefix (C.gates.drop (j + 1)) (wj ++ [actionWord5 wj (C.gates.getD j ⟨.and, []⟩)]) (by simp [hwj_len])]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : wj.length ≤ 5 + j)]
        have hsub0 : 5 + j - wj.length = 0 := by omega
        rw [hsub0, List.getElem?_cons_zero]; rfl
      · intro x hx
        have heq : wall.getD x 0 = wj.getD x 0 := by
          change (C.gates.foldl _ rawStock5).getD x 0 = wj.getD x 0
          rw [hsp, List.foldl_append]
          exact foldl_getD_prefix (C.gates.getD j ⟨.and, []⟩ :: C.gates.drop (j + 1)) wj (by omega)
        exact ⟨heq, heq ▸ getD_mem5 (by omega : x < wj.length)⟩
    have hlive_ge : ∀ d < 9, pre.length ≤ 8 - d → 5 + (8 - d) ∈ idxSet5 C.gates C.output d := by
      have h := idxSet5_live_ge C.gates C.output pre.length (by simpa [PEqualNP.CircuitLowerBounds.Circuit.size] using hnd) (fun i hi hpi => by
        have hgbin := (hbin_at i (by omega) (by omega)).1
        intro hnot; rw [isBinary5, hnot] at hgbin; contradiction)
      simpa [hgl9] using h
    have hidx_lt : ∀ d ≤ 9, ∀ x ∈ idxSet5 C.gates C.output d, x < 5 + (9 - d) := by
      have h := idxSet5_lt C.gates C.output hout_lt hrb' hnonempty
      simpa [hgl9] using h
    set W : Nat → Nat := fun i => wall.getD i 0
    have hind : ∀ d ≤ 9,
        ∃ k ≤ d - (if 8 - pre.length < d then 1 else 0),
          Live1Not5 fm5 target5 (decide (d ≤ 8 - pre.length)) k ((idxSet5 C.gates C.output d).image W) := by
      intro d; induction d with
      | zero =>
        intro _
        refine ⟨0, Nat.le_refl _, ?_⟩
        have hfl : decide (0 ≤ 8 - pre.length) = true := by simp
        rw [hfl]
        have hset : (idxSet5 C.gates C.output 0).image W = {target5} := by
          simp only [idxSet5, Finset.image_singleton, W, hW_out]
        rw [hset]; exact Live1Not5.done
      | succ d ih =>
        intro hd
        obtain ⟨k, hk, hlive⟩ := ih (by omega)
        set j := 8 - d with hj_def
        have hj : j < 9 := by omega
        have hk_eq : C.gates.length - (d + 1) = j := by omega
        set prev := idxSet5 C.gates C.output d
        set next := idxSet5 C.gates C.output (d + 1)
        by_cases hjp : j = pre.length
        ·
          have hd_eq : d = 8 - pre.length := (nat_sub8_iff (by omega) hpre_lt).mp hjp
          have hfl_prev : decide (d ≤ 8 - pre.length) = true := by simp [hd_eq]
          have hfl_next : decide (d + 1 ≤ 8 - pre.length) = false := by simp; omega
          rw [hfl_prev] at hlive; rw [hfl_next]
          have hmem_j : 5 + j ∈ prev := hlive_ge d (by omega) (by omega)
          have hnext_eq : next = insert (gnot.inputs.headD 0) (prev.erase (5 + j)) := by
            change idxSet5 C.gates C.output (d + 1) = _
            unfold idxSet5; dsimp only; rw [hk_eq, if_pos hmem_j, hjp, hgnot_at]
            unfold usedInputs5; rw [hgnot_op]
            ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]; tauto
          set a := gnot.inputs.headD 0
          set wpre := pre.foldl (fun acc x => acc ++ [actionWord5 acc x]) rawStock5
          have htake_pre : C.gates.take j = pre := by
            rw [hjp, hsplit, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
          obtain ⟨hWj, hWlt⟩ := hwall_gate j hj
          rw [htake_pre, hjp] at hWj hWlt
          rw [hgnot_at] at hWj
          have hW_a : W a ∈ wpre := (hWlt a hgnot_a_lt).2
          have hWa_end : (W a).testBit 0 = false ∧ (W a).testBit 31 = true := hpre_end (W a) hW_a
          have hWj_eq : W (5 + j) = Nat.xor fm5 (W a) := by
            change wall.getD (5 + j) 0 = _
            rw [hjp, hWj]; simp only [actionWord5, hgnot_op]
            cases hgi : gnot.inputs with
            | nil => exact absurd hgi hgnot_ne
            | cons a0 as =>
              have ha0 : a = a0 := by simp [a, hgi]
              simp only [List.map_cons, List.head?_cons, Option.getD_some, ← ha0]
              change fm5 ^^^ wpre.getD a 0 = fm5 ^^^ wall.getD a 0
              rw [(hWlt a hgnot_a_lt).1]
          have hWj_bit0 : (Nat.xor fm5 (W a)).testBit 0 = true := by
            change (fm5 ^^^ W a).testBit 0 = true
            rw [Nat.testBit_xor, (by decide : fm5.testBit 0 = true), hWa_end.1]; rfl
          have hWj_bit31 : (Nat.xor fm5 (W a)).testBit 31 = false := by
            change (fm5 ^^^ W a).testBit 31 = false
            rw [Nat.testBit_xor, (by decide : fm5.testBit 31 = true), hWa_end.2]; rfl
          have hz0 : Nat.xor fm5 (W a) ≠ 0 := fun h => by rw [h] at hWj_bit0; simp at hWj_bit0
          have hzf : Nat.xor fm5 (W a) ≠ fm5 := fun h => by rw [h] at hWj_bit31; exact absurd hWj_bit31 (by decide)
          have hz_fresh : Nat.xor fm5 (W a) ∉ next.image W := by
            intro hm; obtain ⟨x, hx, hWx⟩ := Finset.mem_image.mp hm
            have hx_lt : x < 5 + pre.length := by have := hidx_lt (d + 1) (by omega) x hx; omega
            have hx_end := hpre_end (W x) (hWlt x hx_lt).2
            rw [hWx] at hx_end; rw [hWj_bit0] at hx_end; exact absurd hx_end.1 (by decide)
          have hWa_mem : W a ∈ next.image W := Finset.mem_image.mpr ⟨a, by rw [hnext_eq]; exact Finset.mem_insert_self _ _, rfl⟩
          set P' := (prev.erase (5 + j)).image W
          let keepA := decide (W a ∈ P')
          have hprev_eq : prev.image W = insert (Nat.xor fm5 (W a)) (dropIf (!keepA) (W a) (next.image W)) := by
            have h1 : prev.image W = insert (W (5 + j)) P' := by
              rw [← Finset.insert_erase hmem_j, Finset.image_insert]
            have h2 : next.image W = insert (W a) P' := by rw [hnext_eq, Finset.image_insert]
            rw [h1, hWj_eq, h2]
            congr 1; unfold dropIf
            by_cases hka : W a ∈ P'
            · simp only [keepA, decide_eq_true_eq.mpr hka, Bool.not_true, ite_false]
              exact (Finset.insert_eq_of_mem hka).symm
            · simp only [keepA, decide_eq_false_iff_not.mpr hka, Bool.not_false, ite_true]
              exact (Finset.erase_insert hka).symm
          rw [hprev_eq] at hlive
          have hk_flip : k ≤ d + 1 - (if 8 - pre.length < d + 1 then 1 else 0) := by
            have h1 : ¬(8 - pre.length < d) := by omega
            have h2 : 8 - pre.length < d + 1 := by omega
            simp only [h1, h2, ite_true, ite_false] at hk ⊢; omega
          exact ⟨k, hk_flip, Live1Not5.flip hWa_mem hz0 hzf hz_fresh keepA hlive⟩
        ·
          have hdj_ne : d ≠ 8 - pre.length := fun heq => hjp ((nat_sub8_iff (by omega) hpre_lt).mpr heq)
          have hfl_eq : decide (d + 1 ≤ 8 - pre.length) = decide (d ≤ 8 - pre.length) := by
            by_cases h1 : d ≤ 8 - pre.length
            · have h2 : d + 1 ≤ 8 - pre.length := by omega
              simp [h1, h2]
            · have h2 : ¬(d + 1 ≤ 8 - pre.length) := by omega
              simp [h1, h2]
          rw [hfl_eq]
          have hk_step : k + 1 ≤ d + 1 - (if 8 - pre.length < d + 1 then 1 else 0) := by
            by_cases hlt : 8 - pre.length < d
            · have hlt1 : 8 - pre.length < d + 1 := by omega
              simp only [hlt, hlt1, ite_true] at hk ⊢; omega
            · have hlt1 : ¬(8 - pre.length < d + 1) := by omega
              simp only [hlt, hlt1, ite_false] at hk ⊢; omega
          by_cases hmem_j : 5 + j ∈ prev
          ·
            obtain ⟨hgbin, a, b, hargs, ha0, haf, hb0, hbf, hab, hz0, hzf, hfresh⟩ := hbin_at j hj hjp
            obtain ⟨hWj, hWlt⟩ := hwall_gate j hj
            set wj := (C.gates.take j).foldl (fun acc x => acc ++ [actionWord5 acc x]) rawStock5
            set gj := C.gates.getD j ⟨.and, []⟩
            have hgj_get : C.gates[j]? = some gj := by
              have hjlen : j < C.gates.length := by omega
              simp [gj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlen]
            have ha_lt : a < 5 + j := hrb' j gj hgj_get a (by simp [hargs])
            have hb_lt : b < 5 + j := hrb' j gj hgj_get b (by simp [hargs])
            have hWa_eq : W a = wj.getD a 0 := (hWlt a ha_lt).1
            have hWb_eq : W b = wj.getD b 0 := (hWlt b hb_lt).1
            have hgj_op : gj.op = .and ∨ gj.op = .or := by
              obtain ⟨hop, _⟩ := hlegal gj (List.mem_of_getElem? hgj_get)
              rcases hop with h | h | h; exact Or.inl h; exact Or.inr h; simp [isBinary5, h] at hgbin
            let op0 : Nat := match gj.op with | .and => 0 | _ => 1
            have hop0 : op0 < 2 := by rcases hgj_op with h | h <;> simp [op0, h]
            have hWj_mono : W (5 + j) = monoOp op0 (W a) (W b) := by
              change wall.getD (5 + j) 0 = _
              rw [hWj, hWa_eq, hWb_eq]
              have hmb : Masked fm5 (wj.getD b 0) :=
                foldl_actionWord5_masked (C.gates.take j) (fun x hx => hlegal x (List.mem_of_mem_take hx)) rawStock5 (by decide) _ (by
                  rw [← hWb_eq]; exact (hWlt b hb_lt).2)
              rcases hgj_op with h | h
              · simp only [op0, h, actionWord5, hargs, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, monoOp]
                unfold Masked at hmb; rw [hmb]; rfl
              · simp only [op0, h, actionWord5, hargs, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.or_zero, monoOp]; rfl
            have hnext_eq : next = insert a (insert b (prev.erase (5 + j))) := by
              change idxSet5 C.gates C.output (d + 1) = _
              unfold idxSet5; dsimp only; rw [hk_eq, if_pos hmem_j]
              unfold usedInputs5
              rcases hgj_op with h | h <;> (rw [h, hargs]; exact union_pair_eq _ a b)
            have hWa_mem : W a ∈ next.image W := Finset.mem_image.mpr ⟨a, by rw [hnext_eq]; simp, rfl⟩
            have hWb_mem : W b ∈ next.image W := Finset.mem_image.mpr ⟨b, by rw [hnext_eq]; simp, rfl⟩
            have hz_fresh : monoOp op0 (W a) (W b) ∉ next.image W := by
              intro hm; obtain ⟨x, hx, hWx⟩ := Finset.mem_image.mp hm
              have hx_lt : x < 5 + j := nat_lt_sub8 (hidx_lt (d + 1) (by omega) x hx)
              have hmem_wj : W x ∈ wj := (hWlt x hx_lt).2
              rw [hWx, ← hWj_mono] at hmem_wj
              exact hfresh (by rw [← hWj]; exact hmem_wj)
            set P' := (prev.erase (5 + j)).image W
            let keepA := decide (W a ∈ P')
            let keepB := decide (W b ∈ P')
            have hprev_eq : prev.image W = insert (monoOp op0 (W a) (W b)) (dropIf (!keepA) (W a) (dropIf (!keepB) (W b) (next.image W))) := by
              have h1 : prev.image W = insert (W (5 + j)) P' := by
                rw [← Finset.insert_erase hmem_j, Finset.image_insert]
              have h2 : next.image W = insert (W a) (insert (W b) P') := by
                rw [hnext_eq, Finset.image_insert, Finset.image_insert]
              rw [h1, hWj_mono, h2]
              congr 1; exact (dropIf_insert2 (W a) (W b) P' (by rwa [hWa_eq, hWb_eq])).symm
            rw [hprev_eq] at hlive
            refine ⟨k + 1, hk_step, Live1Not5.step hWa_mem hWb_mem (by rwa [hWa_eq, hWb_eq])
              (by rwa [hWa_eq]) (by rwa [hWa_eq]) (by rwa [hWb_eq]) (by rwa [hWb_eq]) hop0
              (by rw [← hWj_mono]; change wall.getD (5 + j) 0 ≠ 0; rwa [hWj])
              (by rw [← hWj_mono]; change wall.getD (5 + j) 0 ≠ fm5; rwa [hWj])
              hz_fresh keepA keepB hlive⟩
          ·
            have hnext_eq : next = prev := by
              change idxSet5 C.gates C.output (d + 1) = prev
              unfold idxSet5; dsimp only; rw [hk_eq, if_neg hmem_j]
            rw [hnext_eq]
            exact ⟨k, Nat.le_trans (Nat.le_succ k) hk_step, hlive⟩
    have hfin : ∀ n : Nat, n = 9 → False := by
      intro n hn
      obtain ⟨k, hk, hlive⟩ := hind n (by omega)
      have hfl9 : decide (n ≤ 8 - pre.length) = false := by simp; omega
      have hk8 : k ≤ 8 := by
        have : 8 - pre.length < n := by omega
        simp only [this, ite_true] at hk; omega
      rw [hfl9] at hlive
      have hsub9 : (idxSet5 C.gates C.output n).image W ⊆ rawStock5.toFinset :=
        finset_image_sub5 (S := idxSet5 C.gates C.output n)
          (fun x hx => Nat.lt_of_lt_of_eq (hidx_lt n (by omega) x hx) (by omega))
          (fun x hx => by
            have hWx : W x = rawStock5.getD x 0 := foldl_getD_prefix C.gates rawStock5 (by simp [rawStock5]; exact hx)
            rw [hWx]; exact getD_mem5 (by simp [rawStock5]; exact hx))
      exact h1not k _ hk8 hsub9 hlive
    exact hfin 9 rfl

def boundOK1N5 (fullMask T : Nat) (b : Bound2) : Bool :=
  Nat.beq (fullMask &&& b.1) b.1 &&
  (Nat.beq b.2.2.2.1 0 || Nat.beq (canon b.1 (canon fullMask T)) b.2.2.2.1) &&
  (Nat.beq b.2.2.2.2 0 || Nat.beq (canon b.1 0) b.2.2.2.2) &&
  !Nat.beq b.2.2.2.1 0 && Nat.beq b.2.2.2.2 0

theorem submask1N5_all {fullMask T : Nat} {bs : List Bound2}
    (h : bs.all (boundOK1N5 fullMask T) = true) :
    ∀ b ∈ bs, fullMask &&& b.1 = b.1 ∧ BoundMatch (canon fullMask T) 0 b ∧ b.2.2.2.1 ≠ 0 ∧ b.2.2.2.2 = 0 := by
  intro b hb
  have h1 := List.all_eq_true.mp h b hb
  unfold boundOK1N5 at h1
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at h1
  exact ⟨h1.1.1.1.1, ⟨h1.1.1.1.2, h1.1.1.2⟩, ne_of_beq_false h1.1.2, h1.2⟩

theorem mk1N5 {fullMask T f c : Nat} {s : List Nat} {d : List Bound2} {fr : Nat → Nat × Nat} {lk : Nat → Nat → Option Nat}
    (h1 : Masked fullMask T) (h2 : s.Nodup)
    (hk : KnownBin2 d) (hs : d.all (boundOK1N5 fullMask T) = true)
    (hr : dagCheckRoots1N5 fullMask T (canon fullMask T) d (dagRef1N5 c (dagTrace1N5 fullMask s f fr) lk 0) s f = true)
    (hn : ∀ i, 0 ≤ i → i < c → dagCheckNode1N5 fullMask T (canon fullMask T) d c (dagTrace1N5 fullMask s f fr) lk i = true) :
    ∀ k S, k ≤ f → S ⊆ s.toFinset → ¬Live1Not5 fullMask T false k S :=
  lowerDag1N5 h1 h2 hk (submask1N5_all hs) hr hn

def p0:Nat:=0x1dd0360c4f408858d901918283c409874a4e149b41327c6064ba116422a9c5508a0c9341248240f88170f421c6235086270c42185c2908519094212642138421083e106418cc29985230866108c209800f
def p1:Nat:=0x8e11c2384708e11c2384708e11c230c608c114620c408630c210c1182104200bf17c2f81e8bd0782ec5d0b91720e05c03715f09e0fc1781f01e00b001
def p2:Nat:=0xaa40aa40ab40a418a1409930a1409530a3409c2c994095309a409630903c8c4c81417531892969216041503184294021834172327d3e69325c41382178192411774272426d4e69424c31342164191c1163415e4149323122583e4032542e242253424e3149422d22444e40423c2e1c223a42363231422d32284e2442203e1c321a33153311230c3308230413000f
def p3:Nat:=0x4ec0427524132018988084c2082600512f828974104b84825b0512c038958184aa48252251248388f82047c0823d4611e9208e016470092380391c0148dc1e46e0d2370391b8148d81e46c0d2360591b0248d406c6a0c23400b1a2388d00c46603633261190018c89c4640a231091188388c004c608c22e00316a388b00c4568e22b031088488441c406081fa090fd0387b0103b00e1d5070e9050748103a2d01d1260e801c7400a39e0f1cf068e700d739a039c4c1cd002e69387300e398051cb058e582472805b9401dca006e512e728933940b9ca04ce4809725a4390005c8690e4128720243900e1c7070e38186bc1c33c50197070c584862c1c3160618a0b0c50486281c314061850b0b71285b4182d04a167080ae948570202a807154028a985254c282a60b153048a900954400aa20e14f090a601c52c0a2941414a070a481c5240a29013148088a381151ca028c00544078a18504f00e2780513b0a49d8504ec162760913a0129c8014e4242700e134038998144c82826412131038988144c0262601112f022979404b800a5a1012b09894150484942400e11f0908f0584782423c0e1152808781143808a181810c04085c5042ca02120e9090708481c4240a210131080888381141e2820e501060028314841005a0800d0405c8202640c03a0600d034708181e40c0b1fe03cff0167f8033fd1a1fe0d0fe0507f0183f4281f60f0fa0a07c0403d8261ea044f5280751483a40c1c20f0df0906f04836c241b60e0da0a06c811364a01b0034d50226a011348301a3140d12806801833c1c198060cb070648303200698e044ac2b0558382ac0c1540e0a9090548382a02014e160a709053011298a014a024a001a4f80d2743413a1209d0704e8182702d1380f09c0384d05026428130054970224bc502580992c03c960164b0072580192c508950904a0602502012714093280490182442411c0608c090458402280691204488070438482180890c5007b0383c81c1cc160e4070702883804c1bc1e0d60b06a0783501c1a0aa0d017067098331501942e0ca130640983203c188260c20f0610382f95417c2e0bc1305e0382e81c170310b81805c0a42e05016c038b600c5b03c2d816168180b2050580782b81315c088ae024570062b00f158018ac0f85606c2a813154088aa02c550062a01c14c310a6180530a429850148038a400c5203c290161440a0a01004f0b8270131380889c0344e0062680f1340189a0f84d06c26013130078980344c0062585c12c0e0941904a038250141242b09207849038248161200a08e050460c82305c1182a08c148460a02304c1182108c10046078230321181808a054450222201511008889580442a02181510c00886560420a02000f100018800f84006c1f8030fd1c07e5003e01e1f00d0f80187c9203802a1c0010dc0986e044370161ba3a0d80986c03c3601a1b34c0d92606a170350781a81c0d0320680f034068198560cc1f0660f03306c190340c432062170310a8188520c42806213031084188400c40e06019030068178150bc0885c0542e012172580b92405a0542d02216d600b4a80580542c012163580ac0a8560442b01a150170a80985403c2a016150030a91a054110280a0140300a01004c03c2601a1300b0980484a02c240b81204c0900e046190230981184408c21046100230781183208c18046070220c81105c0882a0421582109c1084c084230401501f0c80f8540780883c0341e6900f2480740883a0341c02a0e00d072b00385401b02e0d81306c0883603c1b0160d80306e290365101b2800d011068068351601902a0c80d0640483005c180260c00f0600583000c184640c04405c0a82e034176b00ba480542802a100150400981304c0882603c1301a0900f0442602211011078088340440e022050100b8080540401e0200d8100680801c0400b0200500f0b80785403c2601e1180f0880781c03c0b01e0500e0b8070560382a01c1300e08c070440381e01c0d80e068068150340181a5400c01a0600b030018188e80c4700603a02c0a81600c0b2a0050130280481400c0a498052480281501205c09026048110240781202c0900604c56024270121180801204003021a4010960080540381501c0180c04c0601e03001019a700c13006078028170140980a0440501e0280b0140180b158054ac02a4e0152300a8f8054740200f01000808160040780203800c0b80604c0301e0180d00c0580600c038ac01b5600da7006d300368c01a4e00d2600613802026010010082c00413002090008130040780202c0100600b4e005a30029380148c00a3e0051b0021380108c0083e0041b0020b80104c0001f
def p4:Nat:=0x870087008700870086e186c186c086c086a1868186808680866186418621860185e185c185a185a085a085a085a085a085a085a085a085a085a085a085a0858185618541850284e184c184a1848184428421840183e183c183a1838183428321830182e182e082e082e082e082e082e082e082e082c182a18281826182418221820181e181c18182814280e3808380618041802180017f847f047e847e237dc37d637d037ca37c437c217bc37b637b227ae27ae07ae07ae07ae07ae07ae07ae07ae07ae07ae07ae07ae07ae07ae07ae07ae07ae07ae07ae07ae07ae07ae07ae07ae07ae07aa27aa07aa07aa07aa07aa07aa07aa07aa07aa07aa07aa07a817a807a617a607a607a607a607a607a607a607a607a227a207a207a207a207a207a207a207a207a207a207a207a017a0079e179e079e079e079e079e079e079e079e079e079e079c179a179817961794179217920790178a378627841782177e277a27762770376a3764375e3754574e374837423730972a3720571c271c071c071c071c071c071c071c071c071c071c071c071c071c071c071c071c071c071c071a171a071a071a071a071817161714171407140714071407140714071407140714071407140714071407140712171207120710171007100710070e170c170a17081704270026fc26fc06fc06fc06fc06fc06f636ee46ee06ee06ee06ee06ec16ec06ec06ec06ec06ec06ec06ec06ec06ec06ec06ec06ec06ec06ec06ec06ec06ec06ec06ec06ec06e826e426de36da26d626d226cc36c826c236be26ba26ba06ba06ba06b436ae36aa26a626a2269a46962692268e268e068e068e068c168a1686267e467c167826780674267216720670166e166a26662662265e265c165c065a16581658065806580658065616541650264846461642263e263e063c163c063a163816342630262c262826261624162406221622062206201620061846104610060e16083606160035fa35f435f215f015f005ee15ee05ec15e825e805e615e225e205e205dc35d635d035ca35c435bc45b635b605aa65a24598558e558a2580557655741574057215685564256215620560155e155e055c155c055a1556255605560556055605541550254a354a054815423540153a353a053a053a053a053815380538053615360534152e352e052e0528352615222520151c25163512250e250a25062502250014fe14fe04fe04fa24f624f604f414f214f014f004f004f004f004f004f004f004f004f004f004f004f004f004f004f004ee14ee04ee04ec14ec04ea14e624e034e004de14d834d614d034ce14c834c614c034bc24ba14ba04ba04b624b034ac24a824a6149a6492448e248a24862482247e2472646e246a24662464146214620462045e245e045a24581456145414521450144c244c044c044c044c044c044c044c044c044c044a144814461444143e343e043e043c143a1434342c442a1426241e441e041c141a1414340c440a140623fe43fc13f443e673e223dc33d443d023ca33c243c013b653ae43aa23a4339c43906388437e537c1372536a436433602358434c6344433a5330531e93107308430042e2f2de22d262c662c412be32b262ac32a442a402a402a212a0129e1294528a528052765268725a7254323eb2364232222a422052184210420081fc21f631f601ee41ec11e251ccb1be71b071aa31a2419a4196218c517a9172416a415a8152414e214831480140413e112c9110e0f4e0d120ca30bc70b630a87089007e507a206e6052e048502ce022500300001
def p5:Nat:=0xa080c5040428203141010a080c504042812413d8209ec184f44827a241400189f8904fe0427e0413e8189f4144f80a27a0413d8209e8904f2062790513c2389e11c4f00e2760213b8309d8904ea0a2752513a8189d4944e80e27249138a389c11c4da9026c48133940999204bc9025d26138820974984e00825c481398409c8104e28c25b261381209a5a44d0d2265691323489bc164dc0926d039360149ac1e4d40d2690393401499c1e4cc0d26505932024980904c40c26301b3023897c0c4c20165d2612d82097806cb64e25a0512e00195da44b2122580712b230950084ae026556912a1289481c4aa0065447129838944144a48e253031292389440c4a01224f071128389381049a1224c0711383892c104440621e0312434091d1848c8c2454611482a911ac4524e22807121b589281c484962416b1203589241c47e922460611f2489141847ad62480a123820919a0478922452611ba409100e486052354812103c9041a47ed02322811f1308f010480036314811e1388f400c6cd223b0391d0148d5a44720b2380491a12e8cc934640ba3104d1781e8b40b46e02e3600f1a8038bda44580423001316b488b0944561222a071170018a41c450062274911383888c1c43e0e22628112a388941c448122200911094089228440502238a10f94088a2843c50224091118388880c442162200910f8388780c43a1617f0410e010674a636e1321c2510d8485fc0c2fe1021b060ceb4c799263180821a020ce84a6d81d3400a99d278cf83c868944321618c030c60508642033a929e5474f224a78d1d36a0e9e4698f124c6781531610218060ce83a6701533a929b6474f0c58860a442e1618b030c585085c2033a129b4074ceb4c68126428d82134a10b01c8540a42814a130a10902c844124200260e0710780182da441a122094910601c82c0a414142090710401c81c0a40c132050890194081008c0400601079000507f5b03f8941ff038ff0147f4293f8141fb058fd0247e404bee121f8002fa3587d81c3e4921f5038fa0147cc283e4121f1038f80147bc263dc111ec280f68117ac00bd4101e9098f4150761a0320161a6090bd03875da033a161e5090f303879c08382151a8098be03c79c9433a161b6090f30386742c3ca121a0070f205878c243c40e1d6460eab406740e3c250178274db01c784a03484e9a0038ea3405ec2434e0e1e0ac0efa506400c3a68c1dc080f0011749183b6101df022d12585d92431a061d1680ef06062c283ba081dc8a0e823076ca039ed61c6274ed03a7641c3b0071d7028e73587109d3ac131d5088e9c507352c3a4501d0060ea011731ac3a0521c2270e183874400b9cd21ca4a0e493073417398099cf016e70037251c390079c702ce580772801b8ad61c46b0e1a347081a38c03dc5016e200370414380061bf0a0df03c6f428378101bb098dc9406e808b6a121914b0d2a486742c368121b7030dc0306cd2a34e93175054dc1486742c36c121b7030ce83c6d81e36a121a4690ce8586d02435cd61b3090d90386c42835e501b0022d700d5d024350061adac0d62506441c354901ad022d4a406b008b471618e070d586063028355141a9280d401869c1c344541a6030d1b406941c3480c1a301ad1011674263401319e070c93485e52433a1219c070cf81868420334d517b474ba03a684ac33a121a0070cf8186781c2f0d619d090ce03866c2032cd219a0b0cc84865ca033004596012ba8385f00c32b581944a0c90485f9a032a0357d680ca00d61d28315581894a0c9868648243220e190030c785a6042631c0f18d038c32505fc2830a9418c0a0c1a5062c283105418a02ac445062408b0450987026c300f61405b0801d83006bbb58604243001817f080bf4505f4a02f80617b090bb1505e80c2eed0179090bc0405dc06aec04575070ba0485c8a02e6044bd05cb881c3c4272e00712769c7804e2ec1f1744f8b505c5a24a5b4922de0b0e829c5993a5a4262dc070b207cb69445b02626ed591f69cae84c5ac1e1ce538e207c70a5a59c922d40b0e02945513e5a41e2d0070df09cb39545982e29d1591e69cb284c5641e2c854155ad49ec6a58c2e2c4131548b49e35a475a71bc538a927cb084c5801e26a9591847c8bc5a570a22be131166945413e5781e2ba0714d8ac8aa4e4522e2b85515b0b889b4c374a72b413159038ac01c549302ae189560c0aa852550282a20795002ca98075480194e4f94f060a5348508a529c05149694a3b48504a529a0f0a50945202a53009a960454a012a48035181f28a0d94801ea38032952528804d43022a100b50401a800713a4c09f8624f83027a1493c0a09c81e4e00b27601d3a006993584b09d26e050d929c9b0404c5ae25ed61292749a85c360251ae0e934026998114c806a6200d2e07c968364c007a5e00cd8698960134ac07a54035290064e95a330a511c4e9280b89381c44ab2210d010f2b48615232ca511a4e9260c89281c4900a1fa558cf29c4893e48c2b2440792103890016268ad19a5288c2748f814264ad1925288f2748f01441da0130568c82944513a474322381711b0a88d05246428230131170848b0404541e2280c9130608901544408a1d5810646086950428202200550f02282b40428ac18c520882708601542c00a12141078b0823683fc9d2069210607c828363f81521003d0700681a38408a020800cfe4908080f400069fe00cf72987c95c3f1a71e8160f8090798383f40a9f8004f44947c23a3ec099f4044f90167a34c3cd261ee04cf601e7a80d275ad198d28f20b87883c3c00e1b9590d56b469352329a51de190ee07876834369ab19cd388727c760563ac1f1d40f0e906c4d35a335a51d00d0996b464b4a39c321cc170e50a87205238c281c4130e10847004037c0e130d68c86946f0643741a1b8054db0226c25835d241b4054d90126a560341201a6540d602a6a811341ac18ed20d202a688092162c19e054ce0226680d31d1a18c110840546601732c0999403cc901664003300a617e520c50a06203030c1018403cc101a6000b2fc0497c02c9d8b84735c2f42e178130bb0384d45c231ae174190b90985c0442dc2116c100b50785a0322cc18164070a38c85045c2522a116d70b10c85805c2bc2a14d1589069c4314e2b82b15a138ac098558462662e11ed70aa0a84c45c229ae152190a80a852b482912414e044a601a518112880693f580926804f1502840a940034978a44b144254a013a05c9c0264d8112680793202c98006494582252c1280449301a42b582440a9200348f01244a32220221080e88e02e468132300791602c8a00642b582112410e0548601a3f15c1f4ac1061408208040820200098fe0447e01e3e80d1f007894d383429c1193e1ec260f4110790783c0341dc0e0ec050506ac23b4e0e8ab0625382227c0a9361d42e0e815073078390361c41a0e00706f02c370141622b08cd38392ac1814e0a0a303e4f86d0b8360541ac260d4118690883401c19c0b0cc0505b8bc2bc56149af09cd584569c203460ecaf05e5381e27c3285c1902b0c61506209830846180220be0f05e06c2e834168a80b80545b0062b23a1551c0a80e81d05c2c80d160058ae00c512a0298151480189a9304c4901684e12c150a004c4f012270031122b07e8c0370ac2184e068250841182a07c1483a0601702e0a84a02e248131200888e03c46016228030fda407c9603d05420809100018780543b0061bb4e0d82606a0f03a0261c80f0e00085d1582d4ac1624e069250569182a47c14a3a0581706805c33026190110c40786002c2f006130580941e0480e02801e138010762b038d581b69c0d34c065a3030938174980b04e08c0b84404c2101e1000d07c0583c00c130b00904c0442402a04c140020634e02da30149380948c0423e01d1b00c1380508c0203e00c1b0040b80104c0801303c0781c02c0d0060001f
def e108s:List Nat:=[0x4444,0xc0c,0xcc]
def e108B:Bound2:=(0xcccc,e108s,4,0x44c,0)
def e108d:List Bound2:=[]
def e108f:Nat→Nat×Nat:=unpackForestF 0x7 1 3
def e108l:Nat→Nat→Option Nat:=unpackLinksF 0x9 0x7 2 1 3 1 2
def e108C:Nat→Bool:=dagCheckNode2F 0xcccc 0x44c 0 e108d 1 (dagTrace2F 0xcccc e108s 3 e108f) e108l
set_option maxHeartbeats 0 in
theorem b_e108:treeBlockF 0 1 e108C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem e108:LowerBin2 0xcccc e108s 0x44c 0 4:=
  lowerDag2F (count := 1) (bounds := e108d) (forest := e108f) (links := e108l) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (submask_all (by decide +kernel))
    (by decide +kernel) (fun _ a b => treeBlockF_at b_e108 a b)
def e96s:List Nat:=[0x440044,0xc000c,0xcc]
def e96B:Bound2:=(0xcc00cc,e96s,4,0x4004c,0)
def e96d:List Bound2:=[]
def e96f:Nat→Nat×Nat:=unpackForestF 0x7 1 3
def e96l:Nat→Nat→Option Nat:=unpackLinksF 0x9 0x7 2 1 3 1 2
def e96C:Nat→Bool:=dagCheckNode2F 0xcc00cc 0x4004c 0 e96d 1 (dagTrace2F 0xcc00cc e96s 3 e96f) e96l
set_option maxHeartbeats 0 in
theorem b_e96:treeBlockF 0 1 e96C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem e96:LowerBin2 0xcc00cc e96s 0x4004c 0 4:=
  lowerDag2F (count := 1) (bounds := e96d) (forest := e96f) (links := e96l) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (submask_all (by decide +kernel))
    (by decide +kernel) (fun _ a b => treeBlockF_at b_e96 a b)
def e89s:List Nat:=[0x4040404,0xc000c,0xc0c]
def e89B:Bound2:=(0xc0c0c0c,e89s,4,0x4040c,0)
def e89d:List Bound2:=[]
def e89f:Nat→Nat×Nat:=unpackForestF 0x7 1 3
def e89l:Nat→Nat→Option Nat:=unpackLinksF 0x9 0x7 2 1 3 1 2
def e89C:Nat→Bool:=dagCheckNode2F 0xc0c0c0c 0x4040c 0 e89d 1 (dagTrace2F 0xc0c0c0c e89s 3 e89f) e89l
set_option maxHeartbeats 0 in
theorem b_e89:treeBlockF 0 1 e89C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem e89:LowerBin2 0xc0c0c0c e89s 0x4040c 0 4:=
  lowerDag2F (count := 1) (bounds := e89d) (forest := e89f) (links := e89l) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (submask_all (by decide +kernel))
    (by decide +kernel) (fun _ a b => treeBlockF_at b_e89 a b)
def e82s:List Nat:=[0x4040404,0x440044,0x4444]
def e82B:Bound2:=(0x44444444,e82s,4,0x40444,0)
def e82d:List Bound2:=[]
def e82f:Nat→Nat×Nat:=unpackForestF 0x7 1 3
def e82l:Nat→Nat→Option Nat:=unpackLinksF 0x9 0x7 2 1 3 1 2
def e82C:Nat→Bool:=dagCheckNode2F 0x44444444 0x40444 0 e82d 1 (dagTrace2F 0x44444444 e82s 3 e82f) e82l
set_option maxHeartbeats 0 in
theorem b_e82:treeBlockF 0 1 e82C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem e82:LowerBin2 0x44444444 e82s 0x40444 0 4:=
  lowerDag2F (count := 1) (bounds := e82d) (forest := e82f) (links := e82l) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (submask_all (by decide +kernel))
    (by decide +kernel) (fun _ a b => treeBlockF_at b_e82 a b)
def e120s:List Nat:=[0x44444444,0xc0c0c0c,0xcc00cc,0xcccc]
def e120B:Bound2:=(0xcccccccc,e120s,7,0x4044c,0)
def e120d:List Bound2:=[e108B,e96B,e89B,e82B]
def e120f:Nat→Nat×Nat:=unpackForestF p0 5 10
def e120l:Nat→Nat→Option Nat:=unpackLinksF p1 p2 11 4 10 6 5
def e120C:Nat→Bool:=dagCheckNode2F 0xcccccccc 0x4044c 0 e120d 43 (dagTrace2F 0xcccccccc e120s 6 e120f) e120l
set_option maxHeartbeats 0 in
theorem b_e120:treeBlockF 0 43 e120C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem e120:LowerBin2 0xcccccccc e120s 0x4044c 0 7:=
  lowerDag2F (count := 43) (bounds := e120d) (forest := e120f) (links := e120l) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e108 (knownBin2_cons e96 (knownBin2_cons e89 (knownBin2_cons e82 knownBin2_nil)))) (submask_all (by decide +kernel))
    (by decide +kernel) (fun _ a b => treeBlockF_at b_e120 a b)
def e128s:List Nat:=[0x55555555,0x33333333,0xf0f0f0f,0xff00ff,0xffff]
def e128B:Bound2:=(0xffffffff,e128s,8,0x1117155f,0)
def e128d:List Bound2:=[e120B]
def e128f:Nat→Nat×Nat:=unpackForestF 0 1 1
def e128l:Nat→Nat→Option Nat:=unpackLinksF 0 0 1 1 1 1 1
def e128C:Nat→Bool:=dagCheckNode2F 0xffffffff 0x1117155f 0 e128d 0 (dagTrace2F 0xffffffff e128s 7 e128f) e128l
set_option maxHeartbeats 0 in
theorem e128:LowerBin2 0xffffffff e128s 0x1117155f 0 8:=
  lowerDag2F (count := 0) (bounds := e128d) (forest := e128f) (links := e128l) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e120 knownBin2_nil) (submask_all (by decide +kernel))
    (by decide +kernel) (fun _ _ h => absurd h (Nat.not_lt_zero _))
def e115s:List Nat:=[0x550000,0x330000,0xf0000]
def e115B:Bound2:=(0xff0000,e115s,4,0x170000,0)
def e115d:List Bound2:=[]
def e115f:Nat→Nat×Nat:=unpackForestF 0x7 1 3
def e115l:Nat→Nat→Option Nat:=unpackLinksF 0x9 0x7 2 1 3 1 2
def e115C:Nat→Bool:=dagCheckNode2F 0xff0000 0x170000 0 e115d 1 (dagTrace2F 0xff0000 e115s 3 e115f) e115l
set_option maxHeartbeats 0 in
theorem b_e115:treeBlockF 0 1 e115C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem e115:LowerBin2 0xff0000 e115s 0x170000 0 4:=
  lowerDag2F (count := 1) (bounds := e115d) (forest := e115f) (links := e115l) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (submask_all (by decide +kernel))
    (by decide +kernel) (fun _ a b => treeBlockF_at b_e115 a b)
def e125s:List Nat:=[0x550055,0x330033,0xf000f,0xff]
def e125B:Bound2:=(0xff00ff,e125s,5,0x17005f,0)
def e125d:List Bound2:=[e115B]
def e125f:Nat→Nat×Nat:=unpackForestF 0 1 1
def e125l:Nat→Nat→Option Nat:=unpackLinksF 0 0 1 1 1 1 1
def e125C:Nat→Bool:=dagCheckNode2F 0xff00ff 0x17005f 0 e125d 0 (dagTrace2F 0xff00ff e125s 4 e125f) e125l
set_option maxHeartbeats 0 in
theorem e125:LowerBin2 0xff00ff e125s 0x17005f 0 5:=
  lowerDag2F (count := 0) (bounds := e125d) (forest := e125f) (links := e125l) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e115 knownBin2_nil) (submask_all (by decide +kernel))
    (by decide +kernel) (fun _ _ h => absurd h (Nat.not_lt_zero _))
def e127s:List Nat:=[0x5555,0x3333,0xf0f,0xff]
def e127B:Bound2:=(0xffff,e127s,5,0x155f,0)
def e127d:List Bound2:=[e108B]
def e127f:Nat→Nat×Nat:=unpackForestF 0 1 1
def e127l:Nat→Nat→Option Nat:=unpackLinksF 0 0 1 1 1 1 1
def e127C:Nat→Bool:=dagCheckNode2F 0xffff 0x155f 0 e127d 0 (dagTrace2F 0xffff e127s 4 e127f) e127l
set_option maxHeartbeats 0 in
theorem e127:LowerBin2 0xffff e127s 0x155f 0 5:=
  lowerDag2F (count := 0) (bounds := e127d) (forest := e127f) (links := e127l) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e108 knownBin2_nil) (submask_all (by decide +kernel))
    (by decide +kernel) (fun _ _ h => absurd h (Nat.not_lt_zero _))
def e111s:List Nat:=[0x5050000,0x3030000,0xf0000]
def e111B:Bound2:=(0xf0f0000,e111s,4,0x1070000,0)
def e111d:List Bound2:=[]
def e111f:Nat→Nat×Nat:=unpackForestF 0x7 1 3
def e111l:Nat→Nat→Option Nat:=unpackLinksF 0x9 0x7 2 1 3 1 2
def e111C:Nat→Bool:=dagCheckNode2F 0xf0f0000 0x1070000 0 e111d 1 (dagTrace2F 0xf0f0000 e111s 3 e111f) e111l
set_option maxHeartbeats 0 in
theorem b_e111:treeBlockF 0 1 e111C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem e111:LowerBin2 0xf0f0000 e111s 0x1070000 0 4:=
  lowerDag2F (count := 1) (bounds := e111d) (forest := e111f) (links := e111l) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (submask_all (by decide +kernel))
    (by decide +kernel) (fun _ a b => treeBlockF_at b_e111 a b)
def e123s:List Nat:=[0x5050505,0x3030303,0xf000f,0xf0f]
def e123B:Bound2:=(0xf0f0f0f,e123s,5,0x107050f,0)
def e123d:List Bound2:=[e111B]
def e123f:Nat→Nat×Nat:=unpackForestF 0 1 1
def e123l:Nat→Nat→Option Nat:=unpackLinksF 0 0 1 1 1 1 1
def e123C:Nat→Bool:=dagCheckNode2F 0xf0f0f0f 0x107050f 0 e123d 0 (dagTrace2F 0xf0f0f0f e123s 4 e123f) e123l
set_option maxHeartbeats 0 in
theorem e123:LowerBin2 0xf0f0f0f e123s 0x107050f 0 5:=
  lowerDag2F (count := 0) (bounds := e123d) (forest := e123f) (links := e123l) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e111 knownBin2_nil) (submask_all (by decide +kernel))
    (by decide +kernel) (fun _ _ h => absurd h (Nat.not_lt_zero _))
def e126s:List Nat:=[0x55550000,0x33330000,0xf0f0000,0xff0000]
def e126B:Bound2:=(0xffff0000,e126s,5,0x11170000,0)
def e126d:List Bound2:=[e115B]
def e126f:Nat→Nat×Nat:=unpackForestF 0 1 1
def e126l:Nat→Nat→Option Nat:=unpackLinksF 0 0 1 1 1 1 1
def e126C:Nat→Bool:=dagCheckNode2F 0xffff0000 0x11170000 0 e126d 0 (dagTrace2F 0xffff0000 e126s 4 e126f) e126l
set_option maxHeartbeats 0 in
theorem e126:LowerBin2 0xffff0000 e126s 0x11170000 0 5:=
  lowerDag2F (count := 0) (bounds := e126d) (forest := e126f) (links := e126l) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e115 knownBin2_nil) (submask_all (by decide +kernel))
    (by decide +kernel) (fun _ _ h => absurd h (Nat.not_lt_zero _))
def e119s:List Nat:=[0x11111111,0x5050505,0x550055,0x5555]
def e119B:Bound2:=(0x55555555,e119s,5,0x11151555,0)
def e119d:List Bound2:=[e82B]
def e119f:Nat→Nat×Nat:=unpackForestF 0 1 1
def e119l:Nat→Nat→Option Nat:=unpackLinksF 0 0 1 1 1 1 1
def e119C:Nat→Bool:=dagCheckNode2F 0x55555555 0x11151555 0 e119d 0 (dagTrace2F 0x55555555 e119s 4 e119f) e119l
set_option maxHeartbeats 0 in
theorem e119:LowerBin2 0x55555555 e119s 0x11151555 0 5:=
  lowerDag2F (count := 0) (bounds := e119d) (forest := e119f) (links := e119l) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e82 knownBin2_nil) (submask_all (by decide +kernel))
    (by decide +kernel) (fun _ _ h => absurd h (Nat.not_lt_zero _))
def r1d:List Bound2:=[e120B,e125B,e127B,e123B,e126B,e119B,e111B,e115B,e128B,e89B,e96B]
def r1f:Nat→Nat×Nat:=unpackForestF p3 10 11
def r1l:Nat→Nat→Option Nat:=unpackLinksF p4 p5 16 5 11 10 6
def r1C:Nat→Bool:=dagCheckNode1N5 fm5 target5 (canon fm5 target5) r1d 643 (dagTrace1N5 fm5 rawStock5 8 r1f) r1l
set_option maxHeartbeats 0 in
theorem b_r1_0:treeBlockF 0 64 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_1:treeBlockF 64 128 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_2:treeBlockF 128 192 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_3:treeBlockF 192 256 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_4:treeBlockF 256 320 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_5:treeBlockF 320 384 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_6:treeBlockF 384 448 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_7:treeBlockF 448 512 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_8:treeBlockF 512 576 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_9:treeBlockF 576 640 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_10:treeBlockF 640 643 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem r1_proof:∀ k S, k ≤ 8 → S ⊆ rawStock5.toFinset → ¬Live1Not5 fm5 target5 false k S:=
  mk1N5 (c := 643) (d := r1d) (fr := r1f) (lk := r1l) (by decide +kernel) (by decide +kernel) (knownBin2_cons e120 (knownBin2_cons e125 (knownBin2_cons e127 (knownBin2_cons e123 (knownBin2_cons e126 (knownBin2_cons e119 (knownBin2_cons e111 (knownBin2_cons e115 (knownBin2_cons e128 (knownBin2_cons e89 (knownBin2_cons e96 knownBin2_nil))))))))))) (by decide +kernel)
    (by decide +kernel) (block_join (block_join (block_join (fun _ a b => treeBlockF_at b_r1_0 a b) (fun _ a b => treeBlockF_at b_r1_1 a b)) (block_join (fun _ a b => treeBlockF_at b_r1_2 a b) (block_join (fun _ a b => treeBlockF_at b_r1_3 a b) (fun _ a b => treeBlockF_at b_r1_4 a b)))) (block_join (block_join (fun _ a b => treeBlockF_at b_r1_5 a b) (block_join (fun _ a b => treeBlockF_at b_r1_6 a b) (fun _ a b => treeBlockF_at b_r1_7 a b))) (block_join (fun _ a b => treeBlockF_at b_r1_8 a b) (block_join (fun _ a b => treeBlockF_at b_r1_9 a b) (fun _ a b => treeBlockF_at b_r1_10 a b)))))
theorem hlb8_proof:LowerBin2 fm5 crootStock5 (canon fm5 target5) 0 8:=by
  have hs : crootStock5 = e128s := by decide +kernel
  have hg : canon fm5 target5 = 0x1117155f := by decide +kernel
  rw [hs, hg]; exact e128
end PEqualNP.Outside.L_meta_100309

theorem PEqualNP.Outside.L_meta_100309 : (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 5 C ∧ C.size ≤ 9 ∧ (∀ x : Fin 5 → Bool, C.eval (List.ofFn x) = PEqualNP.MetaComplexity.tableFun 5 (([0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1] : List ℕ).map (fun b => b == 1)) x) ∧ (∀ j < C.size, C.output = 5 + j ∨ ∃ i < C.size, j < i ∧ 5 + j ∈ (C.gates.getD i ⟨PEqualNP.CircuitLowerBounds.GateOp.and, []⟩).inputs) ∧ (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.not → 5 ≤ g.inputs.headD 0 → (C.gates.getD (g.inputs.headD 0 - 5) ⟨PEqualNP.CircuitLowerBounds.GateOp.and, []⟩).op ≠ PEqualNP.CircuitLowerBounds.GateOp.not) ∧ (∃ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.not ∧ 5 ≤ g.inputs.headD 0))) :=
  PEqualNP.Outside.L_meta_100309.refute_100309 PEqualNP.Outside.L_meta_100309.hlb8_proof PEqualNP.Outside.L_meta_100309.r1_proof
