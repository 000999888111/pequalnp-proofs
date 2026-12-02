import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128117__k14

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def fullMask : Nat := 2 ^ 64 - 1


abbrev Masked (mask w : Nat) : Prop := w &&& mask = w

def bsel {α : Type} (c : Bool) (t f : α) : α := Bool.rec f t c

theorem bsel_true {α : Type} (t f : α) : bsel true t f = t := rfl
theorem bsel_false {α : Type} (t f : α) : bsel false t f = f := rfl

theorem beq_false_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h

theorem ne_of_beq_false {a b : Nat} (h : Nat.beq a b = false) : a ≠ b := by
  intro e; subst e; rw [Nat.beq_refl] at h; exact Bool.noConfusion h

theorem masked_zero (mask : Nat) : Masked mask 0 := by
  unfold Masked; simp

theorem masked_self (mask : Nat) : Masked mask mask := by
  unfold Masked; simp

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

theorem canon_zero (mask : Nat) : canon mask 0 = 0 := by
  unfold canon; simp [bsel]

theorem canon_self (mask : Nat) : canon mask mask = 0 := by
  unfold canon; simp [bsel]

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
        intro hz
        have e := congrArg (fun x => mask ^^^ x) hz
        rw [xor_cancel_left] at e
        exact hvm (by simpa using e)
      · rw [bsel_true]; exact ⟨hv0, Or.inl rfl⟩

theorem canon_masked (mask w : Nat) : Masked mask (canon mask w) := by
  rcases canon_cases mask w with ⟨h0, _⟩ | ⟨_, h1 | h2⟩
  · rw [h0]; exact masked_zero mask
  · rw [h1]; exact masked_land_right mask w
  · rw [h2]; exact masked_xor (masked_self mask) (masked_land_right mask w)

theorem canon_xor_mask (mask w : Nat) : canon mask (mask ^^^ w) = canon mask w := by
  have hsub : (mask ^^^ w) &&& mask = mask ^^^ (w &&& mask) := masked_sub_xor (masked_self mask)
  unfold canon; dsimp only
  rw [hsub]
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
        intro h; apply hvm
        have e := congrArg (fun x => mask ^^^ x) h
        rw [hiv] at e; simpa using e
      have hivm : iv ≠ mask := by
        intro h; apply hv0
        have e := congrArg (fun x => mask ^^^ x) h
        rw [hiv] at e; simpa using e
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
  have hland : a &&& b = b &&& a := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  have hlor : a ||| b = b ||| a := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_or, Bool.or_comm]
  have h23 : a &&& (mask ^^^ b) = (mask ^^^ b) &&& a := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  have h32 : (mask ^^^ a) &&& b = b &&& (mask ^^^ a) := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  rcases (show op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 by omega) with rfl | rfl | rfl | rfl
  · exact ⟨0, by omega, by change canon mask (a &&& b) = canon mask (b &&& a); rw [hland]⟩
  · exact ⟨1, by omega, by change canon mask (a ||| b) = canon mask (b ||| a); rw [hlor]⟩
  · exact ⟨3, by omega, by change canon mask (a &&& (mask ^^^ b)) = canon mask ((mask ^^^ b) &&& a); rw [h23]⟩
  · exact ⟨2, by omega, by change canon mask ((mask ^^^ a) &&& b) = canon mask (b &&& (mask ^^^ a)); rw [h32]⟩

theorem binOp_zero_left (mask op b : Nat) : binOp mask op 0 b = 0 ∨ binOp mask op 0 b = canon mask b := by
  unfold binOp
  have hmb : (mask ^^^ 0) &&& b = b &&& mask := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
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
    canon mask (x &&& y) = 0 ∨
    canon mask (x &&& y) = canon mask x ∨
    canon mask (x &&& y) = canon mask y ∨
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
      apply Nat.eq_of_testBit_eq; intro i
      have e := congrArg (fun t => t.testBit i) hvym
      simp only [Nat.testBit_and] at e ⊢; rw [Bool.and_comm]; exact e
    rw [this, canon_land]
  · rcases canon_cases mask y with ⟨hy0, hy1 | hy2⟩ | ⟨_, hy1 | hy2⟩
    · left; rw [hy1]; simp [canon_zero]
    · right; left; rw [hy2, hvxm, canon_land]
    · right; right; right; refine ⟨0, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask (canon mask x &&& canon mask y)
      rw [hx1, hy1]
    · right; right; right; refine ⟨2, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask (canon mask x &&& (mask ^^^ canon mask y))
      rw [hx1, hy2, xor_cancel_left]
  · rcases canon_cases mask y with ⟨hy0, hy1 | hy2⟩ | ⟨_, hy1 | hy2⟩
    · left; rw [hy1]; simp [canon_zero]
    · right; left; rw [hy2, hvxm, canon_land]
    · right; right; right; refine ⟨3, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask ((mask ^^^ canon mask x) &&& canon mask y)
      rw [hx2, hy1, xor_cancel_left]
    · right; right; right; refine ⟨1, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask (canon mask x ||| canon mask y)
      rw [hx2, hy2, ← deMorgan_or_mask hvxm hvym, canon_xor_mask]

theorem canon_or_in_binOp (mask x y : Nat) :
    canon mask (x ||| y) = 0 ∨
    canon mask (x ||| y) = canon mask x ∨
    canon mask (x ||| y) = canon mask y ∨
    ∃ op < 4, canon mask (x ||| y) = binOp mask op (canon mask x) (canon mask y) := by
  have hxy : canon mask (x ||| y) = canon mask ((mask ^^^ x) &&& (mask ^^^ y)) := by
    rw [← canon_xor_mask mask (x ||| y), ← canon_land mask (mask ^^^ (x ||| y))]
    rw [← canon_land mask ((mask ^^^ x) &&& (mask ^^^ y))]
    congr 1; apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
    cases mask.testBit i <;> cases x.testBit i <;> cases y.testBit i <;> rfl
  rw [hxy]
  have h := canon_and_in_binOp mask (mask ^^^ x) (mask ^^^ y)
  rwa [canon_xor_mask, canon_xor_mask] at h

theorem canon_sub_binOp {mask cut op a b : Nat} (sub : mask &&& cut = cut) :
    canon cut (binOp mask op a b) = 0 ∨
    canon cut (binOp mask op a b) = canon cut a ∨
    canon cut (binOp mask op a b) = canon cut b ∨
    ∃ op' < 4, canon cut (binOp mask op a b) = binOp cut op' (canon cut a) (canon cut b) := by
  have go (u : Nat) : canon cut (canon mask u) = canon cut u := by
    by_cases h : canon mask u = 0
    · rw [h, canon_zero, (canon_submask_zero sub h).symm]
    · exact canon_submask sub h
  have hmx1 : canon cut ((mask ^^^ a) &&& b) = canon cut ((cut ^^^ a) &&& b) := by
    rw [← canon_land cut ((mask ^^^ a) &&& b), ← canon_land cut ((cut ^^^ a) &&& b)]
    congr 1; apply Nat.eq_of_testBit_eq; intro i
    have es := congrArg (fun t => t.testBit i) sub
    simp only [Nat.testBit_and] at es
    simp only [Nat.testBit_and, Nat.testBit_xor]
    cases hc : cut.testBit i
    · simp
    · simp only [hc, Bool.and_true] at es ⊢; rw [es]
  have hmx2 : canon cut (a &&& (mask ^^^ b)) = canon cut (a &&& (cut ^^^ b)) := by
    rw [← canon_land cut (a &&& (mask ^^^ b)), ← canon_land cut (a &&& (cut ^^^ b))]
    congr 1; apply Nat.eq_of_testBit_eq; intro i
    have es := congrArg (fun t => t.testBit i) sub
    simp only [Nat.testBit_and] at es
    simp only [Nat.testBit_and, Nat.testBit_xor]
    cases hc : cut.testBit i
    · simp
    · simp only [hc, Bool.and_true] at es ⊢; rw [es]
  have hsub_case1 : canon cut ((cut ^^^ a) &&& b) = 0 ∨ canon cut ((cut ^^^ a) &&& b) = canon cut a ∨
      canon cut ((cut ^^^ a) &&& b) = canon cut b ∨
      ∃ op' < 4, canon cut ((cut ^^^ a) &&& b) = binOp cut op' (canon cut a) (canon cut b) := by
    have h := canon_and_in_binOp cut (cut ^^^ a) b
    rwa [canon_xor_mask] at h
  have hsub_case2 : canon cut (a &&& (cut ^^^ b)) = 0 ∨ canon cut (a &&& (cut ^^^ b)) = canon cut a ∨
      canon cut (a &&& (cut ^^^ b)) = canon cut b ∨
      ∃ op' < 4, canon cut (a &&& (cut ^^^ b)) = binOp cut op' (canon cut a) (canon cut b) := by
    have h := canon_and_in_binOp cut a (cut ^^^ b)
    rwa [canon_xor_mask] at h
  have hbin_eq : binOp mask op a b = canon mask (a &&& b) ∨ binOp mask op a b = canon mask (a ||| b) ∨
      binOp mask op a b = canon mask (a &&& (mask ^^^ b)) ∨ binOp mask op a b = canon mask ((mask ^^^ a) &&& b) := by
    unfold binOp
    cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp [bsel]
  rcases hbin_eq with h | h | h | h <;> rw [h, go]
  · exact canon_and_in_binOp cut a b
  · exact canon_or_in_binOp cut a b
  · rw [hmx2]; exact hsub_case2
  · rw [hmx1]; exact hsub_case1

def Avail (bank : List Nat) (w : Nat) : Prop := w = 0 ∨ w ∈ bank

def GateBin (mask : Nat) (bank : List Nat) (v : Nat) : Prop :=
  ∃ a b op, op < 4 ∧ Avail bank a ∧ Avail bank b ∧ v = binOp mask op a b

def BuildsBin (mask : Nat) (bank : List Nat) : List Nat → Prop
  | [] => True
  | v :: vs => GateBin mask bank v ∧ BuildsBin mask (v :: bank) vs

def LowerBin (mask : Nat) (stock : List Nat) (goal m : Nat) : Prop :=
  ∀ vs, BuildsBin mask stock vs → Avail (vs ++ stock) goal → m ≤ vs.length

theorem avail_weaken {b1 b2 : List Nat} (sub : ∀ w ∈ b1, w ∈ b2) {w : Nat} (h : Avail b1 w) :
    Avail b2 w := by
  rcases h with rfl | h
  · exact Or.inl rfl
  · exact Or.inr (sub w h)

theorem gate_weaken {mask : Nat} {b1 b2 : List Nat} (sub : ∀ w ∈ b1, w ∈ b2) {v : Nat}
    (h : GateBin mask b1 v) : GateBin mask b2 v := by
  obtain ⟨a, b, op, hop, ha, hb, hv⟩ := h
  exact ⟨a, b, op, hop, avail_weaken sub ha, avail_weaken sub hb, hv⟩

theorem builds_weaken {mask : Nat} {b1 b2 vs : List Nat} (sub : ∀ w ∈ b1, w ∈ b2)
    (h : BuildsBin mask b1 vs) : BuildsBin mask b2 vs := by
  induction vs generalizing b1 b2 with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨gate_weaken sub h.1, ih ?_ h.2⟩
    intro w hw; rcases List.mem_cons.mp hw with rfl | hw
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (sub w hw)

theorem builds_append {mask : Nat} {roots first second : List Nat}
    (h1 : BuildsBin mask roots first) (h2 : BuildsBin mask (first ++ roots) second) :
    BuildsBin mask roots (first ++ second) := by
  induction first generalizing roots with
  | nil => exact h2
  | cons v vs ih =>
    refine ⟨h1.1, ih h1.2 ?_⟩
    exact builds_weaken (fun w hw => by simp only [List.mem_append, List.mem_cons] at hw ⊢; tauto) h2

def dropIf (drop : Bool) (x : Nat) (S : Finset Nat) : Finset Nat :=
  if drop then S.erase x else S

theorem dropIf_subset (drop : Bool) (x : Nat) (S : Finset Nat) : dropIf drop x S ⊆ S := by
  unfold dropIf; split; exact Finset.erase_subset _ _; exact Finset.Subset.refl _

theorem dropIf_card_le (drop : Bool) (x : Nat) (S : Finset Nat) :
    S.card ≤ (dropIf drop x S).card + 1 := by
  unfold dropIf; split
  · by_cases hx : x ∈ S
    · have := Finset.card_erase_add_one hx; omega
    · rw [Finset.erase_eq_of_notMem hx]; omega
  · omega

inductive LiveBin (mask goal : Nat) : Nat → Finset Nat → Prop
  | done : LiveBin mask goal 0 {goal}
  | step {k : Nat} {S : Finset Nat} {a b op : Nat}
      (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hop : op < 4)
      (hz : binOp mask op a b ≠ 0) (hf : binOp mask op a b ∉ S)
      (keepA keepB : Bool) :
      LiveBin mask goal k (insert (binOp mask op a b) (dropIf (!keepA) a (dropIf (!keepB) b S))) →
      LiveBin mask goal (k + 1) S

theorem liveBin_zero_not_mem {mask goal k : Nat} {S : Finset Nat} (hg : goal ≠ 0)
    (h : LiveBin mask goal k S) : 0 ∉ S := by
  induction h with
  | done => simp [hg.symm]
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    intro h0; apply ih
    apply Finset.mem_insert_of_mem
    unfold dropIf
    split
    · apply Finset.mem_erase.mpr; refine ⟨ha0.symm, ?_⟩
      split
      · exact Finset.mem_erase.mpr ⟨hb0.symm, h0⟩
      · exact h0
    · split
      · exact Finset.mem_erase.mpr ⟨hb0.symm, h0⟩
      · exact h0

theorem liveBin_card_le {mask goal k : Nat} {S : Finset Nat} (h : LiveBin mask goal k S) :
    S.card ≤ k + 1 := by
  induction h with
  | done => simp
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    set z := binOp mask op a b
    have h1 := dropIf_card_le (!keepB) b S
    have h2 := dropIf_card_le (!keepA) a (dropIf (!keepB) b S)
    have hz' : z ∉ dropIf (!keepA) a (dropIf (!keepB) b S) := fun hm =>
      hf (dropIf_subset _ _ _ (dropIf_subset _ _ _ hm))
    have h3 : (insert z (dropIf (!keepA) a (dropIf (!keepB) b S))).card =
        (dropIf (!keepA) a (dropIf (!keepB) b S)).card + 1 := Finset.card_insert_of_notMem hz'
    omega

theorem extractLiveBin_aux {mask goal : Nat} (hg : goal ≠ 0) :
    ∀ (vs bank : List Nat) (k : Nat) (L : Finset Nat),
      BuildsBin mask bank vs → (∀ w ∈ bank, canon mask w = w) →
      L ⊆ (vs ++ bank).toFinset → LiveBin mask goal k L →
      ∃ k' S, k' ≤ k + vs.length ∧ S ⊆ bank.toFinset ∧ LiveBin mask goal k' S
  | [], bank, k, L, _, _, hsub, hlive => ⟨k, L, by simp, hsub, hlive⟩
  | v :: vs, bank, k, L, hbuild, hcb, hsub, hlive => by
    have hcv : canon mask v = v := by
      obtain ⟨a, b, op, _, _, _, rfl⟩ := hbuild.1; exact binOp_canon mask op a b
    have hcb' : ∀ w ∈ v :: bank, canon mask w = w := by
      intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hcv; exact hcb w hw
    have hsub' : L ⊆ (vs ++ (v :: bank)).toFinset := by
      intro w hw
      have := hsub hw
      simp only [List.toFinset_append, List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at this ⊢
      tauto
    obtain ⟨k1, L1, hk1, hL1sub, hlive1⟩ := extractLiveBin_aux hg vs (v :: bank) k L hbuild.2 hcb' hsub' hlive
    by_cases hv : v ∈ L1 ∧ v ∉ bank
    · obtain ⟨hvL, hvb⟩ := hv
      have hv0 : v ≠ 0 := fun h0 => liveBin_zero_not_mem hg hlive1 (h0 ▸ hvL)
      obtain ⟨a, b, op, hop, haA, hbA, hvEq⟩ := hbuild.1
      have ha0 : a ≠ 0 := by
        intro h0; subst h0
        rcases binOp_zero_left mask op b with h | h
        · exact hv0 (hvEq.trans h)
        · rcases hbA with rfl | hbM
          · rw [canon_zero] at h; exact hv0 (hvEq.trans h)
          · rw [hcb b hbM] at h; exact hvb ((hvEq.trans h) ▸ hbM)
      have hb0 : b ≠ 0 := by
        intro h0; subst h0
        rcases binOp_zero_right mask op a with h | h
        · exact hv0 (hvEq.trans h)
        · rcases haA with rfl | haM
          · rw [canon_zero] at h; exact hv0 (hvEq.trans h)
          · rw [hcb a haM] at h; exact hvb ((hvEq.trans h) ▸ haM)
      have haM : a ∈ bank := haA.resolve_left ha0
      have hbM : b ∈ bank := hbA.resolve_left hb0
      have hab : a ≠ b := by
        intro h; subst h
        rcases binOp_self mask op a with h0 | ha'
        · exact hv0 (hvEq.trans h0)
        · rw [hcb a haM] at ha'; exact hvb ((hvEq.trans ha') ▸ haM)
      set R := L1.erase v
      set S := insert a (insert b R)
      have hSsub : S ⊆ bank.toFinset := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact List.mem_toFinset.mpr haM
        · rcases Finset.mem_insert.mp hw with rfl | hw
          · exact List.mem_toFinset.mpr hbM
          · have h1 := hL1sub (Finset.mem_of_mem_erase hw)
            simp only [List.toFinset_cons, Finset.mem_insert] at h1
            exact h1.resolve_left (Finset.ne_of_mem_erase hw)
      have hvNotS : v ∉ S := by
        intro hm
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact hvb haM
        · rcases Finset.mem_insert.mp hm with rfl | hm
          · exact hvb hbM
          · exact (Finset.notMem_erase v L1) hm
      have hL1eq : insert v (dropIf (!(decide (a ∈ R))) a (dropIf (!(decide (b ∈ R))) b S)) = L1 := by
        ext w
        by_cases haR : a ∈ R <;> by_cases hbR : b ∈ R
        · simp only [haR, hbR, decide_true, Bool.not_true, Bool.false_eq_true, dropIf, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | rfl | rfl | ⟨_, hw⟩); exact hvL; exact (Finset.mem_erase.mp haR).2; exact (Finset.mem_erase.mp hbR).2; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h; exact Or.inr (Or.inr (Or.inr ⟨h, hw⟩))
        · simp only [haR, hbR, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, dropIf, ite_true, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hwb, rfl | rfl | ⟨_, hw⟩⟩); exact hvL; exact (Finset.mem_erase.mp haR).2; exact absurd rfl hwb; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h
            refine Or.inr ⟨?_, Or.inr (Or.inr ⟨h, hw⟩)⟩
            intro hwb; subst hwb; exact hbR (Finset.mem_erase.mpr ⟨h, hw⟩)
        · simp only [haR, hbR, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, dropIf, ite_true, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hwa, rfl | rfl | ⟨_, hw⟩⟩); exact hvL; exact absurd rfl hwa; exact (Finset.mem_erase.mp hbR).2; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h
            refine Or.inr ⟨?_, Or.inr (Or.inr ⟨h, hw⟩)⟩
            intro hwa; subst hwa; exact haR (Finset.mem_erase.mpr ⟨h, hw⟩)
        · simp only [haR, hbR, decide_false, Bool.not_false, dropIf, ite_true, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hwa, hwb, rfl | rfl | ⟨_, hw⟩⟩); exact hvL; exact absurd rfl hwa; exact absurd rfl hwb; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h
            refine Or.inr ⟨?_, ?_, Or.inr (Or.inr ⟨h, hw⟩)⟩
            · intro hwa; subst hwa; exact haR (Finset.mem_erase.mpr ⟨h, hw⟩)
            · intro hwb; subst hwb; exact hbR (Finset.mem_erase.mpr ⟨h, hw⟩)
      refine ⟨k1 + 1, S, by simp only [List.length_cons]; omega, hSsub, ?_⟩
      apply LiveBin.step (a := a) (b := b) (op := op)
        (Finset.mem_insert_self a _) (Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
        hab ha0 hb0 hop (hvEq ▸ hv0) (hvEq ▸ hvNotS) (decide (a ∈ R)) (decide (b ∈ R))
      rw [← hvEq, hL1eq]; exact hlive1
    · refine ⟨k1, L1, by simp only [List.length_cons]; omega, ?_, hlive1⟩
      intro w hw
      have h1 := hL1sub hw
      simp only [List.toFinset_cons, Finset.mem_insert] at h1
      rcases h1 with rfl | h1
      · have hvb : w ∈ bank := by by_contra hnb; exact hv ⟨hw, hnb⟩
        exact List.mem_toFinset.mpr hvb
      · exact h1

theorem extractLiveBin {mask goal : Nat} {stock vs : List Nat}
    (hg : goal ≠ 0) (hcs : ∀ w ∈ stock, canon mask w = w)
    (hbuild : BuildsBin mask stock vs) (hhit : Avail (vs ++ stock) goal) :
    ∃ k S, k ≤ vs.length ∧ S ⊆ stock.toFinset ∧ LiveBin mask goal k S := by
  have hmem : goal ∈ vs ++ stock := hhit.resolve_left hg
  have hsub : ({goal} : Finset Nat) ⊆ (vs ++ stock).toFinset := by
    intro w hw; rw [Finset.mem_singleton.mp hw]; exact List.mem_toFinset.mpr hmem
  obtain ⟨k, S, hk, hS, hL⟩ := extractLiveBin_aux hg vs stock 0 {goal} hbuild hcs hsub LiveBin.done
  exact ⟨k, S, by omega, hS, hL⟩

theorem liveBin_agrees {mask goal k p n : Nat} {S : Finset Nat}
    (hp : mask.testBit p = true) (hn : mask.testBit n = true)
    (h : LiveBin mask goal k S) (hag : ∀ w ∈ S, w.testBit p = w.testBit n) :
    goal.testBit p = goal.testBit n := by
  induction h with
  | done => exact hag goal (Finset.mem_singleton_self goal)
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    apply ih; intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · have ea := hag a ha
      have eb := hag b hb
      unfold binOp
      cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
      all_goals rw [canon_testBit_eq hp hn]
      all_goals simp [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, hp, hn, ea, eb]
    · exact hag w (dropIf_subset _ _ _ (dropIf_subset _ _ _ hw))

def forceW {α : Type} (w : Nat) (k : Nat → α) : α :=
  Nat.rec (k 0) (fun m _ => k (m + 1)) w

theorem forceW_eq {α : Type} (w : Nat) (k : Nat → α) : forceW w k = k w := by
  cases w <;> rfl

def forceWs (ws : List Nat) (k : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun w _ next k => forceW w (fun v => next (fun rest => k (v :: rest)))) ws) k

theorem forceWs_eq (ws : List Nat) (k : List Nat → Bool) : forceWs ws k = k ws := by
  induction ws generalizing k with
  | nil => rfl
  | cons w ws ih =>
    change forceW w (fun v => forceWs ws (fun rest => k (v :: rest))) = _
    rw [forceW_eq, ih]

def dagPart (ws : List Nat) : Nat → Nat → Bool :=
  List.rec
    (fun p n => Nat.beq p 0 || Nat.beq n 0)
    (fun w _ rest p n =>
      (Nat.beq p 0 || Nat.beq n 0) ||
        forceW (p &&& w) (fun up =>
          forceW (n &&& w) (fun down =>
            rest up down &&
              forceW (p ^^^ up) (fun offP =>
                forceW (n ^^^ down) (rest offP))))) ws

theorem offBits {v w i : Nat} (h : (v ^^^ (v &&& w)).testBit i = true) :
    v.testBit i = true ∧ w.testBit i = false := by
  rw [Nat.testBit_xor, Nat.testBit_and] at h
  cases hv : v.testBit i <;> cases hw : w.testBit i <;> simp [hv, hw] at h ⊢

theorem dagPart_sound {ws : List Nat} {pos neg : Nat} (fail : dagPart ws pos neg = false) :
    ∃ p n, pos.testBit p = true ∧ neg.testBit n = true ∧ ∀ w ∈ ws, w.testBit p = w.testBit n := by
  have nonempty {w : Nat} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
    by_contra! all; apply hn; apply Nat.eq_of_testBit_eq; intro i; simp [all i]
  induction ws generalizing pos neg with
  | nil =>
    change (Nat.beq pos 0 || Nat.beq neg 0) = false at fail
    simp only [Bool.or_eq_false_iff] at fail
    obtain ⟨p, hp⟩ := nonempty (ne_of_beq_false fail.1)
    obtain ⟨n, hn⟩ := nonempty (ne_of_beq_false fail.2)
    exact ⟨p, n, hp, hn, by simp⟩
  | cons w ws ih =>
    change ((Nat.beq pos 0 || Nat.beq neg 0) ||
      forceW (pos &&& w) (fun up =>
        forceW (neg &&& w) (fun down =>
          dagPart ws up down &&
            forceW (pos ^^^ up) (fun offP =>
              forceW (neg ^^^ down) (dagPart ws offP))))) = false at fail
    simp only [forceW_eq, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at fail
    rcases fail.2 with on | off
    · obtain ⟨p, n, hp, hn, ag⟩ := ih on
      rw [Nat.testBit_and, Bool.and_eq_true] at hp hn
      refine ⟨p, n, hp.1, hn.1, fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · rw [hp.2, hn.2]
      · exact ag a ha
    · obtain ⟨p, n, hp, hn, ag⟩ := ih off
      have hp' := offBits hp
      have hn' := offBits hn
      refine ⟨p, n, hp'.1, hn'.1, fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · rw [hp'.2, hn'.2]
      · exact ag a ha

theorem dagPart_live {mask goal k : Nat} {ws : List Nat}
    (hgm : Masked mask goal) (hlive : LiveBin mask goal k ws.toFinset) :
    dagPart ws goal (mask ^^^ goal) = true := by
  by_contra hf
  have hfalse : dagPart ws goal (mask ^^^ goal) = false := by
    cases h : dagPart ws goal (mask ^^^ goal) <;> simp_all
  obtain ⟨p, n, hp, hn, ag⟩ := dagPart_sound hfalse
  have hpm : mask.testBit p = true := by
    have e := congrArg (fun x => x.testBit p) hgm
    simp only [Nat.testBit_and, hp, Bool.true_and] at e; exact e
  have hnm : mask.testBit n = true ∧ goal.testBit n = false := by
    rw [Nat.testBit_xor] at hn
    have imp : goal.testBit n = true → mask.testBit n = true := by
      intro hg
      have e := congrArg (fun x => x.testBit n) hgm
      simp only [Nat.testBit_and, hg, Bool.true_and] at e; exact e
    cases hm : mask.testBit n <;> cases hg : goal.testBit n <;> simp_all
  have eq := liveBin_agrees hpm hnm.1 hlive (fun w hw => ag w (List.mem_toFinset.mp hw))
  rw [hp, hnm.2] at eq; exact Bool.noConfusion eq

def flatSet (cut : Nat) (S : Finset Nat) : Finset Nat :=
  S.filter (fun w => Nat.beq (canon cut w) 0)

theorem flatSet_insert_notMem {cut w : Nat} {S : Finset Nat} (hw : w ∉ S) :
    (flatSet cut (insert w S)).card =
      if canon cut w = 0 then (flatSet cut S).card + 1 else (flatSet cut S).card := by
  unfold flatSet
  rw [Finset.filter_insert]
  by_cases hc : canon cut w = 0
  · simp only [hc, Nat.beq_refl, ite_true]
    exact Finset.card_insert_of_notMem (fun h => hw (Finset.mem_filter.mp h).1)
  · simp only [beq_false_ne hc, Bool.false_eq_true, ite_false, hc]

theorem flatSet_erase {cut w : Nat} {S : Finset Nat} :
    (flatSet cut S).card ≤ (flatSet cut (S.erase w)).card + (if canon cut w = 0 then 1 else 0) := by
  unfold flatSet
  rw [Finset.filter_erase]
  by_cases hm : w ∈ S.filter (fun x => Nat.beq (canon cut x) 0)
  · have hcw : canon cut w = 0 := Nat.eq_of_beq_eq_true (Finset.mem_filter.mp hm).2
    have hcard := Finset.card_erase_add_one hm
    simp only [hcw, ite_true]; omega
  · rw [Finset.erase_eq_of_notMem hm]; omega

theorem maskedBuildBin {mask cut goal k : Nat} {S : Finset Nat}
    (sub : mask &&& cut = cut) (hgnf : canon cut goal ≠ 0)
    (h : LiveBin mask goal k S) :
    ∀ (bank : List Nat), (∀ w ∈ S, Avail bank (canon cut w)) →
      ∃ vs, vs.length + (flatSet cut S).card ≤ k ∧ BuildsBin cut bank vs ∧
        Avail (vs ++ bank) (canon cut goal) := by
  induction h with
  | done =>
    intro bank hsup
    have hfl : (flatSet cut {goal}).card = 0 := by
      unfold flatSet
      simp [hgnf]
    exact ⟨[], by simp [hfl], trivial, hsup goal (Finset.mem_singleton_self goal)⟩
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
    have hfl3 : (flatSet cut S').card =
        if canon cut z = 0 then (flatSet cut S2).card + 1 else (flatSet cut S2).card :=
      flatSet_insert_notMem hzNotS2
    have hcz : canon cut z = 0 ∨ canon cut z = canon cut a ∨ canon cut z = canon cut b ∨
        ∃ op' < 4, canon cut z = binOp cut op' (canon cut a) (canon cut b) :=
      canon_sub_binOp sub
    by_cases hfa : canon cut a = 0
    · by_cases hfb : canon cut b = 0
      · have hfz : canon cut z = 0 := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact h
          · exact h.trans hfa
          · exact h.trans hfb
          · rw [hfa, hfb] at h
            rcases binOp_zero_left cut op' 0 with h0 | h0
            · exact h.trans h0
            · exact h.trans (h0.trans (canon_zero cut))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · exact Or.inl hfz
          · exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
        simp only [hfa, hfb, hfz, ite_true] at hfl1 hfl2 hfl3
        exact ⟨vs, by omega, hbd, hhit⟩
      · have hfz : canon cut z = 0 ∨ canon cut z = canon cut b := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact Or.inl h
          · exact Or.inl (h.trans hfa)
          · exact Or.inr h
          · rw [hfa] at h
            rcases binOp_zero_left cut op' (canon cut b) with h0 | h0
            · exact Or.inl (h.trans h0)
            · exact Or.inr (h.trans (h0.trans (canon_idem cut b)))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · rcases hfz with h0 | hb'
            · exact Or.inl h0
            · rw [hb']; exact hsup b hb
          · exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
        simp only [hfa, hfb, ite_true, ite_false] at hfl1 hfl2
        have : (flatSet cut S2).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        exact ⟨vs, by omega, hbd, hhit⟩
    · by_cases hfb : canon cut b = 0
      · have hfz : canon cut z = 0 ∨ canon cut z = canon cut a := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact Or.inl h
          · exact Or.inr h
          · exact Or.inl (h.trans hfb)
          · rw [hfb] at h
            rcases binOp_zero_right cut op' (canon cut a) with h0 | h0
            · exact Or.inl (h.trans h0)
            · exact Or.inr (h.trans (h0.trans (canon_idem cut a)))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · rcases hfz with h0 | ha'
            · exact Or.inl h0
            · rw [ha']; exact hsup a ha
          · exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
        simp only [hfa, hfb, ite_true, ite_false] at hfl1 hfl2
        have : (flatSet cut S2).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        exact ⟨vs, by omega, hbd, hhit⟩
      · simp only [hfa, hfb, ite_false] at hfl1 hfl2
        have hfl_le : (flatSet cut S).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        rcases hcz with h0 | ha' | hb' | ⟨op', hop', hbin⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · exact Or.inl h0
            · exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
          exact ⟨vs, by omega, hbd, hhit⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · rw [ha']; exact hsup a ha
            · exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
          exact ⟨vs, by omega, hbd, hhit⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · rw [hb']; exact hsup b hb
            · exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
          exact ⟨vs, by omega, hbd, hhit⟩
        · set cz := canon cut z
          have hgate : GateBin cut bank cz := ⟨canon cut a, canon cut b, op', hop', hsup a ha, hsup b hb, hbin⟩
          have hsup' : ∀ w ∈ S', Avail (cz :: bank) (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · exact Or.inr List.mem_cons_self
            · exact avail_weaken (fun u hu => List.mem_cons_of_mem _ hu) (hsup w (hS2sub hw))
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih (cz :: bank) hsup'
          refine ⟨cz :: vs, by simp only [List.length_cons]; omega, ⟨hgate, hbd⟩, ?_⟩
          exact avail_weaken (fun u hu => by simp only [List.mem_append, List.mem_cons] at hu ⊢; tauto) hhit

def flatCount (cut : Nat) (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ cnt => bsel (Nat.beq (canon cut w) 0) (cnt + 1) cnt) ws

theorem flatCount_card (cut : Nat) {ws : List Nat} (nd : ws.Nodup) :
    flatCount cut ws = (flatSet cut ws.toFinset).card := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hnd := List.nodup_cons.mp nd
    have fresh : w ∉ ws.toFinset := by simpa using hnd.1
    change bsel (Nat.beq (canon cut w) 0) (flatCount cut ws + 1) (flatCount cut ws) = _
    rw [List.toFinset_cons, flatSet_insert_notMem fresh, ih hnd.2]
    by_cases hc : canon cut w = 0
    · simp [hc, bsel]
    · rw [beq_false_ne hc, bsel_false]; simp [hc]

def availB (bank : List Nat) (w : Nat) : Bool :=
  Nat.beq w 0 || bank.contains w

theorem availB_spec {bank : List Nat} {w : Nat} : availB bank w = true ↔ Avail bank w := by
  unfold availB Avail; simp [Nat.beq_eq]

def recipeGateBin (cut : Nat) (bank : List Nat) (vc ac bc : Nat) : Bool :=
  availB bank ac && availB bank bc &&
    (Nat.beq vc (binOp cut 0 ac bc) || Nat.beq vc (binOp cut 1 ac bc) ||
     Nat.beq vc (binOp cut 2 ac bc) || Nat.beq vc (binOp cut 3 ac bc))

theorem recipeGateBin_spec {cut : Nat} {bank : List Nat} {vc ac bc : Nat}
    (h : recipeGateBin cut bank vc ac bc = true) : GateBin cut bank vc := by
  unfold recipeGateBin at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, availB_spec] at h
  obtain ⟨⟨ha, hb⟩, ((h0 | h1) | h2) | h3⟩ := h
  · exact ⟨ac, bc, 0, by omega, ha, hb, h0⟩
  · exact ⟨ac, bc, 1, by omega, ha, hb, h1⟩
  · exact ⟨ac, bc, 2, by omega, ha, hb, h2⟩
  · exact ⟨ac, bc, 3, by omega, ha, hb, h3⟩

def addUniq (w : Nat) (l : List Nat) : List Nat :=
  if l.contains w then l else w :: l

def recipeStart (cut : Nat) (stock ws : List Nat) : List Nat :=
  List.rec [] (fun w _ acc =>
    let v := canon cut w
    if availB stock v then acc else addUniq v acc) ws

def recipeClose (cut : Nat) (stock : List Nat) (hist : List (Nat × Nat × Nat)) (needed : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun acc => acc)
    (fun (w, a, b) _ next acc =>
      let v := canon cut w
      if acc.contains v then
        let va := canon cut a
        let vb := canon cut b
        let acc1 := if availB stock va then acc else addUniq va acc
        let acc2 := if availB stock vb then acc1 else addUniq vb acc1
        next acc2
      else next acc) hist needed

def replayRec (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := canon cut w
      if needed.contains v && !(availB bank v) && recipeGateBin cut bank v (canon cut a) (canon cut b) then
        v :: next (v :: bank)
      else next bank) hist bank

theorem replayRec_builds (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) :
    BuildsBin cut bank (replayRec cut needed hist bank) := by
  induction hist generalizing bank with
  | nil => trivial
  | cons rec hist ih =>
    obtain ⟨w, a, b⟩ := rec
    change BuildsBin cut bank
      (if needed.contains (canon cut w) && !(availB bank (canon cut w)) &&
          recipeGateBin cut bank (canon cut w) (canon cut a) (canon cut b) then
        canon cut w :: replayRec cut needed hist (canon cut w :: bank)
      else replayRec cut needed hist bank)
    split
    · rename_i hyes
      exact ⟨recipeGateBin_spec (Bool.and_eq_true_iff.mp hyes).2, ih _⟩
    · exact ih _

def boundCloses (target : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat))
    (bound : Nat × List Nat × Nat × Nat) : Bool :=
  let (cut, stock, lower, goal) := bound
  let (fuel, ws, hist) := state
  Nat.beq (canon cut target) goal && !(Nat.beq goal 0) &&
    forceW (fuel - flatCount cut ws) (fun rem =>
      if Nat.blt rem lower then
        forceWs (recipeStart cut stock ws) (fun start =>
          if Nat.blt (start.length + rem) lower then
            forceWs (recipeClose cut stock hist start) (fun needed =>
              if Nat.blt (needed.length + rem) lower then
                forceWs (replayRec cut needed hist.reverse stock) (fun replay =>
                  Nat.blt (replay.length + rem) lower &&
                    ws.all (fun w => availB (replay ++ stock) (canon cut w)))
              else false)
          else false)
      else false)

def knownCloses (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  List.rec false (fun b _ rest => boundCloses target state b || rest) bounds

def KnownBin (bounds : List (Nat × List Nat × Nat × Nat)) : Prop :=
  ∀ b ∈ bounds, LowerBin b.1 b.2.1 b.2.2.2 b.2.2.1

theorem boundCloses_sound {mask goal : Nat} {state : Nat × List Nat × List (Nat × Nat × Nat)}
    {bound : Nat × List Nat × Nat × Nat}
    (hlow : LowerBin bound.1 bound.2.1 bound.2.2.2 bound.2.2.1)
    (sub : mask &&& bound.1 = bound.1)
    (nd : state.2.1.Nodup) {k : Nat} (hk : k ≤ state.1)
    (hlive : LiveBin mask goal k state.2.1.toFinset) :
    boundCloses goal state bound = false := by
  obtain ⟨fuel, ws, hist⟩ := state
  obtain ⟨cut, stock, lower, bgoal⟩ := bound
  dsimp only at hlow sub nd hk hlive
  apply Bool.eq_false_iff.mpr
  intro hc
  unfold boundCloses at hc
  simp only [forceW_eq, forceWs_eq, Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at hc
  obtain ⟨⟨hgeq, hgnz⟩, scan⟩ := hc
  have hgnz' : bgoal ≠ 0 := ne_of_beq_false hgnz
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  simp only [Bool.and_eq_true, Nat.blt_eq] at scan
  obtain ⟨hlen, hsrc⟩ := scan
  set replay := replayRec cut (recipeClose cut stock hist (recipeStart cut stock ws)) hist.reverse stock
  have hgnf : canon cut goal ≠ 0 := hgeq.symm ▸ hgnz'
  have hsup : ∀ w ∈ ws.toFinset, Avail (replay ++ stock) (canon cut w) := by
    intro w hw
    exact availB_spec.mp (List.all_eq_true.mp hsrc w (List.mem_toFinset.mp hw))
  obtain ⟨ys, hylen, hybd, hyhit⟩ := maskedBuildBin sub hgnf hlive (replay ++ stock) hsup
  rw [← flatCount_card cut nd] at hylen
  have hboth := builds_append (replayRec_builds cut _ hist.reverse stock) hybd
  have hfinal : Avail ((replay ++ ys) ++ stock) bgoal := by
    rw [← hgeq]
    exact avail_weaken (fun u hu => by simp only [List.mem_append] at hu ⊢; tauto) hyhit
  have heno := hlow (replay ++ ys) hboth hfinal
  simp only [List.length_append] at heno
  omega

theorem knownCloses_sound {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    {state : Nat × List Nat × List (Nat × Nat × Nat)}
    (hknown : KnownBin bounds) (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (nd : state.2.1.Nodup) {k : Nat} (hk : k ≤ state.1)
    (hlive : LiveBin mask goal k state.2.1.toFinset) :
    knownCloses goal bounds state = false := by
  induction bounds with
  | nil => rfl
  | cons b bs ih =>
    change (boundCloses goal state b || knownCloses goal bs state) = false
    rw [boundCloses_sound (hknown b List.mem_cons_self) (hsub b List.mem_cons_self) nd hk hlive]
    exact ih (fun x hx => hknown x (List.mem_cons_of_mem _ hx)) (fun x hx => hsub x (List.mem_cons_of_mem _ hx))

def insertSorted (x : Nat) (l : List Nat) : List Nat :=
  List.rec [x] (fun y ys ih => bsel (Nat.ble x y) (x :: y :: ys) (y :: ih)) l

theorem insertSorted_mem {x w : Nat} {l : List Nat} :
    w ∈ insertSorted x l ↔ w = x ∨ w ∈ l := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    change w ∈ bsel (Nat.ble x y) (x :: y :: ys) (y :: insertSorted x ys) ↔ _
    cases Nat.ble x y
    · rw [bsel_false]; simp only [List.mem_cons, ih]; tauto
    · rw [bsel_true]; simp only [List.mem_cons]

theorem insertSorted_nodup {x : Nat} {l : List Nat} (hx : x ∉ l) (nd : l.Nodup) :
    (insertSorted x l).Nodup := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    have hnd := List.nodup_cons.mp nd
    have hxy : x ≠ y := fun h => hx (h ▸ List.mem_cons_self)
    have hxs : x ∉ ys := fun h => hx (List.mem_cons_of_mem _ h)
    change (bsel (Nat.ble x y) (x :: y :: ys) (y :: insertSorted x ys)).Nodup
    cases Nat.ble x y
    · rw [bsel_false]
      apply List.nodup_cons.mpr
      refine ⟨fun hm => ?_, ih hxs hnd.2⟩
      rcases insertSorted_mem.mp hm with h | h
      · exact hxy h.symm
      · exact hnd.1 h
    · rw [bsel_true]; exact List.nodup_cons.mpr ⟨hx, nd⟩

def dropVal (drop : Bool) (x : Nat) (l : List Nat) : List Nat :=
  bsel drop (List.rec [] (fun y _ ih => bsel (Nat.beq y x) ih (y :: ih)) l) l

theorem dropVal_mem {drop : Bool} {x w : Nat} {l : List Nat} :
    w ∈ dropVal drop x l ↔ w ∈ l ∧ (drop = true → w ≠ x) := by
  cases drop
  · simp [dropVal, bsel]
  · induction l with
    | nil => simp [dropVal, bsel]
    | cons y ys ih =>
      change w ∈ bsel (Nat.beq y x) (dropVal true x ys) (y :: dropVal true x ys) ↔ _
      cases hb : Nat.beq y x
      · rw [bsel_false]
        have hne : y ≠ x := ne_of_beq_false hb
        simp only [List.mem_cons, ih, true_implies]
        constructor
        · rintro (rfl | ⟨hw, hwx⟩); exact ⟨Or.inl rfl, hne⟩; exact ⟨Or.inr hw, hwx⟩
        · rintro ⟨rfl | hw, hwx⟩; exact Or.inl rfl; exact Or.inr ⟨hw, hwx⟩
      · rw [bsel_true]
        have heq : y = x := Nat.eq_of_beq_eq_true hb
        subst heq
        simp only [List.mem_cons, ih, true_implies]
        constructor
        · rintro ⟨hw, hwx⟩; exact ⟨Or.inr hw, hwx⟩
        · rintro ⟨rfl | hw, hwx⟩; exact absurd rfl hwx; exact ⟨hw, hwx⟩

theorem dropVal_nodup {drop : Bool} {x : Nat} {l : List Nat} (nd : l.Nodup) :
    (dropVal drop x l).Nodup := by
  cases drop
  · exact nd
  · induction l with
    | nil => simp [dropVal, bsel]
    | cons y ys ih =>
      have hnd := List.nodup_cons.mp nd
      change (bsel (Nat.beq y x) (dropVal true x ys) (y :: dropVal true x ys)).Nodup
      cases Nat.beq y x
      · rw [bsel_false]
        exact List.nodup_cons.mpr ⟨fun hm => hnd.1 (dropVal_mem.mp hm).1, ih hnd.2⟩
      · rw [bsel_true]; exact ih hnd.2

theorem dropVal_toFinset (drop : Bool) (x : Nat) (l : List Nat) :
    (dropVal drop x l).toFinset = dropIf drop x l.toFinset := by
  ext w; simp only [List.mem_toFinset, dropVal_mem, dropIf]
  cases drop <;> simp [Finset.mem_erase, and_comm]

def subsetWords (stock : List Nat) (bits : Nat) : List Nat :=
  (List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun w _ ih b =>
      let rest := ih (b >>> 1)
      bsel (Nat.beq (b &&& 1) 1) (insertSorted w rest) rest) stock) bits

theorem subsetWords_subset (stock : List Nat) (bits : Nat) :
    ∀ w ∈ subsetWords stock bits, w ∈ stock := by
  induction stock generalizing bits with
  | nil => intro w hw; simp [subsetWords] at hw
  | cons x xs ih =>
    intro w hw
    change w ∈ bsel (Nat.beq (bits &&& 1) 1)
      (insertSorted x (subsetWords xs (bits >>> 1))) (subsetWords xs (bits >>> 1)) at hw
    cases hb : Nat.beq (bits &&& 1) 1
    · rw [hb, bsel_false] at hw; exact List.mem_cons_of_mem _ (ih _ w hw)
    · rw [hb, bsel_true] at hw
      rcases insertSorted_mem.mp hw with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ w hm)

theorem subsetWords_nodup {stock : List Nat} (nd : stock.Nodup) (bits : Nat) :
    (subsetWords stock bits).Nodup := by
  induction stock generalizing bits with
  | nil => simp [subsetWords]
  | cons x xs ih =>
    have hnd := List.nodup_cons.mp nd
    change (bsel (Nat.beq (bits &&& 1) 1)
      (insertSorted x (subsetWords xs (bits >>> 1))) (subsetWords xs (bits >>> 1))).Nodup
    cases Nat.beq (bits &&& 1) 1
    · rw [bsel_false]; exact ih hnd.2 _
    · rw [bsel_true]; exact insertSorted_nodup (fun hm => hnd.1 (subsetWords_subset xs _ x hm)) (ih hnd.2 _)

theorem exists_subsetToken (stock : List Nat) (S : Finset Nat) :
    ∃ bits < 2 ^ stock.length, (subsetWords stock bits).toFinset = S ∩ stock.toFinset := by
  induction stock with
  | nil => exact ⟨0, by simp, by simp [subsetWords]⟩
  | cons x xs ih =>
    obtain ⟨b, hb, heq⟩ := ih
    by_cases hx : x ∈ S
    · refine ⟨2 * b + 1, by simp only [List.length_cons, Nat.pow_succ]; omega, ?_⟩
      have hdiv : (2 * b + 1) >>> 1 = b := by change (2 * b + 1) / 2 = b; omega
      have hmod : ((2 * b + 1) &&& 1) = 1 := by rw [Nat.and_one_is_mod]; omega
      change (bsel (Nat.beq ((2 * b + 1) &&& 1) 1)
        (insertSorted x (subsetWords xs ((2 * b + 1) >>> 1)))
        (subsetWords xs ((2 * b + 1) >>> 1))).toFinset = _
      rw [hdiv, hmod, Nat.beq_refl, bsel_true]
      ext w; simp only [List.mem_toFinset, insertSorted_mem, Finset.mem_inter, List.toFinset_cons, Finset.mem_insert]
      have hw : w ∈ subsetWords xs b ↔ w ∈ S ∧ w ∈ xs := by
        have e := congrArg (fun t => w ∈ t) heq; simpa [List.mem_toFinset] using e
      rw [hw]; constructor
      · rintro (rfl | ⟨hs, hxs⟩); exact ⟨hx, Or.inl rfl⟩; exact ⟨hs, Or.inr hxs⟩
      · rintro ⟨hs, rfl | hxs⟩; exact Or.inl rfl; exact Or.inr ⟨hs, hxs⟩
    · refine ⟨2 * b, by simp only [List.length_cons, Nat.pow_succ]; omega, ?_⟩
      have hdiv : (2 * b) >>> 1 = b := by change (2 * b) / 2 = b; omega
      have hmod : ((2 * b) &&& 1) = 0 := by rw [Nat.and_one_is_mod]; omega
      change (bsel (Nat.beq ((2 * b) &&& 1) 1)
        (insertSorted x (subsetWords xs ((2 * b) >>> 1)))
        (subsetWords xs ((2 * b) >>> 1))).toFinset = _
      rw [hdiv, hmod]
      change (subsetWords xs b).toFinset = _
      ext w; simp only [List.mem_toFinset, Finset.mem_inter, List.toFinset_cons, Finset.mem_insert]
      have hw : w ∈ subsetWords xs b ↔ w ∈ S ∧ w ∈ xs := by
        have e := congrArg (fun t => w ∈ t) heq; simpa [List.mem_toFinset] using e
      rw [hw]; constructor
      · rintro ⟨hs, hxs⟩; exact ⟨hs, Or.inr hxs⟩
      · rintro ⟨hs, rfl | hxs⟩; exact absurd hs hx; exact ⟨hs, hxs⟩

def rootState (stock : List Nat) (fuel token : Nat) : Nat × List Nat × List (Nat × Nat × Nat) :=
  (fuel, subsetWords stock token, [])

def makeToken (a b op keep : Nat) : Nat := ((a * 16 + b) * 4 + op) * 4 + keep

def childState (mask token : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, hist) := state
  let keep := token &&& 3
  let op := (token >>> 2) &&& 3
  let b := (token >>> 4) &&& 15
  let a := token >>> 8
  if Nat.beq fuel 0 || !(Nat.blt a b) || !(Nat.blt b ws.length) then none
  else
    let x := ws.getD a 0
    let y := ws.getD b 0
    let z := binOp mask op x y
    if Nat.beq z 0 || ws.contains z then none
    else
      let keepA := Nat.beq (keep &&& 1) 1
      let keepB := Nat.beq ((keep >>> 1) &&& 1) 1
      let rest := dropVal (!keepA) x (dropVal (!keepB) y ws)
      some (fuel - 1, insertSorted z rest, (z, x, y) :: hist)

theorem childState_wf {mask token : Nat} {st ch : Nat × List Nat × List (Nat × Nat × Nat)}
    (nd : st.2.1.Nodup) (h : childState mask token st = some ch) :
    ch.1 < st.1 ∧ ch.2.1.Nodup := by
  obtain ⟨fuel, ws, hist⟩ := st
  dsimp only at nd
  unfold childState at h; dsimp only at h
  split at h
  · contradiction
  · rename_i hok
    split at h
    · contradiction
    · rename_i hfresh
      have heq := Option.some.inj h
      subst ch
      simp only [Bool.or_eq_true, Nat.beq_eq, Bool.not_eq_true'] at hok hfresh
      have hfpos : fuel ≠ 0 := fun hf => hok (Or.inl (Or.inl hf))
      have hznot : ¬(ws.contains (binOp mask ((token >>> 2) &&& 3) (ws.getD (token >>> 8) 0)
          (ws.getD ((token >>> 4) &&& 15) 0)) = true) := fun hm => hfresh (Or.inr hm)
      refine ⟨by dsimp; omega, ?_⟩
      apply insertSorted_nodup
      · intro hm
        have hmem := (dropVal_mem.mp (dropVal_mem.mp hm).1).1
        exact hznot (List.contains_iff_mem.mpr hmem)
      · exact dropVal_nodup (dropVal_nodup nd)

def dagTrace (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : Nat → Nat × Nat) (i : Nat) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ prev j =>
      let (parent, token) := forest j
      if Nat.beq parent 0 then
        if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
      else (prev (parent - 1)).bind (childState mask token)) (fuel + 1)) i

theorem dagTrace_nodup {mask fuel : Nat} {stock : List Nat} {forest : Nat → Nat × Nat}
    (nd : stock.Nodup) {i : Nat} {st : Nat × List Nat × List (Nat × Nat × Nat)}
    (h : dagTrace mask stock fuel forest i = some st) : st.2.1.Nodup := by
  unfold dagTrace at h
  suffices ∀ steps j s,
      (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          if Nat.beq parent 0 then
            if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
          else (prev (parent - 1)).bind (childState mask token)) steps) j = some s → s.2.1.Nodup from
    this (fuel + 1) i st h
  intro steps
  induction steps with
  | zero => intro j s h; contradiction
  | succ n ih =>
    intro j s h; dsimp only at h
    split at h
    · split at h
      · have e := Option.some.inj h; subst s; exact subsetWords_nodup nd _
      · contradiction
    · cases hp : (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          if Nat.beq parent 0 then
            if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
          else (prev (parent - 1)).bind (childState mask token)) n) ((forest j).1 - 1) with
      | none => rw [hp] at h; contradiction
      | some p => rw [hp] at h; exact (childState_wf (ih _ _ hp) h).2

def dagLocal (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  let (fuel, ws, _) := state
  Nat.blt (fuel + 1) ws.length ||
    !(dagPart ws goal (mask ^^^ goal)) ||
    knownCloses goal bounds state

theorem dagLocal_open {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    {state : Nat × List Nat × List (Nat × Nat × Nat)}
    (hgm : Masked mask goal) (hknown : KnownBin bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (nd : state.2.1.Nodup) {k : Nat} (hk : k ≤ state.1)
    (hlive : LiveBin mask goal k state.2.1.toFinset) :
    dagLocal mask goal bounds state = false := by
  obtain ⟨fuel, ws, hist⟩ := state
  dsimp only at nd hk hlive
  unfold dagLocal
  have hcard : ws.length ≤ fuel + 1 := by
    have := liveBin_card_le hlive
    rw [List.toFinset_card_of_nodup nd] at this; omega
  have h1 : Nat.blt (fuel + 1) ws.length = false := by
    cases h : Nat.blt (fuel + 1) ws.length; rfl; have := Nat.blt_eq.mp h; omega
  have h2 : dagPart ws goal (mask ^^^ goal) = true := dagPart_live hgm hlive
  have h3 : knownCloses goal bounds (fuel, ws, hist) = false :=
    knownCloses_sound hknown hsub nd hk hlive
  simp [h1, h2, h3]

def treeBlock (lo hi : Nat) (f : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
    (fun _ next a b =>
      if Nat.blt a b then
        let m := (a + b) / 2
        if Nat.beq a m then f a else next a m && next m b
      else true) (hi - lo + 1)) lo hi

theorem treeBlock_at {lo hi : Nat} {f : Nat → Bool} (h : treeBlock lo hi f = true) :
    ∀ {i : Nat}, lo ≤ i → i < hi → f i = true := by
  unfold treeBlock at h
  suffices ∀ steps a b, b - a ≤ steps →
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          if Nat.blt x y then
            let m := (x + y) / 2
            if Nat.beq x m then f x else next x m && next m y
          else true) steps) a b = true →
      ∀ i, a ≤ i → i < b → f i = true by
    intro i h1 h2; exact this (hi - lo + 1) lo hi (by omega) h i h1 h2
  intro steps
  induction steps with
  | zero => intro a b hba _ i h1 h2; omega
  | succ s ih =>
    intro a b hba h i h1 h2
    dsimp only at h
    have hab : Nat.blt a b = true := Nat.blt_eq.mpr (by omega)
    simp only [hab, ite_true] at h
    set m := (a + b) / 2
    by_cases ham : a = m
    · have hbm : Nat.beq a m = true := Nat.beq_eq.mpr ham
      simp only [hbm, ite_true] at h
      have hia : i = a := by omega
      subst hia; exact h
    · have hbm : Nat.beq a m = false := beq_false_ne ham
      simp only [hbm, Bool.false_eq_true, ite_false] at h
      rcases Bool.and_eq_true_iff.mp h with ⟨hl, hr⟩
      by_cases him : i < m
      · exact ih a m (by omega) hl i h1 him
      · exact ih m b (by omega) hr i (by omega) h2

theorem block_join {a m b : Nat} {f : Nat → Bool}
    (h1 : ∀ i, a ≤ i → i < m → f i = true)
    (h2 : ∀ i, m ≤ i → i < b → f i = true) :
    ∀ i, a ≤ i → i < b → f i = true := by
  intro i hi1 hi2
  by_cases h : i < m
  · exact h1 i hi1 h
  · exact h2 i (by omega) hi2

def dagRef (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (parent token : Nat)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  match links parent token with
  | none => false
  | some dest =>
    Nat.blt dest count &&
      match states dest with
      | none => false
      | some saved => Nat.beq saved.1 state.1 && (saved.2.1 == state.2.1)

def dagCheckChildren (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  let (fuel, ws, hist) := state
  let n := ws.length
  !(ws.contains goal) &&
    (Nat.beq fuel 0 ||
      (Nat.blt n 17 &&
        treeBlock 0 n (fun a =>
          let x := ws.getD a 0
          treeBlock (a + 1) n (fun b =>
            let y := ws.getD b 0
            treeBlock 0 4 (fun op =>
              forceW (binOp mask op x y) (fun z =>
                Nat.beq z 0 || ws.contains z ||
                  treeBlock 0 4 (fun keep =>
                    let keepA := Nat.beq (keep &&& 1) 1
                    let keepB := Nat.beq ((keep >>> 1) &&& 1) 1
                    let newLen := n - 1 + (if keepA then 1 else 0) + (if keepB then 1 else 0)
                    Nat.blt fuel newLen ||
                      forceWs (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))) (fun ws' =>
                        let ch := (fuel - 1, ws', (z, x, y) :: hist)
                        dagLocal mask goal bounds ch || ref (makeToken a b op keep) ch))))))))

def dagCheckNode (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some st => dagCheckChildren mask goal bounds (dagRef count states links (i + 1)) st

def dagCheckRoots (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (stock : List Nat) (fuel : Nat) : Bool :=
  treeBlock 0 (2 ^ stock.length) (fun token =>
    forceWs (subsetWords stock token) (fun ws =>
      let st := (fuel, ws, [])
      dagLocal mask goal bounds st || ref token st))

theorem getElem_index_lt {l : List Nat} {x : Nat} (hx : x ∈ l) :
    ∃ i < l.length, l.getD i 0 = x := by
  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hx
  refine ⟨i, hi, ?_⟩
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, heq]

theorem list_len_child {x y z : Nat} {ws : List Nat} {keepA keepB : Bool}
    (nd : ws.Nodup) (hx : x ∈ ws) (hy : y ∈ ws) (hxy : x ≠ y) (hz : z ∉ ws) :
    (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))).length =
      ws.length - 1 + (if keepA then 1 else 0) + (if keepB then 1 else 0) := by
  have nd' : (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))).Nodup :=
    insertSorted_nodup (fun hm => hz (dropVal_mem.mp (dropVal_mem.mp hm).1).1) (dropVal_nodup (dropVal_nodup nd))
  have h1 := List.toFinset_card_of_nodup nd'
  have h2 := List.toFinset_card_of_nodup nd
  have hset : (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))).toFinset =
      insert z (dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset)) := by
    ext w
    simp only [List.mem_toFinset, insertSorted_mem, Finset.mem_insert, ← dropVal_toFinset]
  rw [hset] at h1
  have hz' : z ∉ dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset) :=
    fun hm => hz (List.mem_toFinset.mp (dropIf_subset _ _ _ (dropIf_subset _ _ _ hm)))
  rw [Finset.card_insert_of_notMem hz'] at h1
  set T := dropIf (!keepB) y ws.toFinset
  have hxb : x ∈ T := by
    unfold T dropIf; split
    · exact Finset.mem_erase.mpr ⟨hxy, List.mem_toFinset.mpr hx⟩
    · exact List.mem_toFinset.mpr hx
  have hcb : T.card = ws.toFinset.card - (if keepB then 0 else 1) := by
    unfold T dropIf; cases keepB
    · have := Finset.card_erase_add_one (List.mem_toFinset.mpr hy); simp; omega
    · simp
  have hca : (dropIf (!keepA) x T).card = T.card - (if keepA then 0 else 1) := by
    unfold dropIf; cases keepA
    · have := Finset.card_erase_add_one hxb; simp only [Bool.not_false, Bool.false_eq_true, ite_true, ite_false]; omega
    · simp
  have hlen2 : 2 ≤ ws.toFinset.card := by
    have hsub : ({x, y} : Finset Nat) ⊆ ws.toFinset := by
      intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
      · exact List.mem_toFinset.mpr hx
      · rw [Finset.mem_singleton.mp hw]; exact List.mem_toFinset.mpr hy
    have hpair : ({x, y} : Finset Nat).card = 2 := Finset.card_pair hxy
    have := Finset.card_le_card hsub; omega
  rw [← h1, hca, hcb, h2]
  cases keepA <;> cases keepB <;> simp <;> omega

theorem dagAllNodes {mask goal fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {links : Nat → Nat → Option Nat}
    (hgm : Masked mask goal) (hknown : KnownBin bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1) (snd : stock.Nodup)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNode mask goal bounds count
      (dagTrace mask stock fuel forest) links i = true) :
    ∀ cap i st, i < count → dagTrace mask stock fuel forest i = some st →
      st.1 = cap → ∀ k, k ≤ cap → ¬LiveBin mask goal k st.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i st hi htr hcap k hk hlive
    obtain ⟨rem, ws, hist⟩ := st
    dsimp only at hcap hlive
    have nd : ws.Nodup := dagTrace_nodup snd htr
    have hchk := hnodes i (Nat.zero_le i) hi
    unfold dagCheckNode at hchk
    rw [htr] at hchk
    unfold dagCheckChildren at hchk
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq] at hchk
    obtain ⟨hnohit, hstep⟩ := hchk
    generalize hS : ws.toFinset = S at hlive
    cases hlive with
    | done =>
      have hgm' : goal ∈ ws := List.mem_toFinset.mp (hS.symm ▸ Finset.mem_singleton_self goal)
      have hc : ws.contains goal = true := List.contains_iff_mem.mpr hgm'
      rw [hc] at hnohit; exact Bool.noConfusion hnohit
    | @step k' _ a0 b0 op0 ha0 hb0 hab0 _ _ hop0 hz0 hf0 keepA0 keepB0 tail0 =>
      rw [← hS] at ha0 hb0 hf0 tail0
      have hrem_pos : rem ≠ 0 := by omega
      rcases hstep with hrem0 | ⟨hn17, hblock⟩
      · exact hrem_pos hrem0
      · have haM : a0 ∈ ws := List.mem_toFinset.mp ha0
        have hbM : b0 ∈ ws := List.mem_toFinset.mp hb0
        obtain ⟨ia0, hia0, hea0⟩ := getElem_index_lt haM
        obtain ⟨ib0, hib0, heb0⟩ := getElem_index_lt hbM
        have hiab_ne : ia0 ≠ ib0 := fun heq => hab0 (hea0.symm.trans (heq ▸ heb0))
        have ⟨a, b, op, keepA, keepB, ha_lt, hab_lt, hb_lt, hop_lt, hax, hby, hzeq, htail⟩ :
            ∃ a b op keepA keepB, a < ws.length ∧ a < b ∧ b < ws.length ∧ op < 4 ∧
              ws.getD a 0 = (if ia0 < ib0 then a0 else b0) ∧
              ws.getD b 0 = (if ia0 < ib0 then b0 else a0) ∧
              binOp mask op (ws.getD a 0) (ws.getD b 0) = binOp mask op0 a0 b0 ∧
              LiveBin mask goal k' (insert (binOp mask op (ws.getD a 0) (ws.getD b 0))
                (dropIf (!keepA) (ws.getD a 0) (dropIf (!keepB) (ws.getD b 0) ws.toFinset))) := by
          by_cases hlt : ia0 < ib0
          · exact ⟨ia0, ib0, op0, keepA0, keepB0, hia0, hlt, hib0, hop0,
              by simp only [hlt, ite_true]; exact hea0,
              by simp only [hlt, ite_true]; exact heb0,
              by rw [hea0, heb0], by rw [hea0, heb0]; exact tail0⟩
          · obtain ⟨op1, hop1, hopEq⟩ := binOp_comm mask op0 a0 b0 hop0
            have hswap : dropIf (!keepB0) b0 (dropIf (!keepA0) a0 ws.toFinset) =
                dropIf (!keepA0) a0 (dropIf (!keepB0) b0 ws.toFinset) := by
              ext w; simp only [dropIf]; cases keepA0 <;> cases keepB0 <;> simp [Finset.mem_erase, and_left_comm]
            exact ⟨ib0, ia0, op1, keepB0, keepA0, hib0, by omega, hia0, hop1,
              by simp only [hlt, ite_false]; exact heb0,
              by simp only [hlt, ite_false]; exact hea0,
              by rw [hea0, heb0, hopEq],
              by rw [hea0, heb0, ← hopEq, hswap]; exact tail0⟩
        set x := ws.getD a 0
        set y := ws.getD b 0
        set z := binOp mask op x y
        set keep := (if keepA then 1 else 0) + (if keepB then 2 else 0)
        have hkeep_lt : keep < 4 := by cases keepA <;> cases keepB <;> simp [keep]
        have hkA : Nat.beq (keep &&& 1) 1 = keepA := by cases keepA <;> cases keepB <;> decide
        have hkB : Nat.beq ((keep >>> 1) &&& 1) 1 = keepB := by cases keepA <;> cases keepB <;> decide
        have hkA' : (keep &&& 1 = 1) ↔ keepA = true := by cases keepA <;> cases keepB <;> decide
        have hkB' : ((keep >>> 1) &&& 1 = 1) ↔ keepB = true := by cases keepA <;> cases keepB <;> decide
        have hA := treeBlock_at hblock (Nat.zero_le a) ha_lt
        have hB := treeBlock_at hA (by omega : a + 1 ≤ b) hb_lt
        have hO := treeBlock_at hB (Nat.zero_le op) hop_lt
        simp only [forceW_eq, Bool.or_eq_true, Nat.beq_eq] at hO
        have hznz : z ≠ 0 := hzeq.symm ▸ hz0
        have hznm : ws.contains z = false := by
          cases h : ws.contains z
          · rfl
          · exact absurd (List.mem_toFinset.mpr (List.contains_iff_mem.mp h)) (hzeq.symm ▸ hf0)
        rcases hO with (hz' | hcm) | hK
        · exact hznz hz'
        · rw [hznm] at hcm; exact Bool.noConfusion hcm
        · have hKe := treeBlock_at hK (Nat.zero_le keep) hkeep_lt
          simp only [hkA, hkB, hkA', hkB', forceWs_eq, Bool.or_eq_true, Nat.blt_eq] at hKe
          set ws' := insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))
          have hxM : x ∈ ws := by simp only [x, hax]; split; exact haM; exact hbM
          have hyM : y ∈ ws := by simp only [y, hby]; split; exact hbM; exact haM
          have hxy : x ≠ y := by simp only [x, y, hax, hby]; split; exact hab0; exact hab0.symm
          have hzNotW : z ∉ ws := fun hm => by
            have := List.contains_iff_mem.mpr hm; rw [hznm] at this; exact Bool.noConfusion this
          have hnd' : ws'.Nodup :=
            insertSorted_nodup (fun hm => hzNotW (dropVal_mem.mp (dropVal_mem.mp hm).1).1) (dropVal_nodup (dropVal_nodup nd))
          have hset' : ws'.toFinset = insert z (dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset)) := by
            ext w; simp only [ws', List.mem_toFinset, insertSorted_mem, Finset.mem_insert, ← dropVal_toFinset]
          have hlive' : LiveBin mask goal k' ws'.toFinset := by rwa [hset']
          have hlen' := list_len_child (z := z) (keepA := keepA) (keepB := keepB) nd hxM hyM hxy hzNotW
          have hcard' : ws'.length ≤ rem := by
            have := liveBin_card_le hlive'
            rw [List.toFinset_card_of_nodup hnd'] at this; omega
          rcases hKe with hwide | hloc | href
          · change ws'.length = _ at hlen'; rw [← hlen'] at hwide; omega
          · have hopen := dagLocal_open (state := (rem - 1, ws', (z, x, y) :: hist)) hgm hknown hsub hnd' (k := k') (by omega) hlive'
            rw [hopen] at hloc; exact Bool.noConfusion hloc
          · unfold dagRef at href
            split at href
            · contradiction
            · rename_i dest _
              simp only [Bool.and_eq_true, Nat.blt_eq] at href
              obtain ⟨hdest, hst⟩ := href
              cases htr2 : dagTrace mask stock fuel forest dest with
              | none => rw [htr2] at hst; contradiction
              | some saved =>
                rw [htr2] at hst
                simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hst
                obtain ⟨hfEq, hwEq⟩ := hst
                have hbelow : rem - 1 < cap := by omega
                exact ih (rem - 1) hbelow dest saved hdest htr2 hfEq k' (by omega) (hwEq ▸ hlive')

theorem lowerDag {mask goal fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {links : Nat → Nat → Option Nat}
    (hgm : Masked mask goal) (hgnz : goal ≠ 0)
    (hcs : stock.all (fun w => Nat.beq (canon mask w) w) = true)
    (snd : stock.Nodup)
    (hknown : KnownBin bounds) (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hroots : dagCheckRoots mask goal bounds
      (dagRef count (dagTrace mask stock fuel forest) links 0) stock fuel = true)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNode mask goal bounds count
      (dagTrace mask stock fuel forest) links i = true) :
    LowerBin mask stock goal (fuel + 1) := by
  intro vs hbuild hhit
  by_contra! hlt
  have hcs' : ∀ w ∈ stock, canon mask w = w := fun w hw =>
    Nat.beq_eq.mp (List.all_eq_true.mp hcs w hw)
  obtain ⟨k, S, hk, hSsub, hlive⟩ := extractLiveBin hgnz hcs' hbuild hhit
  obtain ⟨tok, htok, hteq⟩ := exists_subsetToken stock S
  rw [Finset.inter_eq_left.mpr hSsub] at hteq
  have hchk := treeBlock_at hroots (Nat.zero_le tok) htok
  simp only [forceWs_eq, Bool.or_eq_true] at hchk
  have hnd : (subsetWords stock tok).Nodup := subsetWords_nodup snd tok
  have hlive' : LiveBin mask goal k (subsetWords stock tok).toFinset := by rwa [hteq]
  rcases hchk with hloc | href
  · have hopen := dagLocal_open (state := (fuel, subsetWords stock tok, [])) hgm hknown hsub hnd (k := k) (by omega) hlive'
    rw [hopen] at hloc; exact Bool.noConfusion hloc
  · unfold dagRef at href
    split at href
    · contradiction
    · rename_i dest _
      simp only [Bool.and_eq_true, Nat.blt_eq] at href
      obtain ⟨hdest, hst⟩ := href
      cases htr : dagTrace mask stock fuel forest dest with
      | none => rw [htr] at hst; contradiction
      | some saved =>
        rw [htr] at hst
        simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hst
        obtain ⟨hfEq, hwEq⟩ := hst
        exact dagAllNodes hgm hknown hsub snd hnodes fuel dest saved hdest htr hfEq k (by omega) (hwEq ▸ hlive')

def unpack (data width idx : Nat) : Nat :=
  (data >>> (idx * width)) &&& ((1 <<< width) - 1)

def unpackForest (data pBits tBits : Nat) : Nat → Nat × Nat := fun i =>
  let w := pBits + tBits
  let code := unpack data w i
  (code >>> tBits, code &&& ((1 <<< tBits) - 1))

def unpackLinks (index data idxW sizeBits tokBits destBits steps : Nat) : Nat → Nat → Option Nat :=
  fun parent tok =>
    let entry := unpack index idxW parent
    let sz := entry &&& ((1 <<< sizeBits) - 1)
    let off := entry >>> sizeBits
    let w := tokBits + destBits
    (Nat.rec (motive := fun _ => Nat → Nat → Option Nat) (fun _ _ => none)
      (fun _ next lo hi =>
        if Nat.blt lo hi then
          let mid := (lo + hi) / 2
          let code := unpack data w mid
          let key := code &&& ((1 <<< tokBits) - 1)
          if Nat.beq tok key then some (code >>> tokBits)
          else if Nat.blt tok key then next lo mid else next (mid + 1) hi
        else none) steps) off (off + sz)

def isBinary (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true

def binaryCost (gs : List Gate) : Nat := (gs.filter isBinary).length

def legal (g : Gate) : Prop :=
  (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def evalBit (k : Nat) (w : Nat) : Bool := w.testBit k

def stepBool (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def actionWord (w : List Nat) (g : Gate) : Nat := match g.op with
  | .not => fullMask ^^^ ((g.inputs.head?.map (fun i => w.getD i 0)).getD 0)
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) fullMask
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0


theorem fullMask_eq : fullMask = 2 ^ 64 - 1 := by decide

theorem fullMask_bit {k : Nat} (hk : k < 64) : fullMask.testBit k = true := by
  rw [fullMask_eq, Nat.testBit_two_pow_sub_one]; simp [hk]

theorem readBit (w : List Nat) (i k : Nat) :
    (w.map (evalBit k)).getD i false = evalBit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), evalBit]

theorem actionWord_spec (w : List Nat) (g : Gate) (hg : legal g) {k : Nat} (hk : k < 64) :
    stepBool (w.map (evalBit k)) g = (w ++ [actionWord w g]).map (evalBit k) := by
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, hcap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at hcap
  have hfm := fullMask_bit hk
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at hcap
  all_goals rcases hop with rfl | rfl | rfl <;>
    simp only [stepBool, List.map_cons, List.map_nil, readBit, List.map_append, actionWord,
      GateOp.eval, List.foldr_cons, List.foldr_nil, List.head?_cons, List.head?_nil,
      List.headD_cons, List.headD_nil, Option.map_some, Option.map_none, Option.getD_some,
      Option.getD_none, List.all_cons, List.all_nil, List.any_cons, List.any_nil, id_eq,
      Bool.and_true, Bool.or_false, evalBit, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor,
      Nat.zero_testBit, hfm, Bool.true_xor]

set_option maxRecDepth 10000 in
def packedNum_0 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaaaaaaaa, 0xaaaaaaaa])
set_option maxRecDepth 10000 in
def packedNum_1 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcccccccc, 0xcccccccc])
set_option maxRecDepth 10000 in
def packedNum_2 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0f0f0, 0xf0f0f0f0])
set_option maxRecDepth 10000 in
def packedNum_3 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00ff00, 0xff00ff00])
set_option maxRecDepth 10000 in
def packedNum_4 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffff0000, 0xffff0000])
set_option maxRecDepth 10000 in
def packedNum_5 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xffffffff])
set_option maxRecDepth 10000 in
def packedNum_6 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55555555, 0x55555555])
set_option maxRecDepth 10000 in
def packedNum_7 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33333333, 0x33333333])
set_option maxRecDepth 10000 in
def packedNum_8 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0f0f, 0xf0f0f0f])
set_option maxRecDepth 10000 in
def packedNum_9 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00ff, 0xff00ff])
set_option maxRecDepth 10000 in
def packedNum_10 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffff, 0xffff])
set_option maxRecDepth 10000 in
def packedNum_11 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x333a3b3, 0xe0e0ecb3])
set_option maxRecDepth 10000 in
def packedNum_12 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa00, 0xa00])
set_option maxRecDepth 10000 in
def packedNum_13 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x200, 0x200])
set_option maxRecDepth 10000 in
def packedNum_14 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x800, 0x200])
set_option maxRecDepth 10000 in
def packedNum_15 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa00, 0xaa00])
set_option maxRecDepth 10000 in
def packedNum_16 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2200, 0x2200])
set_option maxRecDepth 10000 in
def packedNum_17 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa000a00, 0xa000a00])
set_option maxRecDepth 10000 in
def packedNum_18 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2000200, 0x2000200])
set_option maxRecDepth 10000 in
def packedNum_19 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2000200, 0x800])
set_option maxRecDepth 10000 in
def packedNum_20 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x22000000, 0x22000000])
set_option maxRecDepth 10000 in
def packedNum_21 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2000000, 0x2000000])
set_option maxRecDepth 10000 in
def packedNum_22 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x20000000, 0x2000000])
set_option maxRecDepth 10000 in
def packedNum_23 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa000000, 0xaa000000])
set_option maxRecDepth 10000 in
def packedNum_24 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa000000, 0xa000000])
set_option maxRecDepth 10000 in
def packedNum_25 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa8000000, 0xa000000])
set_option maxRecDepth 10000 in
def packedNum_26 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x22002200, 0x22002200])
set_option maxRecDepth 10000 in
def packedNum_27 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x20000000, 0x2000200])
set_option maxRecDepth 10000 in
def packedNum_28 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x88008800, 0x88008800])
set_option maxRecDepth 10000 in
def packedNum_29 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8000800, 0x8000800])
set_option maxRecDepth 10000 in
def packedNum_30 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8800, 0x8800])
set_option maxRecDepth 10000 in
def packedNum_31 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x88000800, 0x8000000])
set_option maxRecDepth 10000 in
def packedNum_32 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa00aa00, 0xaa00aa00])
set_option maxRecDepth 10000 in
def packedNum_33 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa8000800, 0xa000200])
set_option maxRecDepth 10000 in
def packedNum_34 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8130000f, 0xb0081700, 0x81f0081, 0x27008230, 0x82b008, 0x8330082f, 0xb0083700, 0x83f0083, 0x27009230, 0x92b009, 0x9330092f, 0xb0093700, 0x93f0093, 0x3300a310, 0xa3700a, 0xa3b00a39, 0xe00a3f00, 0x11250103, 0x3f011330, 0x123e011, 0x84301341, 0x801a4001, 0x212d01a4, 0x4f021430, 0x224a021, 0x93e02833, 0x102a3602, 0x302302b4, 0x25030240, 0x302c030, 0x2f0302d, 0xe0303d03, 0x303f0303, 0x47030430, 0x304b030, 0x1350304f, 0x70314303, 0x314b0314, 0x430314f0, 0x324b032, 0x34303341, 0xb0334903, 0x38430334, 0x300384b0, 0x393c039, 0xb4803b40, 0x40401e03, 0x404c0404, 0x430413d0, 0x4147041, 0x14f0414b, 0xb0484304, 0x492b0484, 0x4b049430, 0x4a47049, 0xb4104a4f, 0x904b4304, 0x4b4b04b4, 0x450503e0, 0x5237051, 0x2490523f, 0x10534905, 0x5a4105a3, 0x4d0603e0])
set_option maxRecDepth 10000 in
def packedNum_35 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x6341061, 0x92f06927, 0x80693406, 0x6a390693, 0x3106a490, 0x783d078, 0xb400794a, 0x407b4807, 0x80150801, 0x19080180, 0x8144080, 0x8250814c, 0x50882908, 0x90190901, 0x410913e0, 0x984d098, 0x190a015, 0x10a13e0a, 0xb0270a34, 0x260b02b0, 0xb12a0b1, 0x23d0b12b, 0xf0b23e0b, 0xb8250b23, 0x240b8290, 0xb9280b9, 0x4d0c041, 0xb0c8270c, 0xca3e0c82, 0x290d0250, 0xd8350d0, 0x310d839, 0x40e82c0e, 0x8361002, 0x40133581, 0x15831153, 0x83c16136, 0x71703316, 0x703b1703, 0x3d1703f1, 0x17842178, 0x84a17846, 0xf1784e17, 0x82311802, 0x421883d1, 0x1884e188, 0x9351892a, 0x918b4118, 0xac5018b4, 0x2c1ac581, 0x1b03c1b0, 0x1541b04c, 0xc1c02c1b, 0xc04c1c03, 0x3c1c15c1, 0x1d03d1d0, 0x5c1d142, 0x81f0441e, 0xf8241f24, 0x241f8281, 0x1f9281f9, 0x2820024, 0x82012420, 0x24c2012])
set_option maxRecDepth 10000 in
def packedNum_36 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x36208362, 0x2093a209, 0xb4d20a3a, 0x82113420, 0x18362123, 0x3a219362, 0x22134219, 0xa4c2284c, 0xc2304c22, 0x714a2324, 0x542784c2, 0x2884c27a, 0x1829248, 0xc2b1342b, 0xb8182b14, 0x262b9342, 0x2d02a2d0, 0x2352d12a, 0x82d24d2d, 0xd9282d82, 0x2a2e0262, 0x2e2352e0, 0x452e828, 0xd2f1352f, 0xf1492f13, 0x412f84c2, 0x3004c2fb, 0x83430258, 0x83093430, 0x124e3093, 0x26320293, 0x3304d329, 0xb4833b49, 0x43502834, 0x70293524, 0x1537a4a3, 0x3e132388, 0x293e83e, 0x1409323f, 0x103e40b4, 0x29413414, 0x42039418, 0xa4e42829, 0x94323842, 0x334e4323, 0x1b440174, 0x4413f440, 0x81944815, 0x94603544, 0x98294603, 0x3c4993e4, 0x53138518, 0x3405502c, 0xc5692656, 0xd04c5903, 0x385f9225, 0x68824682, 0x2469144, 0x86f1446a, 0x424c7412, 0x40792407, 0x79948793, 0x94c7a028, 0x87b2397a])
set_option maxRecDepth 10000 in
def packedNum_37 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x60388034, 0x3886b408, 0x89926890, 0x1248992a, 0x48b84c8a, 0xc93c9382, 0x9])
set_option maxRecDepth 10000 in
def packedNum_38 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_34, packedNum_35, packedNum_36, packedNum_37])
set_option maxRecDepth 10000 in
def packedNum_39 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x801d0001, 0x408480d9, 0x7029284a, 0x48129017, 0x6305a90a, 0xfa71e0a3, 0x47008450, 0x92c62390, 0x450949c2, 0x1509298, 0x5658b0b1, 0xb399032f, 0x6866920c, 0xde09ba13, 0x38006f84, 0xe109c01, 0x3880710, 0x84e209c4, 0x81390071, 0x284e501c, 0xd0239847, 0x7610ea11, 0x9ee33c0e, 0x48180fa4, 0x1a0a040c, 0x84841905, 0x51a20543, 0x7068c111, 0x21123e24, 0x4988918d, 0x12f4a545, 0x34f0e9c1, 0x89461a86, 0x6252c0a4, 0x6814d029, 0x9c05342a, 0xa7094e02, 0x2a425404, 0x2ab09541, 0x2b22560, 0x84ad8d5b, 0x2c0057, 0x9c6b01d6, 0x7012d465, 0x5e88b921, 0x18122fc3, 0x26242c29, 0x158c2314, 0x16546c8, 0xd09990b3, 0x3826700c, 0xd0899e1b, 0xb4c068c6, 0xd481a61, 0x35206a4, 0x40d481a9, 0x9035206a, 0xa84d485a, 0xae235826, 0x6d40d90d, 0x5b5236a0, 0x36f88dc9, 0xa1c53384, 0x6674c0e5])
set_option maxRecDepth 10000 in
def packedNum_40 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xe01d91ba, 0xb867700e, 0xf219e213, 0x3d427a80, 0xef601ec0, 0x3e667b0, 0xcafc89f9, 0x40007e, 0x100020, 0x40008, 0x80010002, 0x20004000, 0x8003000, 0x86010402, 0x41808100, 0x18603040, 0x8181010, 0x3820514, 0x410081c3, 0x30406080, 0xc140824, 0xc105820a, 0xb0c16082, 0x34106060, 0xd041a08, 0x83830686, 0x210041e1, 0x18401080, 0x82110420, 0x20844108, 0x88211042, 0x22084410, 0x8821104, 0x42218441, 0x10a06121, 0x42a1854, 0xc10b0616, 0x8042e185, 0x6010c021, 0x18043008, 0x86430c06, 0x21a04340, 0x86810d0, 0x21a0434, 0x4286810d, 0xe821c0c3, 0x3c187430, 0xf821f04, 0x43e087c1, 0x30f8e1f0, 0x14461888, 0x5130a24, 0xa0c5408a, 0xac115822, 0x2c0c5618, 0x8b411682, 0x22f145a2, 0x8c41188, 0x86310462, 0x608c8318, 0x98233046, 0x6618cc11, 0x1a86340c, 0x46c18d81])
set_option maxRecDepth 10000 in
def packedNum_41 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x91b86370, 0xc7818e0, 0xc51f063d, 0x10c8208f, 0xc321064, 0x45048819, 0x91412282, 0x245048a0, 0x9141228, 0x8245048a, 0xc1914322, 0x38247048, 0x8e091c12, 0x23824704, 0x48e091c1, 0x12382470, 0x48e091c, 0xc1238247, 0x70c8e091, 0x20324024, 0x49049209, 0x2])
set_option maxRecDepth 10000 in
def packedNum_42 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_39, packedNum_40, packedNum_41])
set_option maxRecDepth 10000 in
def packedNum_43 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8130000f, 0xb0101700, 0x201f0181, 0x27028230, 0x382b030, 0x8330402f, 0xb0503704, 0x603f0583, 0x27069230, 0x792b071, 0x9330812f, 0xb0913708, 0xa13f0993, 0x330aa310, 0xba370b2, 0xa3b0c239, 0xe0d23f0c, 0xe1250d83, 0x3f0e9330, 0xfa3e0f1, 0x1110341, 0x108430e, 0x1a481124, 0x431212d1, 0x1314f129, 0x2913a4a, 0xe1403312, 0x52361493, 0x2315b411, 0x16824160, 0x82c17025, 0xf1802d17, 0x903d1882, 0x3f1983e1, 0x1a8431a0, 0x84b1b047, 0x31c04f1b, 0x412f0e92, 0x3d1c9351, 0x1a13f191, 0x9471d143, 0xf1e14b1d, 0xf2431e94, 0x411fa4b1, 0x20b43203, 0xb4b21349, 0xd1c82121, 0x20431983, 0x302284b2, 0x2393c231, 0xb4824340, 0x42501e24, 0x604c2584, 0x432693d2, 0x27947271, 0x94f2814b, 0x10f01328, 0xa0331903, 0x43268391, 0x2984b290, 0x9432a12b, 0xd2b14b2a, 0x523e1923, 0x471a23f2])
set_option maxRecDepth 10000 in
def packedNum_44 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2c24f2ba, 0x3432cb41, 0xb2db492d, 0xe83e2e34, 0x2b109272, 0x1d133129, 0x13b22137, 0x52913f27, 0xfa372f14, 0x493023f2, 0x3134930a, 0x82b1d823, 0x12f03127, 0x224131a3, 0x333283e3, 0x229371e1, 0x93f2813b, 0x13314d29, 0x301b33b4, 0x2b1e8231, 0x33049288, 0x92f34127, 0x83513434, 0x62393593, 0x1d36a493, 0x37031150, 0x8433783d, 0xa3404f2f, 0x8b403814, 0x14393483, 0x3a015398, 0x193a818, 0xc3b9443b, 0xf8113c14, 0x293c8250, 0x300433d0, 0x8153484f, 0x33e0193d, 0xa83f1f03, 0x413e93e2, 0x3f84d3f0, 0x81940015, 0x31382940, 0xb03f1f83, 0x3e308412, 0x38236411, 0x1341b41, 0x71581f10, 0x282b4202, 0x3f200334, 0x431262c8, 0x12b4392a, 0xe44a3d44, 0x5a3f4523, 0x29460254, 0x20833468, 0x8452d03f, 0x43384931, 0x79284712, 0x48419494, 0x45b4944b, 0x84d48041, 0x74534c48, 0x982b4902])
set_option maxRecDepth 10000 in
def packedNum_45 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3f210334, 0x44a3d2d8, 0xa3f4a23e, 0x94a82545, 0x18334b02, 0x412e03f2, 0x3684d310, 0xb4144b40, 0x94b83545, 0xa34c4c03, 0x2c4c8314, 0x4c84c4d0, 0x364d824, 0x84d0244e, 0xe9414eb5, 0x314f3404, 0x4d93c4f8, 0x14c50136, 0xc5083c4f, 0x10334c84, 0x3b518375, 0x5283f520, 0x3d5082d, 0x65384253, 0x484a5404, 0x3d5504e5, 0x50823531, 0x2315582f, 0xe5683d56, 0x70425583, 0x2a5784e5, 0x58935581, 0x3415693d, 0x559b4959, 0x682d5302, 0x505582c5, 0x5ac585a4, 0x83c5b02c, 0x45c04c5b, 0x713c5393, 0x245c9545, 0x5c840540, 0x83c5d02c, 0x45e04c5d, 0xe95c5493, 0x2c550245, 0x5e858578, 0x3c5882d, 0x25f83d5f, 0x10346014, 0x445c14c5, 0x51824602, 0x346085c, 0x45e14c52, 0x10445282, 0x2461a486, 0x62828620, 0x92863124, 0x86402463, 0x51246482, 0x4c659286, 0x5602c662, 0x8365902d, 0x65a04d66])
set_option maxRecDepth 10000 in
def packedNum_46 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x793a6713, 0x3a5a14d6, 0x68b4d682, 0x13869134, 0x869a385b, 0x982d68c5, 0x4d6a0365, 0x6a9365a8, 0x94d6b13a, 0x468b4d5a, 0xd1386b93, 0x4c68c505, 0x601306c0, 0x4c6ca4c, 0x36da4c6d, 0xd83b6c83, 0x345082d6, 0x6e14a5f0, 0x2546e84c, 0x6105c6f, 0xf84c6f14, 0x446e24c6, 0x70248608, 0x346d034, 0x86e1486c, 0x11347081, 0x187194c7, 0x72934720, 0x82a73026, 0xa5a04173, 0x4a357412, 0x4d7524d7, 0x758285a3, 0x45876128, 0xa7682675, 0xa8417702, 0x4d77a355, 0x5ab4d752, 0x45078028, 0x95c03175, 0x88456e83, 0x3d791357, 0x7a149799, 0xb4977a49, 0xc7883e77, 0xf13a7a84, 0x3c7b3416, 0x7b84c790, 0x8347c258, 0x47984c7c, 0xd9387d13, 0x397a04e7, 0x7e24e4e9, 0x84e7c346, 0x17e82977, 0xb04166b4, 0x417f1267, 0x66b4166a, 0x8395e031, 0x17f84d6f, 0x4b4174a4, 0x447f83e7, 0x803497a8, 0xb487484e])
set_option maxRecDepth 10000 in
def packedNum_47 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x48102880, 0x182381a4, 0x497002b6, 0x6a249800, 0x296a349, 0xd6a34982, 0xf92d4f82, 0x1582a4a4, 0x82831830, 0x427c041, 0xe7d9427d, 0x30328114, 0x32839326, 0x8403e628, 0x93e63932, 0x96282170, 0x183d8482, 0x32650327, 0x83236851, 0x83285b41, 0x28603e64, 0x213e6593, 0x2186b417, 0x87029648, 0x4166031, 0x9858157e, 0x78398681, 0x42880298, 0x7304e670, 0xa4e8823e, 0x566b4288, 0x484e8803, 0x42881357, 0x7394e679, 0xa3989238, 0x78a34e89, 0xb01b8a81, 0x33890298, 0x7403f680, 0x158b93f, 0x98c8198c, 0x88258983, 0x358a0298, 0x8d8398d0, 0x4d68841, 0x96903275, 0xe84588b4, 0x3e5b1327, 0x7e945759, 0x34987a49, 0xf698238a, 0xe0297602, 0x4e6a8428, 0x8e93e768, 0x24e8e23e, 0x56a3428d, 0x784e8e03, 0x428e1357, 0x7714e6b1, 0x8328db4e, 0xd8d3416b, 0xd1328204, 0x4d7813e5, 0x8db41821])
set_option maxRecDepth 10000 in
def packedNum_48 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x9388f03c, 0xc8f03c8f, 0xb409002, 0x269083d9, 0x90024911, 0x84c9183c, 0x49082c90, 0x204c8f02, 0x22920449, 0x9182c929, 0x2388f824, 0x89382493, 0x41449313, 0x4c948249, 0x94340942, 0x3c95144, 0xc9592895, 0x58289624, 0x48960289, 0x95038963, 0x34096a40, 0x89794897, 0x894c9802, 0x3197a449, 0x9923996a, 0x4c9683c, 0xc9783c97, 0x884c9803, 0x48992489, 0x9903c99b, 0x8249984c, 0x88f9308f, 0xab409a03, 0x249a84c9, 0x9b0389a1, 0x12a9b926, 0xe931329c, 0xc9249593, 0x389614c9, 0x9d04c9b8, 0x8389c138, 0x9a84c9c, 0xb1349404, 0x289d8249, 0x9e13c9d8, 0x9e028])
set_option maxRecDepth 10000 in
def packedNum_49 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_43, packedNum_44, packedNum_45, packedNum_46, packedNum_47, packedNum_48])
set_option maxRecDepth 10000 in
def packedNum_50 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x22220000, 0x22220000])
set_option maxRecDepth 10000 in
def packedNum_51 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2020000, 0x2020000])
set_option maxRecDepth 10000 in
def packedNum_52 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x220000, 0x220000])
set_option maxRecDepth 10000 in
def packedNum_53 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x20000000, 0x2020000])
set_option maxRecDepth 10000 in
def packedNum_54 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x22222222, 0x22222222])
set_option maxRecDepth 10000 in
def packedNum_55 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2020202, 0x2020202])
set_option maxRecDepth 10000 in
def packedNum_56 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x220022, 0x220022])
set_option maxRecDepth 10000 in
def packedNum_57 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2222, 0x2222])
set_option maxRecDepth 10000 in
def packedNum_58 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x20000000, 0x2020200])
set_option maxRecDepth 10000 in
def packedNum_59 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x105c000f, 0x9c041b0, 0xcc042b01, 0xc0437010, 0x43f010e, 0x53f014dc, 0x3f018dc0, 0x20206406, 0x2138084, 0x28e00946, 0x9080a390, 0x280a4602, 0x80a4e029, 0xc460310, 0xc4e03128, 0x4e035080, 0x9039380d, 0x4108102, 0x44f0104e, 0x918113e0, 0x18134204, 0x8134a04d, 0x144204d3, 0x44a05118, 0x42051381, 0xe0553815, 0x6074174, 0x6090181e, 0x9818250, 0xd0182d06, 0x81835060, 0x183d060d, 0x84e06134, 0x46065141, 0xe070e419, 0x74d41c3, 0x75081d3d, 0x5341d4c0, 0xd41d4e07, 0x81e3d078, 0x1e4c0790, 0xe4e07934, 0x26080781, 0x6080d820, 0x8530204, 0x8538214d, 0x51425350, 0xd4254d09, 0x42645098, 0x28410993, 0x93e0a134, 0x390b0d42, 0x60b8d02c, 0xc1042e3, 0xc8f8304d, 0xe434350, 0xd835340d, 0x3c340d4, 0x40440f8e, 0x148104a0, 0x4c115004, 0x41593055, 0x180d05e3, 0xa530664c])
set_option maxRecDepth 10000 in
def packedNum_60 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x53070341, 0xf080141d, 0x842c204, 0x86482151, 0x94c24900, 0x34269309, 0xc29090a1, 0x2b530a94, 0xe930b424, 0xd4c04c2, 0xd0c83d32, 0xcc3c330, 0xd835350d, 0x4c360f4, 0x4c3d130f, 0xc3d930f5, 0x3f530fc4, 0x18d1023c, 0x931064c4, 0xf50d3542, 0x11540434, 0x1d344553, 0x6384d131, 0x3c4e1313, 0x6500d539, 0x550e1403, 0x80e15634, 0xd161345, 0xa1802459, 0x2702c9a4, 0x7d3c9f0f, 0x2])
set_option maxRecDepth 10000 in
def packedNum_61 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_59, packedNum_60])
set_option maxRecDepth 10000 in
def packedNum_62 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb00b0001, 0x2b0c241a, 0x6b616244, 0x4c2d25d8, 0x2d069375, 0x2d2e946, 0x55895605, 0x258095a3, 0x815a0164, 0x6e15a896, 0x97225c05, 0x17a15d8, 0xf897c15f, 0x61818225, 0x2628d862, 0x42650190, 0x9a266059, 0x9a016785, 0x85a62688, 0xb05ac06a, 0x6c89ae26, 0x46e05b61, 0x80708dba, 0xcc47209c, 0x9da0750d, 0x5de3768, 0xb0de6379, 0x7d0df217, 0x27f09fa1, 0xc0811200, 0x121830e0, 0x2182850a, 0xe240871, 0xb8a2a289, 0x8d8a3228, 0x191863a6, 0xa2928248, 0x540938e4, 0xa583950a, 0x82620978, 0x90662198, 0x9a826629, 0x9b826a2, 0x19b866e, 0x7609c8a7, 0x27609d82, 0x827609d8, 0xd827609d, 0x9d827609, 0x9d82760, 0x609d8276, 0x7609d827, 0x27609d82, 0x827609d8, 0xd827609d, 0x9d827609, 0x9d82760, 0x609d8276, 0x7609d827, 0x27609d82, 0x827609d8, 0xd827609d, 0x9d827609, 0x9d82760])
set_option maxRecDepth 10000 in
def packedNum_63 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x609d8276, 0x7609d827, 0x27609d82, 0x67619d8, 0xf067a19e, 0x9f8a7e09, 0xa082820, 0x20a08282, 0x820a0828, 0x2820a082, 0xa08])
set_option maxRecDepth 10000 in
def packedNum_64 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_62, packedNum_63])
set_option maxRecDepth 10000 in
def packedNum_65 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x105c000f, 0x9c081b0, 0xcc102b03, 0xc1837050, 0x203f070e, 0x93f094dc, 0x3f0b8dc2, 0x20d06432, 0xf138384, 0x518352e, 0x8e446381, 0x184e4212, 0x8564a149, 0x34251693, 0x4617108, 0x4e191286, 0x20d49468, 0x1c5386d4, 0xe0a4764e, 0x1387c421, 0xf8853c20, 0x87a3e224, 0x93422391, 0xb4a25d18, 0x3527d389, 0x62810878, 0x2a128a44, 0xe4d4ac4e, 0x538b1421, 0x74bb4e2d, 0xc01e2f0, 0xc8253109, 0xc2a33098, 0x34340b45, 0x6360d4d4, 0x280e8dc3, 0x9134e03d, 0x498e84e3, 0xd86d2a0e, 0x4b13a1f4, 0xf1463b51, 0x54d2f528, 0x323b0c4e, 0xe3d0e4f0, 0x3a134f83, 0xf4d4f84e, 0x509013d3, 0x30514541, 0x90d4d425, 0x16354453, 0xe42468f5, 0x4c259151, 0xe4993522, 0x30d352a4, 0xf074f74e, 0x992c1e2, 0xd8642a4c, 0x4a83a4d0, 0x38463d11, 0x5452f509, 0x4d4f530f, 0x65153941, 0x1c0683c1, 0xd0a88026])
set_option maxRecDepth 10000 in
def packedNum_66 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xd938352, 0x18e4413e, 0x53c483e1, 0x444a5012, 0x93d524d5, 0x4d535145, 0xd558d551, 0x569149e3, 0x9d355e4d, 0x552f4e3, 0xf4fc3510, 0x56041530, 0x64491411, 0x93e59134, 0x195a5396, 0x5170c474, 0x5c0e56c3, 0x114583d, 0x4d9504d4, 0xd169465a, 0x57a365d8, 0x14352309, 0xc41560f5, 0x49251157, 0xe60134a8, 0x61939863, 0x80c4b829, 0xe588352, 0x149c3d63, 0x15c4d461, 0x9536644d, 0x646618d9, 0x38660d18, 0x8681119e, 0x6a521a52, 0xb501a03c, 0xf99c326, 0x31ad2469, 0x1b64c6c5, 0xba346a13, 0xc346b091, 0x4c6c531b, 0x471531c2, 0x71121c83, 0xc0d1cd4c, 0x51cd4c6, 0xb1d53c74, 0x1dd44760, 0xd4327892, 0xc3c760f9, 0x3479901d, 0xc7a531e6, 0x78131ee4, 0xd091f134, 0x531e4347, 0x31ee4c7e, 0x200247f5, 0x64c7f12, 0x54c7b0d2, 0x4c821320, 0xa7409a09, 0x830d6002, 0x50d2103d, 0x132183c8])
set_option maxRecDepth 10000 in
def packedNum_67 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xd1ac2484, 0x99816870, 0x20357206, 0x424890f6, 0x4c870b21, 0x48609224, 0x82071e43, 0x90d21024, 0x9208488, 0x32203483, 0x22c4c8a1, 0x364c8c53, 0x84c82532, 0x4c8f5323, 0x4908f20b, 0x92932463, 0x3931b14c, 0xfa30329, 0xf651358e, 0x2384c954, 0x5d4c9650, 0x134944f2, 0x4c955326, 0x27b93259, 0x8f0fa343, 0x24f64135, 0x5023c4c9, 0x925d4c93, 0x1e4346b0, 0x6a389913, 0x13c9b132, 0x4c6c5327, 0xa99059ee, 0x9b099c41, 0xd0d5fc2a, 0x11278369, 0x522c348a, 0x1c448680, 0x7c387306, 0xc24a08d2, 0x287f121d, 0x4a10e204, 0x6b092893, 0xc4f28c34, 0x967d4c6, 0x92802d91, 0x1e434a40, 0x854c7b8f, 0x83d980d6, 0x3ca54a28, 0xca60b294, 0xa70f2983, 0x2a13c])
set_option maxRecDepth 10000 in
def packedNum_68 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_65, packedNum_66, packedNum_67])
set_option maxRecDepth 10000 in
def packedNum_69 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xa0a])
set_option maxRecDepth 10000 in
def packedNum_70 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x202])
set_option maxRecDepth 10000 in
def packedNum_71 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xa])
set_option maxRecDepth 10000 in
def packedNum_72 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x208])
set_option maxRecDepth 10000 in
def packedNum_73 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xa0a0a0a])
set_option maxRecDepth 10000 in
def packedNum_74 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x2020202])
set_option maxRecDepth 10000 in
def packedNum_75 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xa000a])
set_option maxRecDepth 10000 in
def packedNum_76 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x802])
set_option maxRecDepth 10000 in
def packedNum_77 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a, 0xa0a])
set_option maxRecDepth 10000 in
def packedNum_78 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x202, 0x202])
set_option maxRecDepth 10000 in
def packedNum_79 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa, 0xa])
set_option maxRecDepth 10000 in
def packedNum_80 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x808, 0x208])
set_option maxRecDepth 10000 in
def packedNum_81 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a0a0a, 0xa0a0a0a])
set_option maxRecDepth 10000 in
def packedNum_82 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa000a, 0xa000a])
set_option maxRecDepth 10000 in
def packedNum_83 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2020202, 0x802])
set_option maxRecDepth 10000 in
def packedNum_84 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xaaaa])
set_option maxRecDepth 10000 in
def packedNum_85 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x2222])
set_option maxRecDepth 10000 in
def packedNum_86 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xaa])
set_option maxRecDepth 10000 in
def packedNum_87 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xaaaaaaaa])
set_option maxRecDepth 10000 in
def packedNum_88 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x22222222])
set_option maxRecDepth 10000 in
def packedNum_89 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xaa00aa])
set_option maxRecDepth 10000 in
def packedNum_90 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xa0a0208])
set_option maxRecDepth 10000 in
def packedNum_91 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaaaa, 0xaaaa])
set_option maxRecDepth 10000 in
def packedNum_92 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa, 0xaa])
set_option maxRecDepth 10000 in
def packedNum_93 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaaaa0000, 0xaaaa0000])
set_option maxRecDepth 10000 in
def packedNum_94 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a0000, 0xa0a0000])
set_option maxRecDepth 10000 in
def packedNum_95 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa0000, 0xaa0000])
set_option maxRecDepth 10000 in
def packedNum_96 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa8880000, 0xa0a0000])
set_option maxRecDepth 10000 in
def packedNum_97 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x88888888, 0x88888888])
set_option maxRecDepth 10000 in
def packedNum_98 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8080808, 0x8080808])
set_option maxRecDepth 10000 in
def packedNum_99 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x880088, 0x880088])
set_option maxRecDepth 10000 in
def packedNum_100 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8888, 0x8888])
set_option maxRecDepth 10000 in
def packedNum_101 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x88880808, 0x8080008])
set_option maxRecDepth 10000 in
def packedNum_102 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0000, 0xa0000])
set_option maxRecDepth 10000 in
def packedNum_103 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x880000, 0xa0000])
set_option maxRecDepth 10000 in
def packedNum_104 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa00aa, 0xaa00aa])
set_option maxRecDepth 10000 in
def packedNum_105 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x880008, 0xa0008])
set_option maxRecDepth 10000 in
def packedNum_106 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa8880808, 0xa0a0208])
set_option maxRecDepth 10000 in
def packedNum_107 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8130001f, 0xb0081700, 0x81f0081, 0x37008330, 0x83b008, 0x8430083f, 0x30084f00, 0x9370093, 0x3f0093b0, 0x943009, 0xb430094f, 0xd00b4f00, 0x101e0101, 0x2e0102d0, 0x1034010, 0x4201035, 0x20104e01, 0x105e0105, 0x26011250, 0x115f011, 0x24e01242, 0x90145301, 0x181e0181, 0x4e018420, 0x185f018, 0x94a01946, 0x80195301, 0x1a3901a3, 0x4e01a420, 0x1a5001a, 0xa5201a51, 0x901a5301, 0x1a5e01a5, 0x1e01c530, 0x2026020, 0x4e02042, 0xe0205202, 0x205f0205, 0x2e0212d0, 0x2142021, 0x15f0214e, 0xe0224202, 0x22530224, 0x5f024530, 0x2942028, 0x9520294e, 0x60295e02, 0x2a4a02a4, 0x2402c530, 0x3025030, 0x2c03026, 0xe0302d03, 0x30340302, 0x4d030350, 0x304e030, 0x5e03052, 0x50305f03, 0x315f0314, 0x53032530, 0x385f034, 0x94103940, 0xd0394c03, 0x39530394, 0x5003a4c0])
set_option maxRecDepth 10000 in
def packedNum_108 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3c5203c, 0x260401e, 0xe0402e04, 0x414d0405, 0x530415f0, 0x485f042, 0x93904935, 0x20495304, 0x4b5304b5, 0x5304b5e0, 0x502604c, 0x4e0502e, 0x10505d05, 0x54510525, 0x37059330, 0x593b059, 0x9450593f, 0x90594705, 0x594b0594, 0x4905b470, 0x5b4b05b, 0x1906015, 0xe0614d06, 0x61520614, 0x450615e0, 0x6453062, 0x84d06841, 0x20695306, 0x701406c5, 0x18070150, 0x7019070, 0x1340712e, 0xe0715c07, 0x724d0715, 0x39078350, 0x7953078, 0xa3607a34, 0xe07b5207, 0x7b5f07b5, 0x1507c530, 0x8017080, 0x1b08019, 0xe0814708, 0x814f0814, 0x450815d0, 0x8849088, 0xb5108b49, 0x70903508, 0x90390903, 0x350903b0, 0x9137091, 0x13b09139, 0x90984509, 0x99450984, 0x34099490, 0xc0160a0, 0x3430c04f, 0x40d02c0c, 0xe0340d03, 0x2c0e04c0, 0xf82c0f0, 0x5610054, 0x41103410, 0x18461184])
set_option maxRecDepth 10000 in
def packedNum_109 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x341301c1, 0x14158130, 0x94014238, 0xc1501814, 0x593c1512, 0x4315b481, 0x16b50163, 0xb5816b52, 0xc17a3416, 0x801717b5, 0x4e1814f1, 0x1a13c191, 0x1481aa44, 0x81b14a1b, 0xb24a1b24, 0x381b8341, 0x1c8341c2, 0x3491d452, 0x41f15e1e, 0x28242003, 0x46230442, 0x24a34230, 0x14e25015, 0xf2681825, 0x79432784, 0x3427b432, 0x2805e280, 0x1a28952, 0x32904f29, 0x98342934, 0x4f2985e2, 0x2a9232a8, 0xa432a943, 0xe2ab432a, 0xb3532b05, 0x242b35f2, 0x2c82c2c8, 0x4c2c834, 0x62e8542e, 0xf0242e85, 0x242f0262, 0x2f1262f1, 0x9462f944, 0xc301402f, 0x24c3014, 0x4f303583, 0x3215231a, 0x94d3294c, 0xd3295c32, 0x2b5c3295, 0x3b338373, 0x34834339, 0x5435238, 0x43705637, 0x78263782, 0x34384583, 0x39814391, 0x94c39816, 0xc3994d39, 0x995d3995, 0x4e3a0353, 0x3a8343a3, 0x2383b836, 0xa3fc583c])
set_option maxRecDepth 10000 in
def packedNum_110 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x143fc5, 0x34400184, 0x40154401, 0x83440156, 0x84083840, 0x95a4095, 0x5440a344, 0x40b5640b, 0x94e4214e, 0x342c5942, 0x393b4393, 0x50449384, 0x46234449, 0x94e46815, 0x44794c46, 0x995c4883, 0x4f4a0354, 0x4b84f4a8, 0x34450144, 0xe50a4350, 0x1a345125, 0x38520455, 0x5313a531, 0x94353942, 0x25415e53, 0x60355425, 0x3f560375, 0x56845560, 0x93358034, 0x55a13959, 0xd0155c81, 0x4c5e0345, 0x67a435ea, 0xa4376243, 0xd7ba4f7b, 0xea437c92, 0x5e7fa517, 0x80352801, 0x24e80814, 0x18145181, 0x1a3981a3, 0x54822518, 0x8781e830, 0x34d8883e, 0xc8c1358b, 0xcb4d8ca4, 0x369485c8, 0x9d846960, 0x814a1458, 0xac92da2, 0xad95])
set_option maxRecDepth 10000 in
def packedNum_111 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_107, packedNum_108, packedNum_109, packedNum_110])
set_option maxRecDepth 10000 in
def packedNum_112 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x80190001, 0x4097209c, 0x5852807d, 0x671e1631, 0xd288a810, 0x78e29304, 0x69b0ca49, 0x9e3537e4, 0x887d9064, 0x2521494, 0x8095012a, 0xe0a5444a, 0xc4097892, 0x33026224, 0x4d049985, 0x539026c3, 0x4e869c8, 0x893d027a, 0xe24fc09e, 0x109410a7, 0x8c35104a, 0xa605491a, 0xa9e25344, 0x2a905510, 0x12a8254c, 0x42ac1556, 0x12bc257, 0x8c0b1056, 0x6402c615, 0x5982b209, 0x56802ce1, 0x5a42b40, 0x8d6a0ad4, 0xe05b82b5, 0x8896f12d, 0xe615cc0b, 0xbb017412, 0xaf235d86, 0x6be917c0, 0x3b081604, 0x40c61585, 0x11b22064, 0x506ca019, 0x982b2e16, 0x68cace99, 0x1ac0b504, 0x16b44d68, 0x9b0335e, 0x406e04db, 0xe85ba1b7, 0x7c06f80d, 0xdf89be0b, 0x38617044, 0xce205c40, 0x13962714, 0xc4e781cd, 0x303a2273, 0x4c0e981d, 0xd403a617, 0x7504ea01, 0x1db3bac5, 0x37880f10, 0x5e51bc4, 0xa17a48f4])
set_option maxRecDepth 10000 in
def packedNum_113 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x801ee13d, 0xe017c00f, 0xf981f113, 0x3e807cc2, 0x2fb01f41, 0xbee17d8, 0x86fc85f8, 0x103fa47e, 0x8100860, 0x20c0408, 0x81030186, 0x6071c0a2, 0x182c3050, 0xe0d0c18, 0x5844f07, 0xe861d043, 0x3e687830, 0x1502252c, 0x45418a81, 0x915822b0, 0x45e38ac, 0xc1190632, 0x31c6608c, 0xe811b123, 0x3b0c7418, 0x8f011e02, 0x23c04780, 0x8f011e0, 0x23c0478, 0x808f011e, 0xe023c047, 0x7808f011, 0x1e023c04, 0x47a08f03, 0x11e823d0, 0x47a08f4, 0x411e823d, 0xd047a08f, 0xf411e823, 0x3d047a08, 0x8f411e82, 0x23d047a0, 0x8f411e8, 0x823d047a, 0xa08f411e, 0xe823d047, 0x7a18f411, 0x1f023e04, 0x47c08f81, 0x11f023e0, 0x47c08f8, 0x851f023e, 0xc8008f, 0x4120824, 0x410c8209, 0x90832102, 0xa450c862, 0x19307231, 0x8a501c9e, 0xa0954129, 0xa825504a, 0xaa095412, 0x2a825504, 0xcae09545])
set_option maxRecDepth 10000 in
def packedNum_114 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x12c02570, 0x4b00960, 0x412c0658, 0xa14b2196, 0x7012e025, 0x5c0cb809, 0x97412e82, 0x25d04ba0, 0x97412e8, 0x825d04ba, 0xa097412e, 0xf025d0cb, 0xbc197812, 0x30025f0c, 0x4c009801, 0x13002600, 0x4c00980, 0x1300260, 0x4c0098, 0x80330026, 0x6104c209, 0x98413082, 0x66104c20, 0x19883308, 0x82640cc6, 0xa0994132, 0x2826504c, 0xca099413, 0x32826504, 0x4ca09941, 0x13282650, 0x4ca0994, 0x41328265, 0x50cca099, 0x98533026, 0x6904d019, 0x9a833486, 0x26b04d60, 0x9ac1358, 0x826b04d6, 0x609ac135, 0x5826b04d, 0xd609ac13, 0x35826b04, 0x4d609ac1, 0x135826b0, 0x4d609ac, 0xc135826b, 0xb04d609a, 0xac135826, 0x6b04d609, 0x9ac13582, 0x26b04d60, 0x9ac1358, 0x4d6])
set_option maxRecDepth 10000 in
def packedNum_115 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_112, packedNum_113, packedNum_114])
set_option maxRecDepth 10000 in
def packedNum_116 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8130001f, 0xb0101700, 0x201f0181, 0x37028330, 0x383b030, 0x8430403f, 0x30504f04, 0x61370593, 0x3f0693b0, 0x7943071, 0xb430814f, 0xd0934f08, 0xa01e0981, 0x2e0a82d0, 0xb8340b0, 0x8420c035, 0x20d04e0c, 0xe05e0d85, 0x260e9250, 0x992a0f1, 0x95f0a92d, 0xe102420f, 0x145310a4, 0x120e8111, 0x118190f0, 0x2d1201e, 0x21202e0b, 0x304e1284, 0x2d1385f1, 0x1192e0a1, 0x94a14146, 0x81515314, 0x623915a3, 0x4e16a421, 0x17a50172, 0xa5218251, 0x91925318, 0xa25e19a5, 0x1d1ac531, 0x1b01e098, 0x82611825, 0xe1c0421b, 0xd0521c84, 0x5f1d85e1, 0x99221e0, 0x92d11925, 0x21f12e1e, 0x14e1f94, 0x422095f2, 0x21a4e212, 0xc5322253, 0x61b81522, 0xa8211201, 0x29120260, 0x1f02a1e8, 0x92d2305f, 0x21b12e0a, 0x414e2394, 0x5e249522, 0x25a46251, 0xc532624a, 0x40c82226, 0x78252702, 0x2a280262])
set_option maxRecDepth 10000 in
def packedNum_117 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2882c1c0, 0x82e2902d, 0x52a03429, 0xb04d2a83, 0x522b84e2, 0x2c85e2c0, 0x9262d05f, 0x51f92a12, 0xb14d2d94, 0x532e15f2, 0x2f4532ea, 0x84d2d831, 0x2f85f2b, 0x9413014, 0x4d3114c3, 0x32153319, 0x45032a4c, 0xe33c5233, 0x48263401, 0x5e3502e3, 0x3614d358, 0x2533695f, 0xa1301637, 0xb0412001, 0x5f360492, 0x23931378, 0x93938135, 0x31713d38, 0xb34d3915, 0x523434e2, 0x3a35339b, 0x4533ab5e, 0x60d8223b, 0xd02a3b82, 0x423c02e1, 0x3c84e2c0, 0x15d3d05d, 0x13da513d, 0xf8133e45, 0x1b138170, 0x2301f208, 0x8372e033, 0xf3683b2f, 0xd0513783, 0x373e9333, 0x3f93b3f1, 0x9414013f, 0x74094524, 0x19494114, 0x4d4214b4, 0x39b411a1, 0x34942b47, 0xd43b4b43, 0xc8113d45, 0x19440150, 0x2381d448, 0x2910021, 0xd3e85f21, 0x594e4514, 0x5e461524, 0x47245469, 0xc534524d, 0xd1401547, 0x80412581])
set_option maxRecDepth 10000 in
def packedNum_118 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5f4884d4, 0x471313f0, 0x1534594d, 0x449c5249, 0xa8154a01, 0x194b0184, 0x148254b8, 0x85f2602d, 0x44c12e3f, 0xd15c4c93, 0x4d4d95e4, 0x108114e2, 0x3121819, 0x94e8351c, 0x703d4f03, 0x414005f1, 0x4e149451, 0x2344f953, 0xd50a3650, 0xc34e4534, 0x5e513524, 0x5235f51b, 0x81152c53, 0x7530150d, 0x40195381, 0x1d5481b5, 0x15027248, 0x8432202b, 0xb320472e, 0x904f3704, 0x423d8513, 0x55147461, 0x14f5594e, 0x75695d56, 0xfa4f4924, 0x4156a5d4, 0x570451d0, 0x4d57849, 0x1569511a, 0x83495134, 0x5d58b515, 0x1101356c, 0x81b1a817, 0x12681f22, 0x90352c03, 0x39598375, 0x5a83b5a0, 0x433983d, 0x13b04f2f, 0x61313e05, 0x375b1354, 0x5c1395b9, 0x13d5c93b, 0xf4794351, 0x895d5294, 0x495d0455, 0x5e1455d8, 0x345e949, 0xa5f8165f, 0x4f5f01, 0x1c60b436, 0x6102c5f0, 0x3461834, 0xc6284c62])
set_option maxRecDepth 10000 in
def packedNum_119 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x382c6302, 0x345f8346, 0x64054600, 0x3464856, 0x46083465, 0x60466584, 0x346681c6, 0x67958670, 0x94068238, 0xc6901868, 0xa13c6992, 0x4f6ab486, 0x6aa43680, 0xb506b343, 0x86c3526b, 0x89246cb5, 0x5c6d2346, 0x6e0176db, 0xb486e94f, 0x86f14e6b, 0xf93c6c34, 0x446cb486, 0x6fc5c702, 0x14a70948, 0x86b23871, 0x224a71a4, 0x38728347, 0x6fa50732, 0x83468824, 0x97445273, 0x302474b4, 0x147515e6, 0x75834638, 0x8247512c, 0x47602469, 0x70467684, 0x287405c7, 0x61138750, 0x1577a34, 0xc7894e78, 0x90186514, 0x4f611247, 0x7a143798, 0x2c7ab43, 0xe7b03461, 0xc1527b85, 0x1a668167, 0x7d04f7c8, 0x8247db43, 0xe7e03468, 0x68247e85, 0x1a670166, 0x7f04f758, 0x1437f923, 0x380a4380, 0xb0248134, 0x5e7e02c7, 0x82353818, 0x2482b5f, 0x48382c83, 0xb8248403, 0x347e82c7, 0x8484c818, 0x2c79824])
set_option maxRecDepth 10000 in
def packedNum_120 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x47f0347d, 0x58568505, 0x26860248, 0x7c034868, 0x12480044, 0x48792687, 0xd82c7a82, 0x44810347, 0x88946881, 0x94c89140, 0x88a24c89, 0x904f8ab5, 0x4f8984f8, 0x8b9528b2, 0x94d8c14c, 0xd8d15c8c, 0xba5c8d95, 0x4f8e35c8, 0x8e1438a0, 0x13b8e837, 0xc688248f, 0xf8346102, 0x44902388, 0x90854848, 0x82491056, 0x89202691, 0x313492c5, 0x16938149, 0x9494c940, 0x95c9514d, 0x59615d95, 0x734e9683, 0x5c978349, 0x9783492b, 0xa3898036, 0x46fa5098, 0x94586f82, 0x1499c5a9, 0x9a8189a0, 0x9549b134, 0x49c1569b, 0xd0389c83, 0x5a9d9589, 0x9ea349e1, 0xb569f354, 0xe678259f, 0xda4ea014, 0x4ea094e9, 0xa14599e2, 0x8459746c, 0x39284d8a, 0x213ba193, 0x38a1159a, 0xa3150a29, 0x15a3a34, 0xca494ea4, 0x8824a514, 0x5ca58346, 0xa6835a61, 0x5ea704f, 0xd690159a, 0x784f7c81, 0x246102ca, 0x7912c691])
set_option maxRecDepth 10000 in
def packedNum_121 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4f9a95e, 0xea51449b, 0xd15e9c85, 0x44a81449, 0x9e84fa8b, 0x243a8943, 0x4a9a5ea9, 0xa845aa23, 0x38a9a34a, 0xab93aab1, 0x42a9244, 0x29384e87, 0xc943ac14, 0x509494ea, 0x6e1516f9, 0x5e87852, 0x2ad15e94, 0x525eada5, 0x5c780249, 0xae035a49, 0x83dae837, 0x5af03f94, 0x584d8c04, 0x45ad0159, 0x9504daf8, 0x5d8c855, 0x2b003496, 0x784e8804, 0x51b09339, 0x888528eb, 0x1399805e, 0x596844b1, 0x825b181, 0x15ab24e7, 0x71025b20, 0xa5eb1045, 0xcb2834ab, 0x3a43b324, 0x43b4243b, 0xb524fb4a, 0x243b592d, 0xeb6a51b6, 0x7b52b715, 0x16b8014b, 0xb401ab38, 0x931b685d, 0x1b8a4eb7, 0x9a31b945, 0x51ba239b, 0xbaa51b92, 0x2cb4824, 0x4ba86cb6, 0xb054b502, 0x34bb81eb, 0xbc03eb80, 0x135bcb4d, 0xdbda4cbd, 0xd94cbe34, 0x36be85cb, 0xbe814bf0, 0x458bf846, 0xcc015cc0, 0x814c015, 0x5cc112dc])
set_option maxRecDepth 10000 in
def packedNum_122 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc1950be8, 0x5cc1a5c, 0xc1b5cbf])
set_option maxRecDepth 10000 in
def packedNum_123 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_116, packedNum_117, packedNum_118, packedNum_119, packedNum_120, packedNum_121, packedNum_122])
set_option maxRecDepth 10000 in
def packedNum_124 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x500050])
set_option maxRecDepth 10000 in
def packedNum_125 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x100010])
set_option maxRecDepth 10000 in
def packedNum_126 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x50])
set_option maxRecDepth 10000 in
def packedNum_127 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x100040])
set_option maxRecDepth 10000 in
def packedNum_128 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf000f0])
set_option maxRecDepth 10000 in
def packedNum_129 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x300030])
set_option maxRecDepth 10000 in
def packedNum_130 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0])
set_option maxRecDepth 10000 in
def packedNum_131 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x500000, 0x500000])
set_option maxRecDepth 10000 in
def packedNum_132 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x100000, 0x100000])
set_option maxRecDepth 10000 in
def packedNum_133 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x400000, 0x100000])
set_option maxRecDepth 10000 in
def packedNum_134 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf00000, 0xf00000])
set_option maxRecDepth 10000 in
def packedNum_135 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x300000, 0x300000])
set_option maxRecDepth 10000 in
def packedNum_136 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc00000, 0x100000])
set_option maxRecDepth 10000 in
def packedNum_137 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x500050, 0x500050])
set_option maxRecDepth 10000 in
def packedNum_138 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x100010, 0x100010])
set_option maxRecDepth 10000 in
def packedNum_139 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50, 0x50])
set_option maxRecDepth 10000 in
def packedNum_140 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x400040, 0x100040])
set_option maxRecDepth 10000 in
def packedNum_141 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc000c0, 0xc000c0])
set_option maxRecDepth 10000 in
def packedNum_142 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x400040, 0x400040])
set_option maxRecDepth 10000 in
def packedNum_143 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0, 0xc0])
set_option maxRecDepth 10000 in
def packedNum_144 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc00040, 0x40])
set_option maxRecDepth 10000 in
def packedNum_145 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f0, 0xf000f0])
set_option maxRecDepth 10000 in
def packedNum_146 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x300030, 0x300030])
set_option maxRecDepth 10000 in
def packedNum_147 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0, 0xf0])
set_option maxRecDepth 10000 in
def packedNum_148 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc00040, 0x100040])
set_option maxRecDepth 10000 in
def packedNum_149 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc20b000f, 0x70834105, 0x9c217842, 0x330a5e14, 0x9831f86, 0x92712462, 0x24bc4958, 0xc3e186c, 0x438d869b, 0x2953d1c7, 0x8070f4c9, 0x129f413e, 0x832b0450, 0x8262e315, 0x6e80d0f1, 0x1e123a3c, 0x9e8114e, 0x361e5b4])
set_option maxRecDepth 10000 in
def packedNum_150 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4a506401, 0x250d403d, 0x1f16597, 0x3280e008, 0xa4a7294a, 0x6e0b0ab1, 0x2c06f1b8, 0xc730cc31, 0x50d0740c, 0xd8351d43, 0x360d8360, 0xd8360d8, 0x36])
set_option maxRecDepth 10000 in
def packedNum_151 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x416000f, 0xc1a0817, 0x142f1027, 0x1d2f1927, 0x263f2233, 0x2d232826, 0x352b3127, 0x3c36392f, 0x4536403e, 0x4e3a4a36, 0x49353c16, 0x4016513d, 0x28145525, 0x48354415, 0x5f40583d, 0x64256341, 0x6c196811, 0x744c7231, 0x783c6934, 0x6d347f40, 0x8424823c, 0x783c8138, 0x89388424, 0x883c8f40, 0x84147814, 0x70149340, 0x9424943c])
set_option maxRecDepth 10000 in
def packedNum_152 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x50505050])
set_option maxRecDepth 10000 in
def packedNum_153 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x10101010])
set_option maxRecDepth 10000 in
def packedNum_154 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x5050])
set_option maxRecDepth 10000 in
def packedNum_155 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x10101040])
set_option maxRecDepth 10000 in
def packedNum_156 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x1010])
set_option maxRecDepth 10000 in
def packedNum_157 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x1040])
set_option maxRecDepth 10000 in
def packedNum_158 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5050, 0x5050])
set_option maxRecDepth 10000 in
def packedNum_159 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1010, 0x1010])
set_option maxRecDepth 10000 in
def packedNum_160 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5040, 0x1040])
set_option maxRecDepth 10000 in
def packedNum_161 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50500000, 0x50500000])
set_option maxRecDepth 10000 in
def packedNum_162 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10100000, 0x10100000])
set_option maxRecDepth 10000 in
def packedNum_163 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50400000, 0x10100000])
set_option maxRecDepth 10000 in
def packedNum_164 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50505050, 0x50505050])
set_option maxRecDepth 10000 in
def packedNum_165 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10101010, 0x10101010])
set_option maxRecDepth 10000 in
def packedNum_166 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50405040, 0x10101040])
set_option maxRecDepth 10000 in
def packedNum_167 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f0])
set_option maxRecDepth 10000 in
def packedNum_168 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x3030])
set_option maxRecDepth 10000 in
def packedNum_169 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f0f0f0])
set_option maxRecDepth 10000 in
def packedNum_170 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x30303030])
set_option maxRecDepth 10000 in
def packedNum_171 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0, 0xf0f0])
set_option maxRecDepth 10000 in
def packedNum_172 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3030, 0x3030])
set_option maxRecDepth 10000 in
def packedNum_173 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30300000, 0x30300000])
set_option maxRecDepth 10000 in
def packedNum_174 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30000000, 0x10100000])
set_option maxRecDepth 10000 in
def packedNum_175 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30303030, 0x30303030])
set_option maxRecDepth 10000 in
def packedNum_176 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30001000, 0x10101000])
set_option maxRecDepth 10000 in
def packedNum_177 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f00000, 0xf0f00000])
set_option maxRecDepth 10000 in
def packedNum_178 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0c00000, 0x10100000])
set_option maxRecDepth 10000 in
def packedNum_179 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c0c0c0, 0xc0c0c0c0])
set_option maxRecDepth 10000 in
def packedNum_180 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x40404040, 0x40404040])
set_option maxRecDepth 10000 in
def packedNum_181 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c0, 0xc0c0])
set_option maxRecDepth 10000 in
def packedNum_182 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c04040, 0x40])
set_option maxRecDepth 10000 in
def packedNum_183 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f000, 0xf000f000])
set_option maxRecDepth 10000 in
def packedNum_184 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50005000, 0x50005000])
set_option maxRecDepth 10000 in
def packedNum_185 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30003000, 0x30003000])
set_option maxRecDepth 10000 in
def packedNum_186 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000, 0xf000])
set_option maxRecDepth 10000 in
def packedNum_187 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0005000, 0x10001000])
set_option maxRecDepth 10000 in
def packedNum_188 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0c05040, 0x10101040])
set_option maxRecDepth 10000 in
def packedNum_189 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x813001f, 0x81b0817, 0x833081f, 0x83b0837, 0x843083f, 0x933084f, 0x93b0937, 0x943093f, 0xb43094f, 0x104e0b4f, 0x1a301846, 0x204e1a42, 0x2146205c, 0x3c52304e, 0x493b403c, 0x4b5e4b52, 0x50244b5f, 0x504e502c, 0x60156014, 0x6a406018, 0x70156c50, 0x90358451, 0x98459037, 0xb13fb137])
set_option maxRecDepth 10000 in
def packedNum_190 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x98419001, 0xa02e3506, 0xe16c8d05, 0xc320e023, 0x86b15039, 0x5c1b816, 0xcc3792f, 0x1a0b4068, 0x3606c0d8, 0x6c0d81b0, 0xd81b0360, 0xb03606c0, 0x606c0d81, 0xc0d81b03, 0x81b03606, 0x3606c0d, 0x6c0d81b])
set_option maxRecDepth 10000 in
def packedNum_191 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1026001f, 0xc0d8405c, 0x66201f0, 0x1d8c0dc5, 0x86403f1c, 0x99413c90, 0x661372c9, 0x9c4fcd27, 0x814f3ca1, 0x4d3d1686, 0x464c272, 0x9095460a, 0x5c5c272c, 0x39928cc0, 0xa500b341, 0x9a09ac81, 0x701e3714, 0xe6a4e93b, 0x1afbed79, 0x5908248, 0xa0c613a2, 0x2b201479, 0x4c06250, 0xb44509d2, 0xd5146902, 0x6037ac1a, 0x4545e07b, 0x137b422d, 0x2f27f7])
set_option maxRecDepth 10000 in
def packedNum_192 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55005500, 0x55005500])
set_option maxRecDepth 10000 in
def packedNum_193 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33003300, 0x33003300])
set_option maxRecDepth 10000 in
def packedNum_194 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f00, 0xf000f00])
set_option maxRecDepth 10000 in
def packedNum_195 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00, 0xff00])
set_option maxRecDepth 10000 in
def packedNum_196 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xfc005c00, 0x1f001300])
set_option maxRecDepth 10000 in
def packedNum_197 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11111111, 0x11111111])
set_option maxRecDepth 10000 in
def packedNum_198 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3030303, 0x3030303])
set_option maxRecDepth 10000 in
def packedNum_199 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x330033, 0x330033])
set_option maxRecDepth 10000 in
def packedNum_200 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3333, 0x3333])
set_option maxRecDepth 10000 in
def packedNum_201 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30001000, 0x13131300])
set_option maxRecDepth 10000 in
def packedNum_202 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x500, 0x500])
set_option maxRecDepth 10000 in
def packedNum_203 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x100, 0x100])
set_option maxRecDepth 10000 in
def packedNum_204 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x400, 0x100])
set_option maxRecDepth 10000 in
def packedNum_205 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5500, 0x5500])
set_option maxRecDepth 10000 in
def packedNum_206 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1100, 0x1100])
set_option maxRecDepth 10000 in
def packedNum_207 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5400, 0x1100])
set_option maxRecDepth 10000 in
def packedNum_208 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf00, 0xf00])
set_option maxRecDepth 10000 in
def packedNum_209 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x300, 0x300])
set_option maxRecDepth 10000 in
def packedNum_210 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc00, 0x300])
set_option maxRecDepth 10000 in
def packedNum_211 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3300, 0x3300])
set_option maxRecDepth 10000 in
def packedNum_212 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1000, 0x1300])
set_option maxRecDepth 10000 in
def packedNum_213 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5c00, 0x1300])
set_option maxRecDepth 10000 in
def packedNum_214 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x505, 0x505])
set_option maxRecDepth 10000 in
def packedNum_215 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x101, 0x101])
set_option maxRecDepth 10000 in
def packedNum_216 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5, 0x5])
set_option maxRecDepth 10000 in
def packedNum_217 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x404, 0x104])
set_option maxRecDepth 10000 in
def packedNum_218 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x5555])
set_option maxRecDepth 10000 in
def packedNum_219 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x1111])
set_option maxRecDepth 10000 in
def packedNum_220 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x505])
set_option maxRecDepth 10000 in
def packedNum_221 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x55])
set_option maxRecDepth 10000 in
def packedNum_222 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x1144])
set_option maxRecDepth 10000 in
def packedNum_223 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5555, 0x5555])
set_option maxRecDepth 10000 in
def packedNum_224 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1111, 0x1111])
set_option maxRecDepth 10000 in
def packedNum_225 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55, 0x55])
set_option maxRecDepth 10000 in
def packedNum_226 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5444, 0x1144])
set_option maxRecDepth 10000 in
def packedNum_227 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xffff])
set_option maxRecDepth 10000 in
def packedNum_228 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x3333])
set_option maxRecDepth 10000 in
def packedNum_229 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f])
set_option maxRecDepth 10000 in
def packedNum_230 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff])
set_option maxRecDepth 10000 in
def packedNum_231 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x134c])
set_option maxRecDepth 10000 in
def packedNum_232 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f, 0xf0f])
set_option maxRecDepth 10000 in
def packedNum_233 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x303, 0x303])
set_option maxRecDepth 10000 in
def packedNum_234 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf, 0xf])
set_option maxRecDepth 10000 in
def packedNum_235 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c, 0x30c])
set_option maxRecDepth 10000 in
def packedNum_236 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff, 0xff])
set_option maxRecDepth 10000 in
def packedNum_237 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5c4c, 0x134c])
set_option maxRecDepth 10000 in
def packedNum_238 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xfe1b81f, 0xc9b])
set_option maxRecDepth 10000 in
def packedNum_239 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3f43701f, 0xe4d8])
set_option maxRecDepth 10000 in
def packedNum_240 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x550055, 0x550055])
set_option maxRecDepth 10000 in
def packedNum_241 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f, 0xf000f])
set_option maxRecDepth 10000 in
def packedNum_242 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc004c, 0x1f004c])
set_option maxRecDepth 10000 in
def packedNum_243 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x550055])
set_option maxRecDepth 10000 in
def packedNum_244 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x110011])
set_option maxRecDepth 10000 in
def packedNum_245 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x50005])
set_option maxRecDepth 10000 in
def packedNum_246 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x150044])
set_option maxRecDepth 10000 in
def packedNum_247 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x101])
set_option maxRecDepth 10000 in
def packedNum_248 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x5])
set_option maxRecDepth 10000 in
def packedNum_249 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x104])
set_option maxRecDepth 10000 in
def packedNum_250 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x5050505])
set_option maxRecDepth 10000 in
def packedNum_251 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x1010101])
set_option maxRecDepth 10000 in
def packedNum_252 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x401])
set_option maxRecDepth 10000 in
def packedNum_253 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x44444444])
set_option maxRecDepth 10000 in
def packedNum_254 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x4040404])
set_option maxRecDepth 10000 in
def packedNum_255 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x440044])
set_option maxRecDepth 10000 in
def packedNum_256 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x4444])
set_option maxRecDepth 10000 in
def packedNum_257 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x4040044])
set_option maxRecDepth 10000 in
def packedNum_258 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x55555555])
set_option maxRecDepth 10000 in
def packedNum_259 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x11111111])
set_option maxRecDepth 10000 in
def packedNum_260 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x15151144])
set_option maxRecDepth 10000 in
def packedNum_261 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff00ff])
set_option maxRecDepth 10000 in
def packedNum_262 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x330033])
set_option maxRecDepth 10000 in
def packedNum_263 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf000f])
set_option maxRecDepth 10000 in
def packedNum_264 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x1f004c])
set_option maxRecDepth 10000 in
def packedNum_265 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff00ff00])
set_option maxRecDepth 10000 in
def packedNum_266 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x55005500])
set_option maxRecDepth 10000 in
def packedNum_267 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x33003300])
set_option maxRecDepth 10000 in
def packedNum_268 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf000f00])
set_option maxRecDepth 10000 in
def packedNum_269 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff00])
set_option maxRecDepth 10000 in
def packedNum_270 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x1f001300])
set_option maxRecDepth 10000 in
def packedNum_271 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xcccccccc])
set_option maxRecDepth 10000 in
def packedNum_272 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xc0c0c0c])
set_option maxRecDepth 10000 in
def packedNum_273 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xcc00cc])
set_option maxRecDepth 10000 in
def packedNum_274 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xcccc])
set_option maxRecDepth 10000 in
def packedNum_275 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xc0c004c])
set_option maxRecDepth 10000 in
def packedNum_276 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f0f0f])
set_option maxRecDepth 10000 in
def packedNum_277 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x3030303])
set_option maxRecDepth 10000 in
def packedNum_278 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xc03])
set_option maxRecDepth 10000 in
def packedNum_279 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x33333333])
set_option maxRecDepth 10000 in
def packedNum_280 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x1f1f134c])
set_option maxRecDepth 10000 in
def packedNum_281 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3104401f, 0x33106441, 0x53310ec4, 0xc64d14ec, 0xe883f20d, 0x528c4624, 0x8065c193, 0xb522938])
set_option maxRecDepth 10000 in
def packedNum_282 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x124c3001, 0xb89c0e06, 0x86411180, 0x2c14298c, 0xc160b058, 0x582])
set_option maxRecDepth 10000 in
def packedNum_283 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc208801f, 0x31832204, 0xcca1d903, 0x4d3a7664, 0xfd21ba2, 0x465a74a, 0xb481aa53, 0xb8196a44, 0x104e1e0c, 0xec0358a9, 0x221])
set_option maxRecDepth 10000 in
def packedNum_284 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55000000, 0x55000000])
set_option maxRecDepth 10000 in
def packedNum_285 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11000000, 0x11000000])
set_option maxRecDepth 10000 in
def packedNum_286 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5000000, 0x5000000])
set_option maxRecDepth 10000 in
def packedNum_287 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x54000000, 0x15000000])
set_option maxRecDepth 10000 in
def packedNum_288 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x7104c007, 0x1f106c41, 0x427108c4, 0xc42f10ac, 0xac527148, 0x49052f14, 0x40f10342, 0x454f1534, 0x2c809193, 0x52894920, 0x3014a8d2, 0xa3424c06, 0xd0])
set_option maxRecDepth 10000 in
def packedNum_289 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb443801, 0xcc624f27, 0x46e552a0, 0x3a5b2d0e, 0xe1f0f87c, 0x1f0f87c3, 0xf0f87c3e, 0xf87c3e1, 0x1f])
set_option maxRecDepth 10000 in
def packedNum_290 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc2098007, 0xf1836205, 0x9ca11901, 0x2f385660, 0x49d291a0, 0x12f5a56a, 0xd041a923, 0x3c3c7068, 0x914f209a, 0x24820926, 0x4940b261, 0x1a5928aa, 0x297482f, 0x4126418c, 0x1b0a3])
set_option maxRecDepth 10000 in
def packedNum_291 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff000000, 0xff000000])
set_option maxRecDepth 10000 in
def packedNum_292 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33000000, 0x33000000])
set_option maxRecDepth 10000 in
def packedNum_293 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000000, 0xf000000])
set_option maxRecDepth 10000 in
def packedNum_294 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xfc000000, 0x1f000000])
set_option maxRecDepth 10000 in
def packedNum_295 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55550000, 0x55550000])
set_option maxRecDepth 10000 in
def packedNum_296 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33330000, 0x33330000])
set_option maxRecDepth 10000 in
def packedNum_297 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0000, 0xf0f0000])
set_option maxRecDepth 10000 in
def packedNum_298 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff0000, 0xff0000])
set_option maxRecDepth 10000 in
def packedNum_299 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xfccc0000, 0x1f1f0000])
set_option maxRecDepth 10000 in
def packedNum_300 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc00cc00, 0xcc00cc00])
set_option maxRecDepth 10000 in
def packedNum_301 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44004400, 0x44004400])
set_option maxRecDepth 10000 in
def packedNum_302 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc000c00, 0xc000c00])
set_option maxRecDepth 10000 in
def packedNum_303 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc00, 0xcc00])
set_option maxRecDepth 10000 in
def packedNum_304 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc004c00, 0xc000000])
set_option maxRecDepth 10000 in
def packedNum_305 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44444444, 0x44444444])
set_option maxRecDepth 10000 in
def packedNum_306 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4040404, 0x4040404])
set_option maxRecDepth 10000 in
def packedNum_307 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x440044, 0x440044])
set_option maxRecDepth 10000 in
def packedNum_308 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4444, 0x4444])
set_option maxRecDepth 10000 in
def packedNum_309 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44444444, 0x4040044])
set_option maxRecDepth 10000 in
def packedNum_310 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc00cc, 0xcc00cc])
set_option maxRecDepth 10000 in
def packedNum_311 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc000c, 0xc000c])
set_option maxRecDepth 10000 in
def packedNum_312 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc, 0xcc])
set_option maxRecDepth 10000 in
def packedNum_313 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc004c, 0xc004c])
set_option maxRecDepth 10000 in
def packedNum_314 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c0c0c, 0xc0c0c0c])
set_option maxRecDepth 10000 in
def packedNum_315 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcccc, 0xcccc])
set_option maxRecDepth 10000 in
def packedNum_316 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcccc4c4c, 0xc0c004c])
set_option maxRecDepth 10000 in
def packedNum_317 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf105c01f, 0x37109441, 0x53714a44, 0x454914ec, 0x848341d1, 0x92581544, 0x9519f546, 0x2941])
set_option maxRecDepth 10000 in
def packedNum_318 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x82843201, 0xb49a0b25, 0x8a050078, 0x28140a04, 0x8140a050, 0x2])
set_option maxRecDepth 10000 in
def packedNum_319 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc20b801f, 0x7184a207, 0xdca94903, 0x493a7664, 0xd13a2a1, 0xd21502ca, 0xd92580aa, 0xbd4676a8, 0x2e4d5b1c, 0x828])
set_option maxRecDepth 10000 in
def packedNum_320 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11001100, 0x11001100])
set_option maxRecDepth 10000 in
def packedNum_321 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5000500, 0x5000500])
set_option maxRecDepth 10000 in
def packedNum_322 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x54005400, 0x15001100])
set_option maxRecDepth 10000 in
def packedNum_323 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11110000, 0x11110000])
set_option maxRecDepth 10000 in
def packedNum_324 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5050000, 0x5050000])
set_option maxRecDepth 10000 in
def packedNum_325 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x550000, 0x550000])
set_option maxRecDepth 10000 in
def packedNum_326 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x54440000, 0x15150000])
set_option maxRecDepth 10000 in
def packedNum_327 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1000100, 0x1000100])
set_option maxRecDepth 10000 in
def packedNum_328 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1000100, 0x400])
set_option maxRecDepth 10000 in
def packedNum_329 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5050505, 0x5050505])
set_option maxRecDepth 10000 in
def packedNum_330 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1010101, 0x1010101])
set_option maxRecDepth 10000 in
def packedNum_331 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50005, 0x50005])
set_option maxRecDepth 10000 in
def packedNum_332 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1010101, 0x401])
set_option maxRecDepth 10000 in
def packedNum_333 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x110011, 0x110011])
set_option maxRecDepth 10000 in
def packedNum_334 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x440044, 0x150044])
set_option maxRecDepth 10000 in
def packedNum_335 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1110111, 0x11])
set_option maxRecDepth 10000 in
def packedNum_336 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x54445444, 0x15151144])
set_option maxRecDepth 10000 in
def packedNum_337 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x7482a01f, 0x44721390, 0x7991c89e, 0x6a482632, 0x6a274d6a, 0x3695b4])
set_option maxRecDepth 10000 in
def packedNum_338 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x48410f01, 0x9074624b, 0x90909090, 0x909090])
set_option maxRecDepth 10000 in
def packedNum_339 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xd105401f, 0x47309c81, 0xa47513d0, 0x2026793d, 0x6a752805, 0x17ac4ead, 0xb15ac46b, 0xdd2b346])
set_option maxRecDepth 10000 in
def packedNum_340 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3030303, 0xc03])
set_option maxRecDepth 10000 in
def packedNum_341 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3000000, 0x3000000])
set_option maxRecDepth 10000 in
def packedNum_342 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30000000, 0x13000000])
set_option maxRecDepth 10000 in
def packedNum_343 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3030000, 0x3030000])
set_option maxRecDepth 10000 in
def packedNum_344 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x330000, 0x330000])
set_option maxRecDepth 10000 in
def packedNum_345 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30000000, 0x13130000])
set_option maxRecDepth 10000 in
def packedNum_346 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0000, 0xf0000])
set_option maxRecDepth 10000 in
def packedNum_347 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc0000, 0x1f0000])
set_option maxRecDepth 10000 in
def packedNum_348 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3000300, 0x3000300])
set_option maxRecDepth 10000 in
def packedNum_349 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30001000, 0x13001300])
set_option maxRecDepth 10000 in
def packedNum_350 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffffffff, 0xffffffff])
set_option maxRecDepth 10000 in
def packedNum_351 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xfccc5c4c, 0x1f1f134c])
set_option maxRecDepth 10000 in
def packedNum_352 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x260003f, 0x80205c01, 0x81f0040d, 0xc0104e00, 0x41b8020a, 0x60083b00, 0x211c0108, 0xf0042580, 0x124e0084, 0xb8024ac0, 0x93b0049, 0x1c012860, 0x4a58025, 0x6e0094f0, 0x291c014, 0x47005278, 0x169e00b, 0x17002d54, 0x1046008, 0xd1c020bc, 0x9ab804, 0x8ae0135f, 0x80517c02, 0x83600a32, 0x80306e01, 0xc238060e, 0xe0185700, 0x6528030b, 0xa00d1c00, 0x34a401a4, 0xb806d1c0, 0x1b5f00da, 0x7c038ae0, 0xe328071, 0xbc020460, 0x84d8040, 0x57011a38, 0x46be023, 0x2f80915c, 0x2465012, 0x11c0506e, 0x142b80a, 0x28c0285f, 0xa51c05, 0x952014a5, 0x8052ae02, 0x4af80a57, 0x402a4601, 0xad1c0549, 0xf015ab80, 0x58ae02b5, 0x280b17c0, 0x30570163, 0xc4060be0, 0x18a980c4, 0xb6031570, 0xc57c062, 0x2e019a90, 0x70bc038, 0x2b80e94c, 0x3a5b01d, 0x15c074be, 0x202f810, 0x28604141])
set_option maxRecDepth 10000 in
def packedNum_353 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x81053c08, 0x157020a9, 0xc082b604, 0x22901057, 0x60445302, 0x1178088b, 0xe0241701, 0x94a60485, 0xd81295c0, 0x4a5f0252, 0x180a05c0, 0x282f0141, 0x76052370, 0x1491c0a4, 0x47029258, 0xa8ca053, 0x9581649c, 0x593702c, 0x5440b276, 0x2d1b816, 0x6ca05b5d, 0x180b80b, 0x460301a, 0xc0c46e06, 0x1238188e, 0xe0624b03, 0x91940c68, 0xb0349381, 0xd26e0692, 0x381a4ec0, 0x6949034a, 0xdc0d2960, 0x352381a8, 0x8e06b450, 0x1ad940d6, 0x520381e8, 0xf02a073, 0x2681e578, 0x8452040, 0x5c1102a, 0x440d822, 0x2ae08952, 0x82257811, 0x15044af, 0xc1202e09, 0x8a302406, 0xe0914704, 0x51941268, 0x704c2e82, 0x34b809a3, 0x2826d741, 0xa01504db, 0x181425c0, 0x51a38285, 0x8a0a4650, 0x2a8dc150, 0x65055a28, 0x1609a0ab, 0x2902c504, 0xb85d05a, 0x114172a2, 0x60a4830, 0x2a20c85d, 0x83411419])
set_option maxRecDepth 10000 in
def packedNum_354 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4b06823, 0x41a28e0d, 0x8a583452, 0xe0e45f06, 0xcd941e46, 0x207c2e03, 0xd80fd6, 0x60421502, 0x18540883, 0xb8260cc1, 0x98a004c1, 0xc4132620, 0x50540268, 0x620a1310, 0x28adc145, 0xb0052528, 0x14a380a4, 0x94029494, 0xa530052, 0x8da14b47, 0x531d429, 0x1580a8a5, 0x2a2b415, 0x9250548e, 0xa153470a, 0x515c2a8a, 0xd0aa3a85, 0xe68e1592, 0x285d1542, 0x785d0ba3, 0x882f4a01, 0xc03685f5, 0xaa182600, 0x62960310, 0x600c8368, 0x330a8192, 0x2b066154, 0x198570cc, 0x960330b4, 0xd91b866, 0xb81b365, 0x7094038, 0x86c0e2b1, 0x3a0a81c, 0xc3607496, 0x81e0540e, 0x85583c2a, 0xe0f43607, 0xe8c41f16, 0x107e1b83, 0xf96e0fcb, 0xb83fac41, 0xa307f5, 0x8c2015c1, 0x80d1c404, 0x75102368, 0x4128c204, 0x23082528, 0x20a4a105, 0x968414ac, 0x105a3882, 0x8ae20c55, 0x831d441, 0x15109b2])
set_option maxRecDepth 10000 in
def packedNum_355 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4466d822, 0xd1b88d1b, 0xa23b6511, 0x61744929, 0x212cae09, 0xc0da25d6, 0xa8985b04, 0x69541342, 0xb04e0da2, 0x3c2a89c5, 0xa8278571, 0x9e55c4f2, 0x31145a80, 0x534ac291, 0xa8a8050, 0x2a14c150, 0xd80550da, 0x1580a0aa, 0x2982b015, 0xae15456, 0x82415dac, 0x5b2482d, 0x4120b81b, 0x82e92417, 0xe5845e0a, 0x117e280b, 0x2b23014, 0x70c0d586, 0x1b6e188b, 0x5c6402a3, 0x90aa8c80, 0xba3215c1, 0xc857c642, 0x6d194360, 0x658c0328, 0x970cc054, 0x3315c198, 0x160670aa, 0x1a49c8cf, 0x8a35139, 0xdc0906b, 0x86c1b813, 0x6f2d837, 0x11f0e009, 0xc388541c, 0x849c7248, 0x71d0958e, 0x42763a13, 0x28e88dc7, 0xb85c1d1b, 0x70780483, 0xe5288f21, 0x2a3d83d1, 0xfa1347c0, 0x141f6300, 0x7e02a3f0, 0x268fc5b0, 0x40450200, 0x918808c0, 0x215b2106, 0x484405c, 0x11249089, 0x3d2282e, 0x48c6b446])
set_option maxRecDepth 10000 in
def packedNum_356 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4ab11a05, 0x4704d23, 0xd1688e8b, 0x723c0a91, 0xf2a84781, 0xb91e5588, 0x795a23ca, 0x149046e4, 0x41a29209, 0xea4836d2, 0x24518906, 0x55249a39, 0x928ea494, 0xa0926134, 0x49c5824c, 0xd90938b4, 0x258b092a, 0x4a4b374, 0x93611499, 0x1532741a, 0x89e2b64f, 0x3713e98, 0xa5081428, 0x41b4a102, 0x728c2294, 0x52765293, 0x594a51ca, 0x2b47294a, 0x58a58ca5, 0x992b94c5, 0xac5325a2, 0x4e958a70, 0x5d2a0269, 0xaa2b8550, 0x2f9588dc, 0x5635f2b1, 0x134ac6ca, 0x2b63015a, 0xac057845, 0x9624dcb0, 0x9472c49d, 0xcb129658, 0x632962d1, 0x85984d2c, 0x8174b36c, 0x72d0ae16, 0x66ca5b23, 0xc16e134b, 0xc05d2de2, 0x3cba2865, 0xea299745, 0x2a5d45b2, 0x780d4bb0, 0x152f80a9, 0xc12a6600, 0xad98255c, 0x6095f304, 0x50cc202a, 0x30ca7986, 0x5c62151, 0x98c174c5, 0x1531c0a, 0xcd08864, 0x82a1a4d4])
set_option maxRecDepth 10000 in
def packedNum_357 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa6fb4736, 0xf194df8b, 0x385281b, 0x1ae070d6, 0xd1c8558e, 0x3455390a, 0x40e68ea7, 0xa6b41d29, 0xba75c843, 0xdc570ee0, 0x533bc2e9, 0xf22b6791, 0x211e6920, 0x804583e8, 0x13904088, 0x451ba214, 0x6ca8aa37, 0x22f58115, 0x37445eb8, 0x91d2a88d, 0x9a2a3a55, 0xa8f36d47, 0xf1551e6e, 0x4482b423, 0x290890c7, 0xa2501352, 0xd05d4e4a, 0xb14d2a89, 0xa0122a65, 0x48b7c585, 0xf2105740, 0x3b5f89ba, 0x8303cbf1, 0xa031f9e5, 0xc9458648, 0x581928e0, 0x65b38328, 0x8e8cc568, 0x33855199, 0x933670ab, 0xd9d26ece, 0x49fb3a4e, 0xd885c67, 0x2571b12a, 0x36ee3036, 0x6ae003, 0x83800fdc, 0x395171ca, 0xd5c72b8e, 0x480a3a00, 0xdce916e7, 0xa80d1d38, 0x537541a3, 0xda028eb1, 0x363b4991, 0xf495c771, 0x1d1ed490, 0x895223e3, 0x2b913a4c, 0x4804f23b])
set_option maxRecDepth 10000 in
def packedNum_358 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_352, packedNum_353, packedNum_354, packedNum_355, packedNum_356, packedNum_357])
set_option maxRecDepth 10000 in
def packedNum_359 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x401d0001, 0x909220da, 0xb03e986a, 0x90174e28, 0xd247430c, 0x20920da3, 0x55989991, 0x16e72c4c, 0x26634be7, 0x49c49365, 0xcc7a3ceb, 0xf3212640, 0x8588ab10, 0x2e025a14, 0x4c069709, 0x5340a661, 0x14d849a8, 0x95390270, 0xc44f809c, 0x62d42527, 0xb4255c6a, 0xaf1d5c12, 0x2d62594c, 0xb78d6d1, 0x2f435c9, 0xc0be897d, 0x30afe45f, 0x182c2098, 0x8a130e36, 0x638ac609, 0xd9963266, 0x26a00d28, 0x9aa1350, 0x606b8ad6, 0xb05b31b6, 0x7a26dccd, 0xe089bf13, 0x390470ca, 0x6e709cc1, 0x1ba63740, 0x4ec8dd6, 0x103bc377, 0x844f081e, 0xe413c617, 0x79c4f305, 0x5ef13d26, 0x77c82f88, 0x8dfa1be6, 0x638006fe, 0x386060c0, 0x16082070, 0x58a0b04, 0x41e28345, 0x10986111, 0xc286850, 0x70d861a, 0x11c3e287, 0x94512062, 0x29244e28, 0x8c871696, 0xe3b146a6, 0x90031e8, 0x2410c82, 0x42908121])
set_option maxRecDepth 10000 in
def packedNum_360 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30644148, 0x90291c32, 0x26124a14, 0x4b269413, 0x1309e5f1, 0x1ce019a1, 0xd3a2271, 0x40d0429f, 0x1c3428a8, 0x8a0d102a, 0xa445459a, 0x69515262, 0xa6034b8, 0x96995532, 0x61aa0751, 0x78eac1d5, 0x668ac835, 0x5f02bb1d, 0x57e2af83, 0x5658ec15, 0x15a03b38, 0x476a92d3, 0xd0db81b6, 0xa896f32d, 0xf415dc6b, 0xbdc57b06, 0x6fb35f22, 0x5c08d808, 0x70d1e10, 0x41c44388, 0x98313062, 0x260c4c18, 0x8a03130e, 0x6280c501, 0x18a07140, 0x62a0c54, 0x818a8715, 0x6062c0c5, 0x5c18b071, 0x17062e0c, 0xc5c78b83, 0x71a26340, 0x2c7c38f0, 0xf220640, 0xa0c94191, 0x38325164, 0x542c9c79, 0x960f2c06, 0xe601cbc3, 0x59913310, 0x6700cd8, 0x19c0338, 0x906701ce, 0xe819c873, 0x3a06740c, 0xcec19d07, 0x33c06761, 0x1cf019e0, 0x833d0678, 0xa0cf419e, 0xe873d067, 0x7c0cf819, 0x9f033e06, 0x67c0cf81])
set_option maxRecDepth 10000 in
def packedNum_361 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x19f033e0, 0x167c1cf8, 0x47a0833f, 0x416880d0, 0x1c1a3074, 0x47168e0d, 0xd303a48f, 0xf4e0e9a1, 0x2d489a78, 0x35806ac, 0x2d601ac, 0xd835a0eb, 0xb80d6c3a, 0xae835c0e, 0x6ba0d741, 0x1ae835d0, 0x6ba0d74, 0x41ae835d, 0xe0eba1d7, 0x801af875, 0x6006c00d, 0xd841b007, 0x36106c20, 0xd841b08, 0x836106c2, 0x20d841b0, 0x836106c, 0xc20d841b, 0xb103610e, 0x6c40d881, 0x3b103620, 0x6c60d88, 0x1b18763, 0x406c80d9, 0x901b2036, 0x6406c80d, 0xd901b203, 0x76406c80, 0xd941b20, 0x836506ca, 0xa1d941b2, 0x3036606c, 0xcc0d981b, 0xb3036606, 0x6ce0d983, 0x1b383670, 0x6ce1d9c, 0x1b40368, 0x80ed00da, 0xa41b4836, 0x6916d20d, 0xdbc1b593, 0x36f06de0, 0xdbc3b78, 0x37006e0, 0xdc01b8, 0x8037006e, 0xe00dc01b, 0xb8077006, 0xee80dc47, 0x1ba8f740, 0xef02de0, 0x41bd8b7a, 0xe1efa1df])
set_option maxRecDepth 10000 in
def packedNum_362 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc1c08b7, 0x8637063e, 0xe383c60b, 0x3901f1e1, 0xe4c1c98, 0x3930f26, 0x80e501ca, 0xa0394072, 0x280e501c, 0xca039407, 0xf280e501, 0x1cb83941, 0x72e1e5c, 0x1cc0398, 0x817300e6, 0x6c3cd079, 0x9d07381e, 0xe743ce83, 0x3a2073c4, 0xe881d10, 0x3a20744, 0xa0e887d1, 0x283a5074, 0x4c1e943d, 0xd383a707, 0x74e1e9c1, 0x3d40ba80, 0xf561ea8, 0x81d687ac, 0xe075c0eb, 0xc03d70ba, 0xb217621e, 0xed03da03, 0x3b5076a0, 0xed41da8, 0x83b5076a, 0xa0ed41da, 0xb03b50f6, 0x6c0ed81d, 0xdb83b60f, 0xf6e0edc1, 0x1dc07b70, 0xf720ee4, 0x83dd03b9, 0xb07760ee, 0xec3dd83b, 0xbc07780e, 0xef01de03, 0x3bc07780, 0xef01de0, 0x3bc0778, 0x80ef01de, 0xe03bc077, 0x780ef01d, 0xde03bc07, 0x7780ef01, 0x1de03bc0, 0x7780ef0, 0x1de03bc, 0xc07780ef, 0xf01de03b, 0xbc07780e, 0xef01de03, 0x7bc07780])
set_option maxRecDepth 10000 in
def packedNum_363 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xef41de0, 0x7bd0f7a, 0x1efc3df, 0x83c1078, 0x820f041e, 0xe083c107, 0x7820f041, 0x1e083c10, 0x7820f04, 0x41e083c1, 0x107820f0, 0x43e083c, 0xc307841f, 0xf0c1e183, 0x3c40f861, 0xf141e28])
set_option maxRecDepth 10000 in
def packedNum_364 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_359, packedNum_360, packedNum_361, packedNum_362, packedNum_363])
set_option maxRecDepth 10000 in
def packedNum_365 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x260003f, 0x80405c01, 0x1f00c0d, 0xc0504e02, 0xc1b80c0a, 0x60403b01, 0x411c0908, 0xf02c2581, 0xd24e0604, 0xb81c4ac0, 0x813b03c9, 0x1c112860, 0x4ca58245, 0x6e0a14f0, 0x2c91c154, 0x4705d278, 0x1969e0c3, 0x17034d54, 0xe04606c, 0xd1c1d0bc, 0x7dab83c, 0x8ae1035f, 0x84517c21, 0x82d08e32, 0xc2406c0d, 0x81d04a0d, 0xe1384709, 0x217c280a, 0x80a8a505, 0xc49415a3, 0x385a9482, 0x7b570b9a, 0x5c306be1, 0xca2f8631, 0x8c19c650, 0x6a178340, 0x470d89b0, 0x386ae1bb, 0x2b872d7c, 0x1dc5f0ea, 0xdc3c8ca, 0xf82387a, 0xbe1f857, 0x88251840, 0x94a108a3, 0xc442a421, 0x8af08a55, 0xc2395f11, 0x29284848, 0x7129a389, 0xc6be25b5, 0xf89b15c4, 0x7c6513a2, 0x5c2402c2, 0xd80d04a0, 0xae1e81f0, 0xa217c500, 0x53148988, 0x542ae299, 0xaf8aa56c, 0x2bb52158, 0x1785805c, 0x98930b2, 0x4ae2d253])
set_option maxRecDepth 10000 in
def packedNum_366 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8b896c5b, 0x8171752f, 0xc3e03e13, 0xc2f8bc15, 0x63014117, 0x65246128, 0x3188a788, 0x42ae3195, 0xf8ca56c6, 0x3c52198a, 0x6c688a63, 0xaa2f0d31, 0xbc3582e1, 0xda94c6c0, 0x5b1b92b8, 0x704be37a, 0x230e20b8, 0x3985e1c8, 0x8ec7446e, 0x1d9238ea, 0x68e3ba4b, 0x8f319478, 0x81f0a00b, 0xc5004e1f, 0xc2e8bc0d, 0x63d1271c, 0x84dc7b25, 0x11f49d8f, 0xf46e3f15, 0x2900d747, 0x102e205b, 0x18830684, 0x151b9081, 0x8e4323b2, 0x1092c874, 0x65225a39, 0x2902e454, 0x1388007c, 0x2f837144, 0x4ac8b24e, 0x2349b918, 0x2824713b, 0x91e51c44, 0x94b240a4, 0xc9246e48, 0x1a292691, 0xa4ab4725, 0xcd946a69, 0x325c1e92, 0xa0ae3a05, 0xf90a16c7, 0xc35222c2, 0x4c9902a4, 0xec2b8ea1, 0xbe4305b1, 0x345788c0, 0x4d1200e9, 0x760a64d8, 0x2d8f815c, 0x4685f21c, 0x549c8a4, 0x2780b93a, 0x3a4f81b, 0x85409443])
set_option maxRecDepth 10000 in
def packedNum_367 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x85312416, 0xc7d0ae3b, 0x82f91016, 0xe5015223, 0x4578a12a, 0x528caf94, 0x502e5201, 0xe94c06ca, 0x98371100, 0x1c5a0762, 0xb4258c61, 0x8e539461, 0x40528a82, 0x652a5a39, 0x5404e554, 0x1b8b60ac, 0x3703b190, 0x8dcab0ba, 0x2b52e158, 0x6ca5735d, 0x960054af, 0x3b1541b, 0xc6508e2e, 0x4970de12, 0xe591462c, 0x9194b368, 0xb1581396, 0x606e2e82, 0x28e00ec6, 0xb2372d42, 0x94b768a5, 0xc62f170d, 0x2e0f0132, 0x6e06c2e0, 0x4d1280f8, 0x780a65c8, 0x2d8fe15c, 0x4905f224, 0x54cba282, 0x2b0ab952, 0x2be5995b, 0x977148b6, 0x81707c09, 0xc3803617, 0x2e89607, 0x65e9512f, 0x5c2002, 0xf0e40d86, 0xe08a2601, 0x997e524b, 0x88170840, 0x7c3a0361, 0x2e89a0, 0x26609513, 0x6405c220, 0x1f0ec0d8, 0xc208a270, 0x2598611c, 0x3504d310, 0x51ca0282, 0x318a498a, 0x266394b, 0x86605c23, 0x81f0f00d])
set_option maxRecDepth 10000 in
def packedNum_368 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc7908627, 0x82590211, 0x64b04f22, 0xe51caa28, 0xf2d0a595, 0x88be5c14, 0x29928dcc, 0x585c329b, 0x88c90dc6, 0x34361995, 0xd8670543, 0x900b8cf0, 0x5e3402a1, 0xd10cc650, 0xa01a41b8, 0x6a26234c, 0x540d58c4, 0x35d311ac, 0xadc6c562, 0x1a20d8d9, 0x960368a5, 0x8dc4706d, 0x9281ba92, 0xe6fa6037, 0x31b4e068, 0x638a3a9c, 0x32946903, 0xd1c8560e, 0x3238394a, 0x1ce74947, 0xa62a9d0d, 0xba754573, 0xd71d4d98, 0x5f3682b9, 0xec25a718, 0x279b811c, 0x6e857398, 0x54e70be, 0x3501b9be, 0xaa6b847, 0x9dad1cde, 0xc653ba2a, 0xcf00ba77, 0x379c019, 0x478a503a, 0x5588ed4c, 0x3cc369e, 0x50aa7a26, 0x69ec960f, 0x72503dc3, 0xb4f84c07, 0xe42a1900, 0xac7d0553, 0xf815cfb0, 0x5d3f42d1, 0xfe4b06c8, 0x2f9c415c, 0x77a523ac, 0xd94ff46e, 0x4042e200, 0x4a07f86e, 0x20758902, 0x85441036, 0x1064b082])
set_option maxRecDepth 10000 in
def packedNum_369 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2a20e1b, 0xc8495442, 0x1790a2a, 0xe42c3620, 0xd8c48616, 0x121c1b90, 0x816e43cb, 0xb911ac48, 0x4ca32255, 0x8c8a15c4, 0x2cd1d154, 0x7545e36a, 0xe08c8c4, 0xa5232519, 0x8da46468, 0x9591c494, 0x4792d23a, 0x8aa8fb47, 0xa4315d20, 0x47544a2e, 0xd130ae91, 0xdb223217, 0xe9201548, 0xe0551a0b, 0xc43c239b, 0x68da92b6, 0xba1809d2, 0xa0554401, 0x952746e8, 0x542ba50d, 0x9a8d85f4, 0x3817d292, 0x674a82ea, 0x1f0de8b0, 0xb7256571, 0x9656249c, 0x5b12d0da, 0x4bc2aa5c, 0xda98154, 0xa645b131, 0x574cc2a, 0x1120ba9a, 0x8aba6a55, 0xe8c0574d, 0x6511220b, 0x64a0af24, 0x76a06881, 0x89a40593, 0x98254e09, 0x59380be6, 0xe80a2729, 0x989d8154, 0x7a1b53c2, 0x604e4982, 0x3f0289f3, 0xa6280055, 0xa1055504, 0x5d436b0, 0x4340f9aa, 0x489b855, 0x28a49144, 0x82451836, 0x148248a3, 0x8b0a9215])
set_option maxRecDepth 10000 in
def packedNum_370 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xca5c5052, 0x85050e03, 0x1468a4a9, 0xd2b28795, 0x2a9cd594, 0x605f3581, 0xb94f2dca, 0x440aaa0d, 0x3aa90175, 0xa65550f0, 0x5d550ae2, 0x562beaa9, 0x36aae1b1, 0xacc60560, 0x4b95a02a, 0x570ae2b6, 0x8b0ae855, 0xab75b95e, 0x81f3600b, 0x54b0aa88, 0x9cabe4e, 0xe6c81758, 0x21151203, 0x6588122c, 0x40d8b182, 0x22ca5b16, 0x3a3e5981, 0xb9680a8b, 0xa5232cf5, 0x56b51275, 0xd84dd6b2, 0x375b49da, 0x6f6cab72, 0x372d41b9, 0xb482c5ac, 0x1b9700b8, 0x5c4122d8, 0xb8b686e, 0xadc1b972, 0x85e5cd28, 0x57407ab7, 0x40aad41b, 0xab586d5d, 0xc1351503, 0x5b036ae, 0x8028bbc6, 0x2af20557, 0x686d3681, 0x557a2d8b, 0x6c129be0, 0x2ea50473, 0x2c07ce00, 0x6d5ec26a, 0x7c8a0b70, 0xbafb181, 0x8b81f384, 0x7ce202e, 0x5bc2ea30, 0x6c8bf246, 0x2fc0b17f, 0x8246002e, 0x182248c0, 0xc2230617, 0x4c203d5f])
set_option maxRecDepth 10000 in
def packedNum_371 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc055856b, 0xd61cab30, 0x809a8d81, 0xd3131618, 0x581562a2, 0x758c02ec, 0x8c12a340, 0xa88e02d3, 0x1c5598d2, 0x5a63cabb, 0x1d03ac81, 0x22b228dd, 0xc9b45649, 0xdd5946da, 0x39012b2a, 0x4aa6847, 0x23c0b4e5, 0x14a658a3, 0x59768ec8, 0x63ab3115, 0xe7401766, 0x41351f03, 0x766ca0b3, 0x72b6c895, 0xd3391619, 0x91456762, 0x7ce902ec, 0x79b22400, 0x3e750176, 0x9c0d5210, 0x4964ca2a, 0x9f2c2cc1, 0xba3205a5, 0x75817681, 0x51d2203e, 0x664a5b2a, 0x68ccf344, 0xae815da0, 0x8256102f, 0xd750aed0, 0x822b0c17, 0xebb05768, 0x60d5880b, 0x75e02b34, 0x20b4bc85, 0x9b1617d8, 0x295b690a, 0x898c0ded, 0x901234c9, 0x28d386e4, 0x52055a80, 0x456a836b, 0x3a06cd58, 0x1d2760dd, 0xa8847514, 0x4edac26e, 0x6b8a3b5a, 0x68ed794b, 0xb63195b0, 0x1565482b, 0xd534acd9, 0x12d36695, 0xc6f8246d, 0xc959b50a])
set_option maxRecDepth 10000 in
def packedNum_372 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x56dc26b6, 0x6032d901, 0xaaa6155b, 0xc05d6c00, 0x55b92b8d, 0xf413b620, 0x6eab8364, 0xca0e9580, 0x5f6e91ba, 0xbc6bedda, 0x26b7ad95, 0xdd06d6f8, 0x115bf8c0, 0x6f42eb80, 0x6ce0d60, 0x2800dd3f, 0x475201d, 0xdc226ead, 0xa3b864e, 0xee294b71, 0xf195c668, 0x737c0ab8, 0x7096ad84, 0x23901356, 0x3015725b, 0x71ca0bae, 0x1c0ab965, 0x4ee49447, 0xba0dd420, 0x657311ba, 0xce09ae6b, 0x2c398155, 0xe805d73e, 0x5dcd08a, 0x4a80f9e0, 0xbebd857, 0xba250d9a, 0x153748a7, 0xdbe2aedc, 0x8afb9456, 0x6e9c5373, 0xa055d48b, 0x340814ba, 0xb0beb985, 0xb99804d9, 0x181b3c80, 0xd52c03e8, 0xf02abac0, 0x3e798175, 0xae0552d0, 0x1f3d40bb, 0xd802a978, 0xba0c0a5, 0x9881f3dc, 0x55dd92a6, 0x76cadbb4, 0x2aee15f, 0x9f2059dd, 0x81a3e80b, 0xd3303e84, 0xca7bbc50, 0xe7d81677, 0x4068fc02, 0x14d00fa1])
set_option maxRecDepth 10000 in
def packedNum_373 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x105cf015, 0x32c2151e, 0x105d3f49, 0x55e302af, 0x94223c80, 0xc8f33507, 0xce151e60, 0x5d7a1a3b, 0xea8caf4c, 0x303d6941, 0xf65607a1, 0x981edae0, 0x7a9283d2, 0x2b4f7156, 0xbde529ef, 0xc757c22a, 0x1f24a0f8, 0xac3e75a, 0x8f79787c, 0x2569f490, 0xd7d22b3e, 0x80cafa85, 0xebec571e, 0x50557dc2, 0x5df54c4f, 0xc82fbd61, 0xb6fc1537, 0xd8195f92, 0x507e9243, 0xfb084fba, 0x2c3ce151, 0xfe8447f2, 0xdd1fe09c, 0x8011bbfe, 0x2d900b65, 0x40558200, 0x94480eb8, 0x2012b8ff, 0x4aa408dd, 0xb0315681, 0xdb60768, 0x5825bac1, 0xbad10545, 0xa4191d20, 0x525881d2, 0x120d9090, 0x252b4085, 0xad064548, 0xfe11e0d8, 0x4d81027b, 0xcb070, 0xb7402156, 0x1065838, 0x551e602d, 0x8402ec1e, 0x2a908130, 0xc245b211, 0x8168480a, 0x213048f3, 0x41242916, 0xf0b04185, 0x407dec02, 0xf7b40bc0, 0x726f0181])
set_option maxRecDepth 10000 in
def packedNum_374 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf4304ee1, 0x281d8640, 0x75ee02b0, 0x6b3cc0c0, 0x80f78258, 0x391621b2, 0x1d876384, 0x1e2c1038, 0xec10076, 0xfe70824, 0x9620ad1, 0x82816be0, 0x4b10c74, 0x443151f1, 0x956888aa, 0xe1b4ad11, 0xc0fbe605, 0xf1213382, 0xc4ee2526, 0x589c9fc4, 0x2b30e15, 0xa41807e2, 0xa0178792, 0xe60d03ef, 0x58324424, 0xa11405c8, 0x54572292, 0x14848b64, 0x2a2b9140, 0x30454136, 0x81488ae, 0xce2b8c1, 0x8b41ac58, 0x7f1583d, 0xc5e5422e, 0x95c8c0a8, 0x6312b918, 0x81ac6213, 0xd198148c, 0xb1ba342d, 0x48d81a46, 0x82a71b83, 0x24720523, 0xd1508e93, 0xa23b4d91, 0xde2c4765, 0xb8fd8247, 0x7a9223c2, 0x548fa3a4, 0x3e2911f4, 0x2ac78156, 0x1f0258f4, 0x4c23f489, 0x9012647e, 0x2b920148, 0x48255241, 0x1349089e, 0x121])
set_option maxRecDepth 10000 in
def packedNum_375 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_365, packedNum_366, packedNum_367, packedNum_368, packedNum_369, packedNum_370, packedNum_371, packedNum_372, packedNum_373, packedNum_374])

def rawVars : List Nat :=
  [packedNum_0, packedNum_1, packedNum_2, packedNum_3, packedNum_4, packedNum_5]

def rootStock : List Nat :=
  [packedNum_6, packedNum_7, packedNum_8, packedNum_9, packedNum_10, 0xffffffff]

theorem rawVars_avail : ∀ u ∈ rawVars, Avail rootStock (canon fullMask u) := by
  intro u hu
  simp only [rawVars, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Or.inr (by decide)

theorem compileBin_aux (gs : List Gate) (hg : ∀ g ∈ gs, legal g) (w bank : List Nat)
    (hw : ∀ u ∈ w, Avail bank (canon fullMask u)) :
    ∃ vs, vs.length ≤ binaryCost gs ∧ BuildsBin fullMask bank vs ∧
      ∀ u ∈ gs.foldl (fun acc g => acc ++ [actionWord acc g]) w, Avail (vs ++ bank) (canon fullMask u) := by
  induction gs generalizing w bank with
  | nil => exact ⟨[], Nat.le_refl _, trivial, by simpa using hw⟩
  | cons g gs ih =>
    have hg0 := hg g List.mem_cons_self
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    set z := actionWord w g
    have hread (i : Nat) : Avail bank (canon fullMask (w.getD i 0)) := by
      by_cases hi : i < w.length
      · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi), canon_zero]; exact Or.inl rfl
    have hstep : Avail bank (canon fullMask z) ∨ (isBinary g = true ∧ GateBin fullMask bank (canon fullMask z)) := by
      obtain ⟨op, args⟩ := g
      obtain ⟨hop, hcap⟩ := hg0
      change op = .and ∨ op = .or ∨ op = .not at hop
      change args.length ≤ 2 at hcap
      rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at hcap
      · rcases hop with rfl | rfl | rfl
        · left; simp [z, actionWord, canon_self]; exact Or.inl rfl
        · left; simp [z, actionWord, canon_zero]; exact Or.inl rfl
        · left; simp [z, actionWord, canon_self]; exact Or.inl rfl
      · rcases hop with rfl | rfl | rfl
        · left; simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
          rw [canon_land]; exact hread i
        · left; simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.or_zero]
          exact hread i
        · left; simp only [z, actionWord, List.head?_cons, Option.map_some, Option.getD_some]
          rw [canon_xor_mask]; exact hread i
      · rcases hop with rfl | rfl | rfl
        · simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
          have h1 : canon fullMask (w.getD i 0 &&& (w.getD j 0 &&& fullMask)) =
              canon fullMask (w.getD i 0 &&& w.getD j 0) := by
            rw [← canon_land fullMask (w.getD i 0 &&& (w.getD j 0 &&& fullMask))]
            rw [← canon_land fullMask (w.getD i 0 &&& w.getD j 0)]
            congr 1; apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_and]
            cases (w.getD i 0).testBit k <;> cases (w.getD j 0).testBit k <;> cases fullMask.testBit k <;> rfl
          rw [h1]
          rcases canon_and_in_binOp fullMask (w.getD i 0) (w.getD j 0) with h0 | hi' | hj' | ⟨op', hop', hbin⟩
          · left; exact Or.inl h0
          · left; rw [hi']; exact hread i
          · left; rw [hj']; exact hread j
          · right; exact ⟨rfl, canon fullMask (w.getD i 0), canon fullMask (w.getD j 0), op', hop', hread i, hread j, hbin⟩
        · simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.or_zero]
          rcases canon_or_in_binOp fullMask (w.getD i 0) (w.getD j 0) with h0 | hi' | hj' | ⟨op', hop', hbin⟩
          · left; exact Or.inl h0
          · left; rw [hi']; exact hread i
          · left; rw [hj']; exact hread j
          · right; exact ⟨rfl, canon fullMask (w.getD i 0), canon fullMask (w.getD j 0), op', hop', hread i, hread j, hbin⟩
        · left; simp only [z, actionWord, List.head?_cons, Option.map_some, Option.getD_some]
          rw [canon_xor_mask]; exact hread i
    rcases hstep with hav | ⟨hbin, hgate⟩
    · have hw' : ∀ u ∈ w ++ [z], Avail bank (canon fullMask u) := by
        intro u hu; rcases List.mem_append.mp hu with hu | hu
        · exact hw u hu
        · rw [List.mem_singleton.mp hu]; exact hav
      obtain ⟨vs, hlen, hbd, hall⟩ := ih hgs (w ++ [z]) bank hw'
      have hbc : binaryCost gs ≤ binaryCost (g :: gs) := by
        unfold binaryCost; simp only [List.filter]; cases isBinary g <;> simp
      exact ⟨vs, Nat.le_trans hlen hbc, hbd, hall⟩
    · set cz := canon fullMask z
      have hw' : ∀ u ∈ w ++ [z], Avail (cz :: bank) (canon fullMask u) := by
        intro u hu; rcases List.mem_append.mp hu with hu | hu
        · exact avail_weaken (fun a ha => List.mem_cons_of_mem _ ha) (hw u hu)
        · rw [List.mem_singleton.mp hu]; exact Or.inr List.mem_cons_self
      obtain ⟨vs, hlen, hbd, hall⟩ := ih hgs (w ++ [z]) (cz :: bank) hw'
      have hbc : binaryCost (g :: gs) = binaryCost gs + 1 := by
        unfold binaryCost; simp [hbin]
      refine ⟨cz :: vs, by simp only [List.length_cons, hbc]; omega, ⟨hgate, hbd⟩, ?_⟩
      intro u hu
      exact avail_weaken (fun a ha => by simp only [List.mem_append, List.mem_cons] at ha ⊢; tauto) (hall u hu)


theorem foldl_evalBit (gs : List Gate) (hg : ∀ g ∈ gs, legal g) (w : List Nat) {k : Nat} (hk : k < 64) :
    gs.foldl stepBool (w.map (evalBit k)) =
      (gs.foldl (fun acc g => acc ++ [actionWord acc g]) w).map (evalBit k) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [actionWord_spec w g (hg g List.mem_cons_self) hk]
    exact ih (fun x hx => hg x (List.mem_cons_of_mem _ hx)) (w ++ [actionWord w g])

set_option maxHeartbeats 0 in
theorem rawVars_ofFn (x : Fin 6 → Bool) :
    List.ofFn x = rawVars.map (evalBit (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0)) := by
  revert x
  decide +kernel

set_option maxHeartbeats 0 in
theorem sum_bits_n (m : Nat) (hm : m < 64) :
    (∑ i : Fin 6, if m.testBit i.val then 2 ^ (i : Nat) else 0) = m := by
  revert m
  decide +kernel

abbrev BoolImp (a b : Bool) : Prop := a = true → b = true

theorem related_get {a b : List Bool} (h : List.Forall₂ BoolImp a b) (i : Nat) :
    BoolImp (a.getD i false) (b.getD i false) := by
  induction h generalizing i with
  | nil => simp [BoolImp]
  | cons hab h ih =>
    cases i with
    | zero => simpa using hab
    | succ i => simpa using ih i

theorem related_reads {a b : List Bool} (h : List.Forall₂ BoolImp a b) (is : List Nat) :
    List.Forall₂ BoolImp (is.map fun i => a.getD i false) (is.map fun i => b.getD i false) := by
  induction is with
  | nil => exact .nil
  | cons i is ih => exact .cons (related_get h i) ih

theorem related_all {a b : List Bool} (h : List.Forall₂ BoolImp a b) :
    BoolImp (a.all id) (b.all id) := by
  induction h with
  | nil => intro h; rfl
  | cons hab h ih =>
    intro hz
    simp only [List.all_cons, id_eq, Bool.and_eq_true] at hz ⊢
    exact ⟨hab hz.1, ih hz.2⟩

theorem related_any {a b : List Bool} (h : List.Forall₂ BoolImp a b) :
    BoolImp (a.any id) (b.any id) := by
  induction h with
  | nil => simp [BoolImp]
  | cons hab h ih =>
    intro hz
    simp only [List.any_cons, id_eq, Bool.or_eq_true] at hz ⊢
    exact hz.elim (fun hx => Or.inl (hab hx)) (fun hx => Or.inr (ih hx))

theorem related_append {a b c d : List Bool}
    (h : List.Forall₂ BoolImp a b) (k : List.Forall₂ BoolImp c d) :
    List.Forall₂ BoolImp (a ++ c) (b ++ d) := by
  induction h with
  | nil => exact k
  | cons hab h ih => exact .cons hab ih

def monoStep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem related_step {a b : List Bool} {g : Gate}
    (hg : g.op = .and ∨ g.op = .or) (h : List.Forall₂ BoolImp a b) :
    List.Forall₂ BoolImp (monoStep a g) (monoStep b g) := by
  have hr := related_reads h g.inputs
  apply related_append h
  apply List.Forall₂.cons _ List.Forall₂.nil
  rcases hg with hg | hg
  · simpa [hg, GateOp.eval] using related_all hr
  · simpa [hg, GateOp.eval] using related_any hr

theorem related_fold (gs : List Gate) (hg : ∀ g ∈ gs, g.op = .and ∨ g.op = .or)
    {a b : List Bool} (h : List.Forall₂ BoolImp a b) :
    List.Forall₂ BoolImp (gs.foldl monoStep a) (gs.foldl monoStep b) := by
  induction gs generalizing a b with
  | nil => exact h
  | cons g gs ih =>
    simp only [List.foldl_cons]
    exact ih (fun g hmem => hg g (List.mem_cons_of_mem _ hmem))
      (related_step (hg g List.mem_cons_self) h)


def Below (w v : List Bool) : Prop :=
  w.length = v.length ∧ ∀ i, w.getD i false = true → v.getD i false = true

def plain (g : Gate) : Prop := g.op = GateOp.and ∨ g.op = GateOp.or

theorem below_snoc {w v : List Bool} (h : Below w v) {c e : Bool} (hc : c = true → e = true) :
    Below (w ++ [c]) (v ++ [e]) := by
  refine ⟨by simp [h.1], fun i hi => ?_⟩
  rcases Nat.lt_trichotomy i w.length with lt | eq | gt
  · rw [List.getD_append _ _ _ _ lt] at hi
    rw [List.getD_append _ _ _ _ (h.1 ▸ lt)]
    exact h.2 i hi
  · subst eq
    rw [List.getD_append_right _ _ _ _ (Nat.le_refl _)] at hi
    rw [h.1, List.getD_append_right _ _ _ _ (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getD_cons_zero] at hi ⊢
    exact hc hi
  · rw [List.getD_eq_default _ _ (by simp; omega)] at hi
    exact absurd hi (by simp)

theorem below_step {w v : List Bool} (h : Below w v) (g : Gate) (hg : plain g) :
    Below (stepBool w g) (stepBool v g) := by
  apply below_snoc h
  rcases hg with e | e
  · rw [e]
    simp only [GateOp.eval, List.all_eq_true, List.mem_map, id]
    rintro all x ⟨j, hj, rfl⟩
    exact h.2 j (all _ ⟨j, hj, rfl⟩)
  · rw [e]
    simp only [GateOp.eval, List.any_eq_true, List.mem_map, id]
    rintro ⟨x, ⟨j, hj, rfl⟩, hx⟩
    exact ⟨_, ⟨j, hj, rfl⟩, h.2 j hx⟩

theorem below_fold (gs : List Gate) (hg : ∀ g ∈ gs, plain g) :
    ∀ {w v : List Bool}, Below w v → Below (gs.foldl stepBool w) (gs.foldl stepBool v) := by
  induction gs with
  | nil => intro w v h; exact h
  | cons g gs ih =>
    intro w v h
    exact ih (fun t ht => hg t (List.mem_cons_of_mem _ ht)) (below_step h g (hg g List.mem_cons_self))

theorem below_inputs {m : Nat} (x y : Fin m → Bool) (hxy : ∀ j, x j = true → y j = true) :
    Below (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp, fun i hi => ?_⟩
  by_cases h : i < m
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, h, dite_true, Option.getD_some] at hi ⊢
    exact hxy _ hi
  · rw [List.getD_eq_default _ _ (by simp; omega)] at hi
    exact absurd hi (by simp)

theorem eval_fold (gs : List Gate) (o : Nat) (x : List Bool) :
    Circuit.eval ⟨gs, o⟩ x = (gs.foldl stepBool x).getD o false := rfl

theorem no_not {m : Nat} (gs : List Gate) (o : Nat) (hg : ∀ g ∈ gs, plain g)
    (x y : Fin m → Bool) (hxy : ∀ j, x j = true → y j = true)
    (hx : Circuit.eval ⟨gs, o⟩ (List.ofFn x) = true) : Circuit.eval ⟨gs, o⟩ (List.ofFn y) = true := by
  rw [eval_fold] at hx ⊢
  exact (below_fold gs hg (below_inputs x y hxy)).2 o hx

def reads (g : Gate) (w : List Bool) : Bool := (g.inputs.map fun i => w.getD i false).headD false

theorem reads_below (g : Gate) {w v : List Bool} (h : Below w v) (hr : reads g w = true) :
    reads g v = true := by
  unfold reads at hr ⊢
  cases hi : g.inputs with
  | nil => rw [hi] at hr; simp at hr
  | cons a rest =>
    rw [hi] at hr
    simp only [List.map_cons, List.headD_cons] at hr ⊢
    exact h.2 a hr

theorem one_drop {m : Nat} (pre post : List Gate) (g : Gate) (o : Nat) (hg : g.op = GateOp.not)
    (hpre : ∀ t ∈ pre, plain t) (hpost : ∀ t ∈ post, plain t)
    (x y : Fin m → Bool) (hxy : ∀ j, x j = true → y j = true)
    (hx : Circuit.eval ⟨pre ++ g :: post, o⟩ (List.ofFn x) = true)
    (hy : Circuit.eval ⟨pre ++ g :: post, o⟩ (List.ofFn y) = false) :
    reads g (pre.foldl stepBool (List.ofFn x)) = false ∧ reads g (pre.foldl stepBool (List.ofFn y)) = true := by
  have early := below_fold pre hpre (below_inputs x y hxy)
  rw [eval_fold, List.foldl_append, List.foldl_cons] at hx hy
  have shape (w : List Bool) : stepBool w g = w ++ [!reads g w] := by
    simp only [stepBool, hg, GateOp.eval, reads]
  rw [shape] at hx hy
  cases rx : reads g (pre.foldl stepBool (List.ofFn x)) <;>
    cases ry : reads g (pre.foldl stepBool (List.ofFn y))
  · rw [rx] at hx; rw [ry] at hy
    have late := below_fold post hpost (below_snoc early (c := !false) (e := !false) id)
    rw [late.2 o hx] at hy
    exact absurd hy (by simp)
  · exact ⟨rfl, rfl⟩
  · rw [reads_below g early rx] at ry
    exact absurd ry (by simp)
  · rw [rx] at hx; rw [ry] at hy
    have late := below_fold post hpost (below_snoc early (c := !true) (e := !true) id)
    rw [late.2 o hx] at hy
    exact absurd hy (by simp)

theorem two_drops {m : Nat} (pre post : List Gate) (g : Gate) (o : Nat) (hg : g.op = GateOp.not)
    (hpre : ∀ t ∈ pre, plain t) (hpost : ∀ t ∈ post, plain t)
    (x1 x2 x3 x4 : Fin m → Bool)
    (h12 : ∀ j, x1 j = true → x2 j = true) (h23 : ∀ j, x2 j = true → x3 j = true)
    (h34 : ∀ j, x3 j = true → x4 j = true)
    (e1 : Circuit.eval ⟨pre ++ g :: post, o⟩ (List.ofFn x1) = true)
    (e2 : Circuit.eval ⟨pre ++ g :: post, o⟩ (List.ofFn x2) = false)
    (e3 : Circuit.eval ⟨pre ++ g :: post, o⟩ (List.ofFn x3) = true)
    (e4 : Circuit.eval ⟨pre ++ g :: post, o⟩ (List.ofFn x4) = false) : False := by
  have a := (one_drop pre post g o hg hpre hpost x1 x2 h12 e1 e2).2
  have b := (one_drop pre post g o hg hpre hpost x3 x4 h34 e3 e4).1
  rw [reads_below g (below_fold pre hpre (below_inputs x2 x3 h23)) a] at b
  exact absurd b (by simp)

theorem split_not (gs : List Gate) (hl : ∀ g ∈ gs, legal g) :
    (∀ g ∈ gs, plain g) ∨
    (binaryCost gs + 1 ≤ gs.length ∧ ∃ pre g post, gs = pre ++ g :: post ∧ g.op = GateOp.not ∧
      (∀ t ∈ pre, plain t) ∧ (∀ t ∈ post, plain t)) ∨
    binaryCost gs + 2 ≤ gs.length := by
  induction gs with
  | nil => exact .inl (by simp)
  | cons a t ih =>
    have cap : binaryCost t ≤ t.length := List.length_filter_le _ _
    rcases (hl a List.mem_cons_self).1 with op | op | op
    all_goals have ih := ih (fun g hg => hl g (List.mem_cons_of_mem _ hg))
    · have cost : binaryCost (a :: t) = binaryCost t + 1 := by simp [binaryCost, isBinary, op]
      rcases ih with h0 | ⟨c, pre, g, post, e, hg, hpre, hpost⟩ | h2
      · exact .inl (by
          intro g hg
          rcases List.mem_cons.mp hg with rfl | hg
          · exact .inl op
          · exact h0 g hg)
      · refine .inr (.inl ⟨by rw [cost, List.length_cons]; omega, a :: pre, g, post, by rw [e]; rfl, hg, ?_, hpost⟩)
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact .inl op
        · exact hpre u hu
      · exact .inr (.inr (by rw [cost, List.length_cons]; omega))
    · have cost : binaryCost (a :: t) = binaryCost t + 1 := by simp [binaryCost, isBinary, op]
      rcases ih with h0 | ⟨c, pre, g, post, e, hg, hpre, hpost⟩ | h2
      · exact .inl (by
          intro g hg
          rcases List.mem_cons.mp hg with rfl | hg
          · exact .inr op
          · exact h0 g hg)
      · refine .inr (.inl ⟨by rw [cost, List.length_cons]; omega, a :: pre, g, post, by rw [e]; rfl, hg, ?_, hpost⟩)
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact .inr op
        · exact hpre u hu
      · exact .inr (.inr (by rw [cost, List.length_cons]; omega))
    · have cost : binaryCost (a :: t) = binaryCost t := by simp [binaryCost, isBinary, op]
      rcases ih with h0 | ⟨c, pre, g, post, e, hg, hpre, hpost⟩ | h2
      · exact .inr (.inl ⟨by rw [cost, List.length_cons]; omega, [], a, t, rfl, op, by simp, h0⟩)
      · exact .inr (.inr (by rw [cost, List.length_cons]; omega))
      · exact .inr (.inr (by rw [cost, List.length_cons]; omega))

theorem size_from_lowerBin_two_not (target k : Nat)
    (hlow : LowerBin fullMask rootStock (canon fullMask target) k)
    (h1 : target.testBit 0 = true) (h2 : target.testBit 2 = false)
    (h3 : target.testBit 7 = true) (h4 : target.testBit 23 = false) :
    ∀ s : Nat, HasCircuitSize 6 (fun x : Fin 6 → Bool =>
      Nat.testBit target (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0)) s → k + 2 ≤ s := by
  intro s ⟨C, hfan, hsize, hC⟩
  have hleg : ∀ g ∈ C.gates, legal g := by
    intro g hg
    obtain ⟨hop, hlen⟩ := hfan g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    exact ⟨hop, hlen⟩
  let q1 : Fin 6 → Bool := fun i => (0 : Nat).testBit i.val
  let q2 : Fin 6 → Bool := fun i => (2 : Nat).testBit i.val
  let q3 : Fin 6 → Bool := fun i => (7 : Nat).testBit i.val
  let q4 : Fin 6 → Bool := fun i => (23 : Nat).testBit i.val
  have e1 : C.eval (List.ofFn q1) = true := by
    have ht := hC q1; dsimp only [q1] at ht
    rwa [sum_bits_n 0 (by omega), h1] at ht
  have e2 : C.eval (List.ofFn q2) = false := by
    have ht := hC q2; dsimp only [q2] at ht
    rwa [sum_bits_n 2 (by omega), h2] at ht
  have e3 : C.eval (List.ofFn q3) = true := by
    have ht := hC q3; dsimp only [q3] at ht
    rwa [sum_bits_n 7 (by omega), h3] at ht
  have e4 : C.eval (List.ofFn q4) = false := by
    have ht := hC q4; dsimp only [q4] at ht
    rwa [sum_bits_n 23 (by omega), h4] at ht
  have le12 : ∀ j : Fin 6, q1 j = true → q2 j = true := by dsimp only [q1, q2]; decide
  have le23 : ∀ j : Fin 6, q2 j = true → q3 j = true := by dsimp only [q2, q3]; decide
  have le34 : ∀ j : Fin 6, q3 j = true → q4 j = true := by dsimp only [q3, q4]; decide
  have hshort : binaryCost C.gates + 2 ≤ C.gates.length := by
    rcases split_not C.gates hleg with h0 | ⟨-, pre, g, post, eqg, hg, hpre, hpost⟩ | h2le
    · have hc := no_not C.gates C.output h0 q1 q2 le12 e1
      rw [e2] at hc; exact absurd hc (by simp)
    · have val (x : Fin 6 → Bool) : Circuit.eval ⟨pre ++ g :: post, C.output⟩ (List.ofFn x) = C.eval (List.ofFn x) := by
        rw [← eqg]
      exact (two_drops pre post g C.output hg hpre hpost q1 q2 q3 q4 le12 le23 le34
        ((val q1).trans e1) ((val q2).trans e2) ((val q3).trans e3) ((val q4).trans e4)).elim
    · exact h2le
  obtain ⟨vs, hvlen, hvbd, hvhit⟩ := compileBin_aux C.gates hleg rawVars rootStock rawVars_avail
  set finalW := C.gates.foldl (fun acc g => acc ++ [actionWord acc g]) rawVars
  have hout_eq : finalW.getD C.output 0 &&& fullMask = target &&& fullMask := by
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 64
    · have hfm := fullMask_bit hk
      simp only [Nat.testBit_and, hfm, Bool.and_true]
      let x : Fin 6 → Bool := fun i => k.testBit i.val
      have hxidx : (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) = k := sum_bits_n k hk
      have h1 := hC x
      dsimp only at h1
      rw [hxidx, rawVars_ofFn x, hxidx] at h1
      change (C.gates.foldl stepBool (rawVars.map (evalBit k))).getD C.output false = target.testBit k at h1
      rw [foldl_evalBit C.gates hleg rawVars hk, readBit] at h1
      exact h1
    · have hfm0 : fullMask.testBit k = false := by
        rw [fullMask_eq, Nat.testBit_two_pow_sub_one]; simp [hk]
      simp [Nat.testBit_and, hfm0]
  have hout_avail : Avail (vs ++ rootStock) (canon fullMask target) := by
    rw [← canon_land fullMask target, ← hout_eq, canon_land]
    by_cases hi : C.output < finalW.length
    · exact hvhit _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi), canon_zero]; exact Or.inl rfl
  have hge := hlow vs hvbd hout_avail
  have hcsz : C.size = C.gates.length := rfl
  omega

def memN (z : Nat) (l : List Nat) : Bool :=
  List.rec false (fun w _ ih => Bool.rec ih true (Nat.beq z w)) l

theorem memN_eq (z : Nat) (l : List Nat) : memN z l = l.contains z := by
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem]
  induction l with
  | nil => simp [memN]
  | cons w ws ih =>
    change Bool.rec (memN z ws) true (Nat.beq z w) = true ↔ z ∈ w :: ws
    cases h : Nat.beq z w
    · have hne : z ≠ w := ne_of_beq_false h
      simp [ih, hne]
    · have heq : z = w := Nat.eq_of_beq_eq_true h
      simp [heq]

def allN (p : Nat → Bool) (l : List Nat) : Bool :=
  List.rec true (fun w _ ih => Bool.rec false ih (p w)) l

theorem allN_eq (p : Nat → Bool) (l : List Nat) : allN p l = l.all p := by
  induction l with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec false (allN p ws) (p w) = (p w && ws.all p)
    rw [ih]; cases p w <;> rfl

def lenN (l : List Nat) : Nat :=
  List.rec 0 (fun _ _ ih => Nat.add ih 1) l

theorem lenN_eq (l : List Nat) : lenN l = l.length := by
  induction l with
  | nil => rfl
  | cons _ ws ih => change Nat.add (lenN ws) 1 = ws.length + 1; rw [ih]

def appN (l r : List Nat) : List Nat :=
  List.rec r (fun w _ ih => w :: ih) l

theorem appN_eq (l r : List Nat) : appN l r = l ++ r := by
  induction l with
  | nil => rfl
  | cons w ws ih => change w :: appN ws r = w :: (ws ++ r); rw [ih]

def revAccN {α : Type} (l acc : List α) : List α :=
  (List.rec (motive := fun _ => List α → List α) (fun a => a) (fun w _ ih a => ih (w :: a)) l) acc

theorem revAccN_eq {α : Type} (l acc : List α) : revAccN l acc = l.reverse ++ acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons w ws ih =>
    change revAccN ws (w :: acc) = (w :: ws).reverse ++ acc
    rw [ih, List.reverse_cons, List.append_assoc]; rfl

def getDN (l : List Nat) (i : Nat) : Nat :=
  (List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun w _ ih k => Nat.rec w (fun m _ => ih m) k) l) i

theorem getDN_eq (l : List Nat) (i : Nat) : getDN l i = l.getD i 0 := by
  induction l generalizing i with
  | nil => rfl
  | cons w ws ih =>
    cases i with
    | zero => rfl
    | succ m => change getDN ws m = (w :: ws).getD (m + 1) 0; rw [ih]; rfl

def eqListN (l1 : List Nat) : List Nat → Bool :=
  List.rec
    (fun l2 => List.rec true (fun _ _ _ => false) l2)
    (fun x _ ih l2 => List.rec false (fun y ys _ => Bool.rec false (ih ys) (Nat.beq x y)) l2) l1

theorem eqListN_eq (l1 l2 : List Nat) : eqListN l1 l2 = (l1 == l2) := by
  induction l1 generalizing l2 with
  | nil => cases l2 <;> rfl
  | cons x xs ih =>
    cases l2 with
    | nil => rfl
    | cons y ys =>
      change Bool.rec false (eqListN xs ys) (Nat.beq x y) = ((x :: xs) == (y :: ys))
      rw [ih]
      by_cases h : x = y
      · subst h; simp [Nat.beq_refl]
      · have h1 : Nat.beq x y = false := beq_false_ne h
        have h2 : (x == y) = false := beq_false_of_ne h
        simp [h1, h2]

def canonF (mask w : Nat) : Nat :=
  let v := Nat.land w mask
  Bool.rec
    (Bool.rec
      (let iv := Nat.xor mask v
       Bool.rec iv v (Nat.blt v iv))
      0 (Nat.beq v mask))
    0 (Nat.beq v 0)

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
  unfold binOpF binOp bsel
  simp only [canonF_eq]
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> rfl

def dagPartF (ws : List Nat) : Nat → Nat → Bool :=
  List.rec
    (fun p n => Bool.rec (Nat.beq n 0) true (Nat.beq p 0))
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

theorem dagPartF_eq (ws : List Nat) (p n : Nat) : dagPartF ws p n = dagPart ws p n := by
  induction ws generalizing p n with
  | nil =>
    change Bool.rec (Nat.beq n 0) true (Nat.beq p 0) = (Nat.beq p 0 || Nat.beq n 0)
    cases Nat.beq p 0 <;> rfl
  | cons w ws ih =>
    change Bool.rec (Bool.rec (forceW (Nat.land p w) (fun up =>
      forceW (Nat.land n w) (fun down =>
        Bool.rec false (forceW (Nat.xor p up) (fun offP => forceW (Nat.xor n down) (dagPartF ws offP)))
          (dagPartF ws up down)))) true (Nat.beq n 0)) true (Nat.beq p 0) =
      ((Nat.beq p 0 || Nat.beq n 0) || forceW (p &&& w) (fun up =>
        forceW (n &&& w) (fun down => dagPart ws up down &&
          forceW (p ^^^ up) (fun offP => forceW (n ^^^ down) (dagPart ws offP)))))
    simp only [forceW_eq]
    cases Nat.beq p 0
    · cases Nat.beq n 0
      · change Bool.rec false (dagPartF ws _ _) (dagPartF ws _ _) = (dagPart ws _ _ && dagPart ws _ _)
        rw [ih, ih]; cases dagPart ws (p &&& w) (n &&& w) <;> rfl
      · rfl
    · rfl

def flatCountF (cut : Nat) (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ cnt =>
    let v := Nat.land w cut
    Bool.rec (Bool.rec cnt (Nat.add cnt 1) (Nat.beq v cut)) (Nat.add cnt 1) (Nat.beq v 0)) ws

theorem flatCountF_eq (cut : Nat) (ws : List Nat) : flatCountF cut ws = flatCount cut ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec (Bool.rec (flatCountF cut ws) (Nat.add (flatCountF cut ws) 1) (Nat.beq (Nat.land w cut) cut))
      (Nat.add (flatCountF cut ws) 1) (Nat.beq (Nat.land w cut) 0) =
      bsel (Nat.beq (canon cut w) 0) (flatCount cut ws + 1) (flatCount cut ws)
    rw [ih]
    rcases canon_cases cut w with ⟨h0, h1 | h2⟩ | ⟨hne, _⟩
    · have hb : Nat.beq (Nat.land w cut) 0 = true := Nat.beq_eq.mpr h1
      rw [h0, hb, Nat.beq_refl]; rfl
    · have hb : Nat.beq (Nat.land w cut) cut = true := Nat.beq_eq.mpr h2
      rw [h0, hb, Nat.beq_refl]; cases Nat.beq (Nat.land w cut) 0 <;> rfl
    · have h1 : Nat.beq (Nat.land w cut) 0 = false := beq_false_ne (fun e => by
        change w &&& cut = 0 at e; exact hne (by unfold canon; dsimp only; rw [e]; simp [bsel]))
      have h2 : Nat.beq (Nat.land w cut) cut = false := beq_false_ne (fun e => by
        change w &&& cut = cut at e; exact hne (by unfold canon; dsimp only; rw [e]; simp [bsel]))
      rw [h1, h2, beq_false_ne hne]; rfl

def availBF (bank : List Nat) (w : Nat) : Bool :=
  Bool.rec (memN w bank) true (Nat.beq w 0)

theorem availBF_eq (bank : List Nat) (w : Nat) : availBF bank w = availB bank w := by
  unfold availBF availB; rw [memN_eq]; cases Nat.beq w 0 <;> rfl

def recipeGateBinF (cut : Nat) (bank : List Nat) (vc ac bc : Nat) : Bool :=
  Bool.rec false
    (Bool.rec false
      (Bool.rec
        (Bool.rec
          (Bool.rec (Nat.beq vc (binOpF cut 3 ac bc)) true (Nat.beq vc (binOpF cut 2 ac bc)))
          true (Nat.beq vc (binOpF cut 1 ac bc)))
        true (Nat.beq vc (binOpF cut 0 ac bc)))
      (availBF bank bc))
    (availBF bank ac)

theorem recipeGateBinF_eq (cut : Nat) (bank : List Nat) (vc ac bc : Nat) :
    recipeGateBinF cut bank vc ac bc = recipeGateBin cut bank vc ac bc := by
  unfold recipeGateBinF recipeGateBin
  simp only [availBF_eq, binOpF_eq]
  cases availB bank ac <;> cases availB bank bc <;>
    cases Nat.beq vc (binOp cut 0 ac bc) <;> cases Nat.beq vc (binOp cut 1 ac bc) <;>
    cases Nat.beq vc (binOp cut 2 ac bc) <;> cases Nat.beq vc (binOp cut 3 ac bc) <;> rfl

def addUniqF (w : Nat) (l : List Nat) : List Nat :=
  Bool.rec (w :: l) l (memN w l)

theorem addUniqF_eq (w : Nat) (l : List Nat) : addUniqF w l = addUniq w l := by
  unfold addUniqF addUniq; rw [memN_eq]; cases l.contains w <;> rfl

def recipeStartF (cut : Nat) (stock ws : List Nat) : List Nat :=
  List.rec [] (fun w _ acc =>
    let v := canonF cut w
    Bool.rec (addUniqF v acc) acc (availBF stock v)) ws

theorem recipeStartF_eq (cut : Nat) (stock ws : List Nat) : recipeStartF cut stock ws = recipeStart cut stock ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec (addUniqF (canonF cut w) (recipeStartF cut stock ws)) (recipeStartF cut stock ws) (availBF stock (canonF cut w)) =
      (if availB stock (canon cut w) then recipeStart cut stock ws else addUniq (canon cut w) (recipeStart cut stock ws))
    rw [ih, canonF_eq, availBF_eq, addUniqF_eq]; cases availB stock (canon cut w) <;> rfl

def recipeCloseF (cut : Nat) (stock : List Nat) (hist : List (Nat × Nat × Nat)) (needed : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun acc => acc)
    (fun (w, a, b) _ next acc =>
      let v := canonF cut w
      Bool.rec (next acc)
        (let va := canonF cut a
         let vb := canonF cut b
         let acc1 := Bool.rec (addUniqF va acc) acc (availBF stock va)
         let acc2 := Bool.rec (addUniqF vb acc1) acc1 (availBF stock vb)
         next acc2)
        (memN v acc)) hist needed

theorem recipeCloseF_eq (cut : Nat) (stock : List Nat) (hist : List (Nat × Nat × Nat)) (needed : List Nat) :
    recipeCloseF cut stock hist needed = recipeClose cut stock hist needed := by
  induction hist generalizing needed with
  | nil => rfl
  | cons rec hist ih =>
    obtain ⟨w, a, b⟩ := rec
    have hL : recipeCloseF cut stock ((w, a, b) :: hist) needed =
        Bool.rec (recipeCloseF cut stock hist needed)
          (let va := canonF cut a; let vb := canonF cut b
           let acc1 := Bool.rec (addUniqF va needed) needed (availBF stock va)
           let acc2 := Bool.rec (addUniqF vb acc1) acc1 (availBF stock vb)
           recipeCloseF cut stock hist acc2)
          (memN (canonF cut w) needed) := rfl
    have hR : recipeClose cut stock ((w, a, b) :: hist) needed =
        (if needed.contains (canon cut w) then
          let va := canon cut a; let vb := canon cut b
          let acc1 := if availB stock va then needed else addUniq va needed
          let acc2 := if availB stock vb then acc1 else addUniq vb acc1
          recipeClose cut stock hist acc2
        else recipeClose cut stock hist needed) := rfl
    rw [hL, hR]; dsimp only
    simp only [canonF_eq, memN_eq, availBF_eq, addUniqF_eq]
    cases needed.contains (canon cut w)
    · exact ih needed
    · dsimp only; rw [ih]
      cases availB stock (canon cut a) <;> cases availB stock (canon cut b) <;> rfl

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

theorem replayRecF_eq (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) :
    replayRecF cut needed hist bank = replayRec cut needed hist bank := by
  induction hist generalizing bank with
  | nil => rfl
  | cons rec hist ih =>
    obtain ⟨w, a, b⟩ := rec
    have hL : replayRecF cut needed ((w, a, b) :: hist) bank =
        let v := canonF cut w
        Bool.rec (replayRecF cut needed hist bank)
          (Bool.rec
            (Bool.rec (replayRecF cut needed hist bank) (v :: replayRecF cut needed hist (v :: bank))
              (recipeGateBinF cut bank v (canonF cut a) (canonF cut b)))
            (replayRecF cut needed hist bank) (availBF bank v))
          (memN v needed) := rfl
    have hR : replayRec cut needed ((w, a, b) :: hist) bank =
        (let v := canon cut w
         if needed.contains v && !(availB bank v) && recipeGateBin cut bank v (canon cut a) (canon cut b) then
           v :: replayRec cut needed hist (v :: bank)
         else replayRec cut needed hist bank) := rfl
    rw [hL, hR]; dsimp only
    simp only [canonF_eq, memN_eq, availBF_eq, recipeGateBinF_eq]
    rw [ih bank, ih (canon cut w :: bank)]
    cases needed.contains (canon cut w) <;> cases availB bank (canon cut w) <;>
      cases recipeGateBin cut bank (canon cut w) (canon cut a) (canon cut b) <;> rfl

def boundClosesF (state : Nat × List Nat × List (Nat × Nat × Nat))
    (bound : Nat × List Nat × Nat × Nat) : Bool :=
  let (cut, stock, lower, _) := bound
  let (fuel, ws, hist) := state
  forceW (Nat.sub fuel (flatCountF cut ws)) (fun rem =>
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

theorem boundClosesF_eq {target : Nat} {state : Nat × List Nat × List (Nat × Nat × Nat)}
    {bound : Nat × List Nat × Nat × Nat}
    (hg : canon bound.1 target = bound.2.2.2) (hnz : bound.2.2.2 ≠ 0) :
    boundClosesF state bound = boundCloses target state bound := by
  obtain ⟨fuel, ws, hist⟩ := state
  obtain ⟨cut, stock, lower, bgoal⟩ := bound
  dsimp only at hg hnz
  unfold boundClosesF boundCloses
  simp only [forceW_eq, forceWs_eq, flatCountF_eq, recipeStartF_eq, recipeCloseF_eq,
    replayRecF_eq, revAccN_eq, List.append_nil, lenN_eq, allN_eq, appN_eq, availBF_eq, canonF_eq,
    hg, Nat.beq_refl, beq_false_ne hnz, Bool.not_false, Bool.and_true, Bool.true_and]
  cases Nat.blt (fuel - flatCount cut ws) lower
  · rfl
  · cases Nat.blt ((recipeStart cut stock ws).length + (fuel - flatCount cut ws)) lower
    · rfl
    · cases Nat.blt ((recipeClose cut stock hist (recipeStart cut stock ws)).length + (fuel - flatCount cut ws)) lower
      · rfl
      · cases Nat.blt ((replayRec cut (recipeClose cut stock hist (recipeStart cut stock ws)) hist.reverse stock).length + (fuel - flatCount cut ws)) lower <;> rfl

def knownClosesF (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  List.rec false (fun b _ rest => Bool.rec rest true (boundClosesF state b)) bounds

theorem knownClosesF_eq {target : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 target = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    knownClosesF bounds state = knownCloses target bounds state := by
  induction bounds with
  | nil => rfl
  | cons b bs ih =>
    change Bool.rec (knownClosesF bs state) true (boundClosesF state b) =
      (boundCloses target state b || knownCloses target bs state)
    have h0 := hgoals b List.mem_cons_self
    rw [boundClosesF_eq h0.1 h0.2, ih (fun x hx => hgoals x (List.mem_cons_of_mem _ hx))]
    cases boundCloses target state b <;> rfl

def insertSortedF (x : Nat) (l : List Nat) : List Nat :=
  List.rec [x] (fun y ys ih => Bool.rec (y :: ih) (x :: y :: ys) (Nat.ble x y)) l

theorem insertSortedF_eq (x : Nat) (l : List Nat) : insertSortedF x l = insertSorted x l := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    change Bool.rec (y :: insertSortedF x ys) (x :: y :: ys) (Nat.ble x y) =
      bsel (Nat.ble x y) (x :: y :: ys) (y :: insertSorted x ys)
    rw [ih]; cases Nat.ble x y <;> rfl

def dropValF (drop : Bool) (x : Nat) (l : List Nat) : List Nat :=
  Bool.rec l (List.rec [] (fun y _ ih => Bool.rec (y :: ih) ih (Nat.beq y x)) l) drop

theorem dropValF_eq (drop : Bool) (x : Nat) (l : List Nat) : dropValF drop x l = dropVal drop x l := by
  cases drop
  · rfl
  · induction l with
    | nil => rfl
    | cons y ys ih =>
      change Bool.rec (y :: dropValF true x ys) (dropValF true x ys) (Nat.beq y x) =
        bsel (Nat.beq y x) (dropVal true x ys) (y :: dropVal true x ys)
      rw [ih]; cases Nat.beq y x <;> rfl

def subsetWordsF (stock : List Nat) (bits : Nat) : List Nat :=
  (List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun w _ ih b =>
      let rest := ih (Nat.shiftRight b 1)
      Bool.rec rest (insertSortedF w rest) (Nat.beq (Nat.land b 1) 1)) stock) bits

theorem subsetWordsF_eq (stock : List Nat) (bits : Nat) : subsetWordsF stock bits = subsetWords stock bits := by
  induction stock generalizing bits with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (subsetWordsF xs (Nat.shiftRight bits 1))
      (insertSortedF x (subsetWordsF xs (Nat.shiftRight bits 1))) (Nat.beq (Nat.land bits 1) 1) =
      bsel (Nat.beq (bits &&& 1) 1) (insertSorted x (subsetWords xs (bits >>> 1))) (subsetWords xs (bits >>> 1))
    rw [ih, insertSortedF_eq]; cases Nat.beq (bits &&& 1) 1 <;> rfl

def childStateF (mask token : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, hist) := state
  let keep := Nat.land token 3
  let op := Nat.land (Nat.shiftRight token 2) 3
  let b := Nat.land (Nat.shiftRight token 4) 15
  let a := Nat.shiftRight token 8
  Bool.rec
    (Bool.rec none
      (Bool.rec none
        (let x := getDN ws a
         let y := getDN ws b
         let z := binOpF mask op x y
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

theorem childStateF_eq (mask token : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    childStateF mask token state = childState mask token state := by
  obtain ⟨fuel, ws, hist⟩ := state
  unfold childStateF childState
  simp only [lenN_eq, getDN_eq, binOpF_eq, memN_eq, dropValF_eq, insertSortedF_eq]
  cases Nat.beq fuel 0
  · cases Nat.blt (token >>> 8) ((token >>> 4) &&& 15)
    · rfl
    · cases Nat.blt ((token >>> 4) &&& 15) ws.length
      · rfl
      · cases Nat.beq (binOp mask ((token >>> 2) &&& 3) (ws.getD (token >>> 8) 0) (ws.getD ((token >>> 4) &&& 15) 0)) 0
        · cases ws.contains (binOp mask ((token >>> 2) &&& 3) (ws.getD (token >>> 8) 0) (ws.getD ((token >>> 4) &&& 15) 0))
          · cases Nat.beq ((token &&& 3) &&& 1) 1 <;> cases Nat.beq (((token &&& 3) >>> 1) &&& 1) 1 <;> rfl
          · rfl
        · rfl
  · rfl

def dagTraceF (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : Nat → Nat × Nat) (i : Nat) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ prev j =>
      let (parent, token) := forest j
      Bool.rec
        (match prev (Nat.sub parent 1) with
         | none => none
         | some st => childStateF mask token st)
        (Bool.rec none (some (fuel, subsetWordsF stock token, []))
          (Nat.blt token (Nat.shiftLeft 1 (lenN stock))))
        (Nat.beq parent 0)) (Nat.add fuel 1)) i

theorem dagTraceF_eq (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : Nat → Nat × Nat) (i : Nat) :
    dagTraceF mask stock fuel forest i = dagTrace mask stock fuel forest i := by
  unfold dagTraceF dagTrace
  suffices ∀ steps j,
      (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          Bool.rec
            (match prev (Nat.sub parent 1) with
             | none => none
             | some st => childStateF mask token st)
            (Bool.rec none (some (fuel, subsetWordsF stock token, []))
              (Nat.blt token (Nat.shiftLeft 1 (lenN stock))))
            (Nat.beq parent 0)) steps) j =
      (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          if Nat.beq parent 0 then
            if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
          else (prev (parent - 1)).bind (childState mask token)) steps) j from
    this (fuel + 1) i
  intro steps
  induction steps with
  | zero => intro j; rfl
  | succ n ih =>
    intro j
    dsimp only
    have hpow : Nat.shiftLeft 1 (lenN stock) = 2 ^ stock.length := by
      rw [lenN_eq]; change 1 <<< stock.length = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
    cases Nat.beq (forest j).1 0
    · dsimp only
      rw [ih]
      cases (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          if Nat.beq (forest k).1 0 then
            if Nat.blt (forest k).2 (2 ^ stock.length) then some (rootState stock fuel (forest k).2) else none
          else (prev ((forest k).1 - 1)).bind (childState mask (forest k).2)) n) ((forest j).1 - 1)
      · rfl
      · exact childStateF_eq mask (forest j).2 _
    · dsimp only
      rw [hpow, subsetWordsF_eq]
      cases Nat.blt (forest j).2 (2 ^ stock.length) <;> rfl

def dagLocalF (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  let (fuel, ws, _) := state
  Bool.rec
    (Bool.rec true
      (knownClosesF bounds state)
      (dagPartF ws goal (Nat.xor mask goal)))
    true (Nat.blt (Nat.add fuel 1) (lenN ws))

theorem dagLocalF_eq {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    dagLocalF mask goal bounds state = dagLocal mask goal bounds state := by
  obtain ⟨fuel, ws, hist⟩ := state
  unfold dagLocalF dagLocal; dsimp only
  rw [lenN_eq, dagPartF_eq, knownClosesF_eq hgoals]
  cases Nat.blt (fuel + 1) ws.length <;> cases dagPart ws goal (mask ^^^ goal) <;> rfl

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

theorem dagRefF_eq (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (parent token : Nat)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    dagRefF count states links parent token state = dagRef count states links parent token state := by
  unfold dagRefF dagRef
  cases links parent token with
  | none => rfl
  | some dest =>
    dsimp only
    cases Nat.blt dest count
    · rfl
    · dsimp only
      cases states dest with
      | none => rfl
      | some saved =>
        dsimp only
        rw [eqListN_eq]; cases Nat.beq saved.1 state.1 <;> rfl

def treeBlockF (lo hi : Nat) (f : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
    (fun _ next a b =>
      Bool.rec true
        (let m := Nat.shiftRight (Nat.add a b) 1
         Bool.rec (Bool.rec false (next m b) (next a m)) (f a) (Nat.beq a m))
        (Nat.blt a b)) (Nat.add (Nat.sub hi lo) 1)) lo hi

theorem treeBlockF_eq (lo hi : Nat) (f : Nat → Bool) : treeBlockF lo hi f = treeBlock lo hi f := by
  unfold treeBlockF treeBlock
  suffices ∀ steps a b,
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          Bool.rec true
            (let m := Nat.shiftRight (Nat.add x y) 1
             Bool.rec (Bool.rec false (next m y) (next x m)) (f x) (Nat.beq x m))
            (Nat.blt x y)) steps) a b =
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          if Nat.blt x y then
            let m := (x + y) / 2
            if Nat.beq x m then f x else next x m && next m y
          else true) steps) a b from
    this (hi - lo + 1) lo hi
  intro steps
  induction steps with
  | zero => intro a b; rfl
  | succ s ih =>
    intro a b
    dsimp only
    have hdiv : Nat.shiftRight (Nat.add a b) 1 = (a + b) / 2 := by
      change (a + b) >>> 1 = (a + b) / 2; rw [Nat.shiftRight_eq_div_pow]
    rw [hdiv]
    cases Nat.blt a b
    · rfl
    · cases Nat.beq a ((a + b) / 2)
      · rw [ih, ih]
        change Bool.rec false _ _ = (_ && _)
        cases (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true) _ s) a ((a + b) / 2) <;> rfl
      · rfl

def dagCheckChildrenF (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  let (fuel, ws, hist) := state
  let n := lenN ws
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
                          Bool.rec (dagLocalF mask goal bounds ch) true (ref tok ch)))
                        true (Nat.blt fuel newLen)))
                    true (memN z ws))
                  true (Nat.beq z 0))))))
        (Nat.blt n 17))
      true (Nat.beq fuel 0))
    false (memN goal ws)

theorem makeTokenF_eq (a b op keep : Nat) :
    Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft a 4) b) 2) op) 2) keep =
    makeToken a b op keep := by
  unfold makeToken
  change ((((a <<< 4) + b) <<< 2) + op) <<< 2 + keep = _
  simp only [Nat.shiftLeft_eq]

theorem dagCheckChildrenF_eq {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    dagCheckChildrenF mask goal bounds ref state = dagCheckChildren mask goal bounds ref state := by
  obtain ⟨fuel, ws, hist⟩ := state
  unfold dagCheckChildrenF dagCheckChildren; dsimp only
  simp only [lenN_eq, memN_eq, treeBlockF_eq]
  cases ws.contains goal
  · cases Nat.beq fuel 0
    · cases Nat.blt ws.length 17
      · rfl
      · dsimp only
        simp only [Bool.not_false, Bool.true_and, Bool.false_or]
        congr 1; funext a
        simp only [getDN_eq]
        congr 1; funext b
        congr 1; funext op
        simp only [binOpF_eq, forceW_eq]
        cases Nat.beq (binOp mask op (ws.getD a 0) (ws.getD b 0)) 0
        · cases ws.contains (binOp mask op (ws.getD a 0) (ws.getD b 0))
          · dsimp only; simp only [Bool.false_or]
            congr 1; funext keep
            simp only [insertSortedF_eq, dropValF_eq, forceWs_eq, makeTokenF_eq, dagLocalF_eq hgoals]
            cases Nat.beq (keep &&& 1) 1 <;> cases Nat.beq ((keep >>> 1) &&& 1) 1
            all_goals dsimp only
            all_goals simp only [Bool.false_eq_true, ite_true, ite_false, Bool.not_true, Bool.not_false]
            all_goals cases Nat.blt fuel _
            all_goals try rfl
            all_goals cases ref (makeToken a b op keep) _ <;> cases dagLocal mask goal bounds _ <;> rfl
          · rfl
        · rfl
    · rfl
  · rfl

def dagCheckNodeF (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some st => dagCheckChildrenF mask goal bounds (dagRefF count states links (Nat.add i 1)) st

theorem dagCheckNodeF_eq {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (i : Nat) :
    dagCheckNodeF mask goal bounds count states links i = dagCheckNode mask goal bounds count states links i := by
  unfold dagCheckNodeF dagCheckNode
  cases states i with
  | none => rfl
  | some st =>
    have href : dagRefF count states links (Nat.add i 1) = dagRef count states links (i + 1) := by
      funext tok s; exact dagRefF_eq count states links (i + 1) tok s
    rw [href]; exact dagCheckChildrenF_eq hgoals _ st

def dagCheckRootsF (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (stock : List Nat) (fuel : Nat) : Bool :=
  treeBlockF 0 (Nat.shiftLeft 1 (lenN stock)) (fun token =>
    forceWs (subsetWordsF stock token) (fun ws =>
      let st := (fuel, ws, [])
      Bool.rec (dagLocalF mask goal bounds st) true (ref token st)))

theorem dagCheckRootsF_eq {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (stock : List Nat) (fuel : Nat) :
    dagCheckRootsF mask goal bounds ref stock fuel = dagCheckRoots mask goal bounds ref stock fuel := by
  unfold dagCheckRootsF dagCheckRoots
  have hpow : Nat.shiftLeft 1 (lenN stock) = 2 ^ stock.length := by
    rw [lenN_eq]; change 1 <<< stock.length = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [hpow, treeBlockF_eq]
  congr 1; funext tok
  simp only [subsetWordsF_eq, forceWs_eq, dagLocalF_eq hgoals]
  cases ref tok (fuel, subsetWords stock tok, []) <;> cases dagLocal mask goal bounds (fuel, subsetWords stock tok, []) <;> rfl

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

theorem lowerDagF {mask goal fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {links : Nat → Nat → Option Nat}
    (hgm : Masked mask goal) (hgnz : goal ≠ 0)
    (hcs : stock.all (fun w => Nat.beq (canon mask w) w) = true)
    (snd : stock.Nodup)
    (hknown : KnownBin bounds) (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (hroots : dagCheckRootsF mask goal bounds
      (dagRefF count (dagTraceF mask stock fuel forest) links 0) stock fuel = true)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNodeF mask goal bounds count
      (dagTraceF mask stock fuel forest) links i = true) :
    LowerBin mask stock goal (fuel + 1) := by
  have htr : dagTraceF mask stock fuel forest = dagTrace mask stock fuel forest := by
    funext i; exact dagTraceF_eq mask stock fuel forest i
  rw [htr] at hroots hnodes
  have hr : dagCheckRoots mask goal bounds (dagRef count (dagTrace mask stock fuel forest) links 0) stock fuel = true := by
    have href : dagRefF count (dagTrace mask stock fuel forest) links 0 = dagRef count (dagTrace mask stock fuel forest) links 0 := by
      funext t s; exact dagRefF_eq count _ links 0 t s
    rw [href, dagCheckRootsF_eq hgoals] at hroots; exact hroots
  have hn : ∀ i, 0 ≤ i → i < count → dagCheckNode mask goal bounds count (dagTrace mask stock fuel forest) links i = true := by
    intro i h1 h2
    have h := hnodes i h1 h2
    rwa [dagCheckNodeF_eq hgoals] at h
  exact lowerDag hgm hgnz hcs snd hknown hsub hr hn

theorem treeBlockF_at {lo hi : Nat} {f : Nat → Bool} (h : treeBlockF lo hi f = true) :
    ∀ {i : Nat}, lo ≤ i → i < hi → f i = true := by
  rw [treeBlockF_eq] at h; exact treeBlock_at h

def targetTable : Nat := packedNum_11

def m_118 : Nat := packedNum_12
def s_118 : List Nat := [packedNum_13, 0xa00]
def g_118 : Nat := packedNum_14
def bds_118 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_118 : KnownBin bds_118 := by intro b hb; simp [bds_118] at hb
theorem sub_118 : ∀ b ∈ bds_118, m_118 &&& b.1 = b.1 := by intro b hb; simp [bds_118] at hb
theorem gl_118 : ∀ b ∈ bds_118, canon b.1 g_118 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_118] at hb
set_option maxRecDepth 10000 in
def f_118 : Nat → Nat × Nat := unpackForestF 0x3 1 2
set_option maxRecDepth 10000 in
def l_118 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x3 2 1 2 1 2
set_option maxHeartbeats 0 in
theorem rc_118 : dagCheckRootsF m_118 g_118 bds_118 (dagRefF 1 (dagTraceF m_118 s_118 2 f_118) l_118 0) s_118 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_118_0 : treeBlockF 0 1 (dagCheckNodeF m_118 g_118 bds_118 1 (dagTraceF m_118 s_118 2 f_118) l_118) = true := by decide +kernel
theorem nc_118 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_118 g_118 bds_118 1 (dagTraceF m_118 s_118 2 f_118) l_118) k = true := (fun _ h1 h2 => treeBlockF_at nb_118_0 h1 h2)
theorem lb_118 : LowerBin m_118 s_118 g_118 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_118 sub_118 gl_118 rc_118 nc_118
def m_301 : Nat := packedNum_15
def s_301 : List Nat := [packedNum_16, packedNum_12, 0xaa00]
def g_301 : Nat := packedNum_14
def bds_301 : List (Nat × List Nat × Nat × Nat) := [(m_118, s_118, 3, g_118)]
theorem kn_301 : KnownBin bds_301 := by
  intro b hb; simp only [bds_301, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_118
theorem sub_301 : ∀ b ∈ bds_301, m_301 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_301, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_301 : ∀ b ∈ bds_301, canon b.1 g_301 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_301, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_301 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_301 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_301 : dagCheckRootsF m_301 g_301 bds_301 (dagRefF 0 (dagTraceF m_301 s_301 3 f_301) l_301 0) s_301 3 = true := by decide +kernel
theorem nc_301 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_301 g_301 bds_301 0 (dagTraceF m_301 s_301 3 f_301) l_301) k = true := by omega
theorem lb_301 : LowerBin m_301 s_301 g_301 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_301 sub_301 gl_301 rc_301 nc_301
def m_262 : Nat := packedNum_17
def s_262 : List Nat := [packedNum_18, packedNum_12, 0xa000a00]
def g_262 : Nat := packedNum_19
def bds_262 : List (Nat × List Nat × Nat × Nat) := [(m_118, s_118, 3, g_118)]
theorem kn_262 : KnownBin bds_262 := by
  intro b hb; simp only [bds_262, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_118
theorem sub_262 : ∀ b ∈ bds_262, m_262 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_262, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_262 : ∀ b ∈ bds_262, canon b.1 g_262 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_262, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_262 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_262 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_262 : dagCheckRootsF m_262 g_262 bds_262 (dagRefF 0 (dagTraceF m_262 s_262 3 f_262) l_262 0) s_262 3 = true := by decide +kernel
theorem nc_262 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_262 g_262 bds_262 0 (dagTraceF m_262 s_262 3 f_262) l_262) k = true := by omega
theorem lb_262 : LowerBin m_262 s_262 g_262 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_262 sub_262 gl_262 rc_262 nc_262
def m_98 : Nat := packedNum_20
def s_98 : List Nat := [packedNum_21, 0x22000000]
def g_98 : Nat := packedNum_22
def bds_98 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_98 : KnownBin bds_98 := by intro b hb; simp [bds_98] at hb
theorem sub_98 : ∀ b ∈ bds_98, m_98 &&& b.1 = b.1 := by intro b hb; simp [bds_98] at hb
theorem gl_98 : ∀ b ∈ bds_98, canon b.1 g_98 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_98] at hb
set_option maxRecDepth 10000 in
def f_98 : Nat → Nat × Nat := unpackForestF 0x3 1 2
set_option maxRecDepth 10000 in
def l_98 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x3 2 1 2 1 2
set_option maxHeartbeats 0 in
theorem rc_98 : dagCheckRootsF m_98 g_98 bds_98 (dagRefF 1 (dagTraceF m_98 s_98 2 f_98) l_98 0) s_98 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_98_0 : treeBlockF 0 1 (dagCheckNodeF m_98 g_98 bds_98 1 (dagTraceF m_98 s_98 2 f_98) l_98) = true := by decide +kernel
theorem nc_98 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_98 g_98 bds_98 1 (dagTraceF m_98 s_98 2 f_98) l_98) k = true := (fun _ h1 h2 => treeBlockF_at nb_98_0 h1 h2)
theorem lb_98 : LowerBin m_98 s_98 g_98 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_98 sub_98 gl_98 rc_98 nc_98
def m_297 : Nat := packedNum_23
def s_297 : List Nat := [packedNum_20, packedNum_24, 0xaa000000]
def g_297 : Nat := packedNum_25
def bds_297 : List (Nat × List Nat × Nat × Nat) := [(m_98, s_98, 3, g_98)]
theorem kn_297 : KnownBin bds_297 := by
  intro b hb; simp only [bds_297, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_98
theorem sub_297 : ∀ b ∈ bds_297, m_297 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_297, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_297 : ∀ b ∈ bds_297, canon b.1 g_297 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_297, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_297 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_297 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_297 : dagCheckRootsF m_297 g_297 bds_297 (dagRefF 0 (dagTraceF m_297 s_297 3 f_297) l_297 0) s_297 3 = true := by decide +kernel
theorem nc_297 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_297 g_297 bds_297 0 (dagTraceF m_297 s_297 3 f_297) l_297) k = true := by omega
theorem lb_297 : LowerBin m_297 s_297 g_297 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_297 sub_297 gl_297 rc_297 nc_297
def m_254 : Nat := packedNum_26
def s_254 : List Nat := [packedNum_18, packedNum_16, 0x22002200]
def g_254 : Nat := packedNum_27
def bds_254 : List (Nat × List Nat × Nat × Nat) := [(m_98, s_98, 3, g_98)]
theorem kn_254 : KnownBin bds_254 := by
  intro b hb; simp only [bds_254, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_98
theorem sub_254 : ∀ b ∈ bds_254, m_254 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_254, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_254 : ∀ b ∈ bds_254, canon b.1 g_254 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_254, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_254 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_254 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_254 : dagCheckRootsF m_254 g_254 bds_254 (dagRefF 0 (dagTraceF m_254 s_254 3 f_254) l_254 0) s_254 3 = true := by decide +kernel
theorem nc_254 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_254 g_254 bds_254 0 (dagTraceF m_254 s_254 3 f_254) l_254) k = true := by omega
theorem lb_254 : LowerBin m_254 s_254 g_254 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_254 sub_254 gl_254 rc_254 nc_254
def m_252 : Nat := packedNum_28
def s_252 : List Nat := [packedNum_29, packedNum_30, 0x88008800]
def g_252 : Nat := packedNum_31
def bds_252 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_252 : KnownBin bds_252 := by intro b hb; simp [bds_252] at hb
theorem sub_252 : ∀ b ∈ bds_252, m_252 &&& b.1 = b.1 := by intro b hb; simp [bds_252] at hb
theorem gl_252 : ∀ b ∈ bds_252, canon b.1 g_252 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_252] at hb
set_option maxRecDepth 10000 in
def f_252 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_252 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_252 : dagCheckRootsF m_252 g_252 bds_252 (dagRefF 1 (dagTraceF m_252 s_252 3 f_252) l_252 0) s_252 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_252_0 : treeBlockF 0 1 (dagCheckNodeF m_252 g_252 bds_252 1 (dagTraceF m_252 s_252 3 f_252) l_252) = true := by decide +kernel
theorem nc_252 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_252 g_252 bds_252 1 (dagTraceF m_252 s_252 3 f_252) l_252) k = true := (fun _ h1 h2 => treeBlockF_at nb_252_0 h1 h2)
theorem lb_252 : LowerBin m_252 s_252 g_252 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_252 sub_252 gl_252 rc_252 nc_252
def m_344 : Nat := 0xaa00aa00
def s_344 : List Nat := [0x22002200, 0xa000a00, 0xaa00]
def g_344 : Nat := 0x200a200
def bds_344 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_344 : KnownBin bds_344 := by intro b hb; simp [bds_344] at hb
theorem sub_344 : ∀ b ∈ bds_344, m_344 &&& b.1 = b.1 := by intro b hb; simp [bds_344] at hb
theorem gl_344 : ∀ b ∈ bds_344, canon b.1 g_344 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_344] at hb
set_option maxRecDepth 10000 in
def f_344 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_344 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_344 : dagCheckRootsF m_344 g_344 bds_344 (dagRefF 1 (dagTraceF m_344 s_344 2 f_344) l_344 0) s_344 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_344_0 : treeBlockF 0 1 (dagCheckNodeF m_344 g_344 bds_344 1 (dagTraceF m_344 s_344 2 f_344) l_344) = true := by decide +kernel
theorem nc_344 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_344 g_344 bds_344 1 (dagTraceF m_344 s_344 2 f_344) l_344) k = true := (fun _ h1 h2 => treeBlockF_at nb_344_0 h1 h2)
theorem lb_344 : LowerBin m_344 s_344 g_344 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_344 sub_344 gl_344 rc_344 nc_344
def m_405 : Nat := packedNum_32
def s_405 : List Nat := [packedNum_26, packedNum_17, packedNum_15, 0xaa00aa00]
def g_405 : Nat := packedNum_33
def bds_405 : List (Nat × List Nat × Nat × Nat) := [(m_301, s_301, 4, g_301), (m_262, s_262, 4, g_262), (m_297, s_297, 4, g_297), (m_254, s_254, 4, g_254), (m_252, s_252, 4, g_252), (m_118, s_118, 3, g_118), (m_98, s_98, 3, g_98), (m_344, s_344, 3, g_344)]
theorem kn_405 : KnownBin bds_405 := by
  intro b hb; simp only [bds_405, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_301
  · exact lb_262
  · exact lb_297
  · exact lb_254
  · exact lb_252
  · exact lb_118
  · exact lb_98
  · exact lb_344
theorem sub_405 : ∀ b ∈ bds_405, m_405 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_405, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_405 : ∀ b ∈ bds_405, canon b.1 g_405 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_405, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_405 : Nat → Nat × Nat := unpackForestF packedNum_38 9 11
set_option maxRecDepth 10000 in
def l_405 : Nat → Nat → Option Nat := unpackLinksF packedNum_42 packedNum_49 15 5 11 9 6
set_option maxHeartbeats 0 in
theorem rc_405 : dagCheckRootsF m_405 g_405 bds_405 (dagRefF 317 (dagTraceF m_405 s_405 7 f_405) l_405 0) s_405 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_405_0 : treeBlockF 0 16 (dagCheckNodeF m_405 g_405 bds_405 317 (dagTraceF m_405 s_405 7 f_405) l_405) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_405_1 : treeBlockF 16 32 (dagCheckNodeF m_405 g_405 bds_405 317 (dagTraceF m_405 s_405 7 f_405) l_405) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_405_2 : treeBlockF 32 48 (dagCheckNodeF m_405 g_405 bds_405 317 (dagTraceF m_405 s_405 7 f_405) l_405) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_405_3 : treeBlockF 48 64 (dagCheckNodeF m_405 g_405 bds_405 317 (dagTraceF m_405 s_405 7 f_405) l_405) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_405_4 : treeBlockF 64 80 (dagCheckNodeF m_405 g_405 bds_405 317 (dagTraceF m_405 s_405 7 f_405) l_405) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_405_5 : treeBlockF 80 96 (dagCheckNodeF m_405 g_405 bds_405 317 (dagTraceF m_405 s_405 7 f_405) l_405) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_405_6 : treeBlockF 96 112 (dagCheckNodeF m_405 g_405 bds_405 317 (dagTraceF m_405 s_405 7 f_405) l_405) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_405_7 : treeBlockF 112 128 (dagCheckNodeF m_405 g_405 bds_405 317 (dagTraceF m_405 s_405 7 f_405) l_405) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_405_8 : treeBlockF 128 144 (dagCheckNodeF m_405 g_405 bds_405 317 (dagTraceF m_405 s_405 7 f_405) l_405) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_405_9 : treeBlockF 144 160 (dagCheckNodeF m_405 g_405 bds_405 317 (dagTraceF m_405 s_405 7 f_405) l_405) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_405_10 : treeBlockF 160 176 (dagCheckNodeF m_405 g_405 bds_405 317 (dagTraceF m_405 s_405 7 f_405) l_405) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_405_11 : treeBlockF 176 192 (dagCheckNodeF m_405 g_405 bds_405 317 (dagTraceF m_405 s_405 7 f_405) l_405) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_405_12 : treeBlockF 192 208 (dagCheckNodeF m_405 g_405 bds_405 317 (dagTraceF m_405 s_405 7 f_405) l_405) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_405_13 : treeBlockF 208 224 (dagCheckNodeF m_405 g_405 bds_405 317 (dagTraceF m_405 s_405 7 f_405) l_405) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_405_14 : treeBlockF 224 240 (dagCheckNodeF m_405 g_405 bds_405 317 (dagTraceF m_405 s_405 7 f_405) l_405) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_405_15 : treeBlockF 240 256 (dagCheckNodeF m_405 g_405 bds_405 317 (dagTraceF m_405 s_405 7 f_405) l_405) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_405_16 : treeBlockF 256 272 (dagCheckNodeF m_405 g_405 bds_405 317 (dagTraceF m_405 s_405 7 f_405) l_405) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_405_17 : treeBlockF 272 288 (dagCheckNodeF m_405 g_405 bds_405 317 (dagTraceF m_405 s_405 7 f_405) l_405) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_405_18 : treeBlockF 288 304 (dagCheckNodeF m_405 g_405 bds_405 317 (dagTraceF m_405 s_405 7 f_405) l_405) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_405_19 : treeBlockF 304 317 (dagCheckNodeF m_405 g_405 bds_405 317 (dagTraceF m_405 s_405 7 f_405) l_405) = true := by decide +kernel
theorem nj_405_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_405 g_405 bds_405 317 (dagTraceF m_405 s_405 7 f_405) l_405) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_405_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_405_1 h1 h2)
theorem nj_405_2 : ∀ k, 0 ≤ k → k < 48 → (dagCheckNodeF m_405 g_405 bds_405 317 (dagTraceF m_405 s_405 7 f_405) l_405) k = true := block_join nj_405_1 (fun _ h1 h2 => treeBlockF_at nb_405_2 h1 h2)
theorem nj_405_3 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_405 g_405 bds_405 317 (dagTraceF m_405 s_405 7 f_405) l_405) k = true := block_join nj_405_2 (fun _ h1 h2 => treeBlockF_at nb_405_3 h1 h2)
theorem nj_405_4 : ∀ k, 0 ≤ k → k < 80 → (dagCheckNodeF m_405 g_405 bds_405 317 (dagTraceF m_405 s_405 7 f_405) l_405) k = true := block_join nj_405_3 (fun _ h1 h2 => treeBlockF_at nb_405_4 h1 h2)
theorem nj_405_5 : ∀ k, 0 ≤ k → k < 96 → (dagCheckNodeF m_405 g_405 bds_405 317 (dagTraceF m_405 s_405 7 f_405) l_405) k = true := block_join nj_405_4 (fun _ h1 h2 => treeBlockF_at nb_405_5 h1 h2)
theorem nj_405_6 : ∀ k, 0 ≤ k → k < 112 → (dagCheckNodeF m_405 g_405 bds_405 317 (dagTraceF m_405 s_405 7 f_405) l_405) k = true := block_join nj_405_5 (fun _ h1 h2 => treeBlockF_at nb_405_6 h1 h2)
theorem nj_405_7 : ∀ k, 0 ≤ k → k < 128 → (dagCheckNodeF m_405 g_405 bds_405 317 (dagTraceF m_405 s_405 7 f_405) l_405) k = true := block_join nj_405_6 (fun _ h1 h2 => treeBlockF_at nb_405_7 h1 h2)
theorem nj_405_8 : ∀ k, 0 ≤ k → k < 144 → (dagCheckNodeF m_405 g_405 bds_405 317 (dagTraceF m_405 s_405 7 f_405) l_405) k = true := block_join nj_405_7 (fun _ h1 h2 => treeBlockF_at nb_405_8 h1 h2)
theorem nj_405_9 : ∀ k, 0 ≤ k → k < 160 → (dagCheckNodeF m_405 g_405 bds_405 317 (dagTraceF m_405 s_405 7 f_405) l_405) k = true := block_join nj_405_8 (fun _ h1 h2 => treeBlockF_at nb_405_9 h1 h2)
theorem nj_405_10 : ∀ k, 0 ≤ k → k < 176 → (dagCheckNodeF m_405 g_405 bds_405 317 (dagTraceF m_405 s_405 7 f_405) l_405) k = true := block_join nj_405_9 (fun _ h1 h2 => treeBlockF_at nb_405_10 h1 h2)
theorem nj_405_11 : ∀ k, 0 ≤ k → k < 192 → (dagCheckNodeF m_405 g_405 bds_405 317 (dagTraceF m_405 s_405 7 f_405) l_405) k = true := block_join nj_405_10 (fun _ h1 h2 => treeBlockF_at nb_405_11 h1 h2)
theorem nj_405_12 : ∀ k, 0 ≤ k → k < 208 → (dagCheckNodeF m_405 g_405 bds_405 317 (dagTraceF m_405 s_405 7 f_405) l_405) k = true := block_join nj_405_11 (fun _ h1 h2 => treeBlockF_at nb_405_12 h1 h2)
theorem nj_405_13 : ∀ k, 0 ≤ k → k < 224 → (dagCheckNodeF m_405 g_405 bds_405 317 (dagTraceF m_405 s_405 7 f_405) l_405) k = true := block_join nj_405_12 (fun _ h1 h2 => treeBlockF_at nb_405_13 h1 h2)
theorem nj_405_14 : ∀ k, 0 ≤ k → k < 240 → (dagCheckNodeF m_405 g_405 bds_405 317 (dagTraceF m_405 s_405 7 f_405) l_405) k = true := block_join nj_405_13 (fun _ h1 h2 => treeBlockF_at nb_405_14 h1 h2)
theorem nj_405_15 : ∀ k, 0 ≤ k → k < 256 → (dagCheckNodeF m_405 g_405 bds_405 317 (dagTraceF m_405 s_405 7 f_405) l_405) k = true := block_join nj_405_14 (fun _ h1 h2 => treeBlockF_at nb_405_15 h1 h2)
theorem nj_405_16 : ∀ k, 0 ≤ k → k < 272 → (dagCheckNodeF m_405 g_405 bds_405 317 (dagTraceF m_405 s_405 7 f_405) l_405) k = true := block_join nj_405_15 (fun _ h1 h2 => treeBlockF_at nb_405_16 h1 h2)
theorem nj_405_17 : ∀ k, 0 ≤ k → k < 288 → (dagCheckNodeF m_405 g_405 bds_405 317 (dagTraceF m_405 s_405 7 f_405) l_405) k = true := block_join nj_405_16 (fun _ h1 h2 => treeBlockF_at nb_405_17 h1 h2)
theorem nj_405_18 : ∀ k, 0 ≤ k → k < 304 → (dagCheckNodeF m_405 g_405 bds_405 317 (dagTraceF m_405 s_405 7 f_405) l_405) k = true := block_join nj_405_17 (fun _ h1 h2 => treeBlockF_at nb_405_18 h1 h2)
theorem nj_405_19 : ∀ k, 0 ≤ k → k < 317 → (dagCheckNodeF m_405 g_405 bds_405 317 (dagTraceF m_405 s_405 7 f_405) l_405) k = true := block_join nj_405_18 (fun _ h1 h2 => treeBlockF_at nb_405_19 h1 h2)
theorem nc_405 : ∀ k, 0 ≤ k → k < 317 → (dagCheckNodeF m_405 g_405 bds_405 317 (dagTraceF m_405 s_405 7 f_405) l_405) k = true := nj_405_19
theorem lb_405 : LowerBin m_405 s_405 g_405 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_405 sub_405 gl_405 rc_405 nc_405
def m_277 : Nat := packedNum_50
def s_277 : List Nat := [packedNum_51, packedNum_52, 0x22220000]
def g_277 : Nat := packedNum_53
def bds_277 : List (Nat × List Nat × Nat × Nat) := [(m_98, s_98, 3, g_98)]
theorem kn_277 : KnownBin bds_277 := by
  intro b hb; simp only [bds_277, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_98
theorem sub_277 : ∀ b ∈ bds_277, m_277 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_277, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_277 : ∀ b ∈ bds_277, canon b.1 g_277 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_277, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_277 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_277 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_277 : dagCheckRootsF m_277 g_277 bds_277 (dagRefF 0 (dagTraceF m_277 s_277 3 f_277) l_277 0) s_277 3 = true := by decide +kernel
theorem nc_277 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_277 g_277 bds_277 0 (dagTraceF m_277 s_277 3 f_277) l_277) k = true := by omega
theorem lb_277 : LowerBin m_277 s_277 g_277 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_277 sub_277 gl_277 rc_277 nc_277
def m_395 : Nat := packedNum_54
def s_395 : List Nat := [packedNum_55, packedNum_56, packedNum_57, 0x22222222]
def g_395 : Nat := packedNum_58
def bds_395 : List (Nat × List Nat × Nat × Nat) := [(m_277, s_277, 4, g_277), (m_254, s_254, 4, g_254), (m_98, s_98, 3, g_98)]
theorem kn_395 : KnownBin bds_395 := by
  intro b hb; simp only [bds_395, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_277
  · exact lb_254
  · exact lb_98
theorem sub_395 : ∀ b ∈ bds_395, m_395 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_395, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_395 : ∀ b ∈ bds_395, canon b.1 g_395 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_395, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_395 : Nat → Nat × Nat := unpackForestF packedNum_61 8 10
set_option maxRecDepth 10000 in
def l_395 : Nat → Nat → Option Nat := unpackLinksF packedNum_64 packedNum_68 14 5 10 8 6
set_option maxHeartbeats 0 in
theorem rc_395 : dagCheckRootsF m_395 g_395 bds_395 (dagRefF 169 (dagTraceF m_395 s_395 6 f_395) l_395 0) s_395 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_395_0 : treeBlockF 0 16 (dagCheckNodeF m_395 g_395 bds_395 169 (dagTraceF m_395 s_395 6 f_395) l_395) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_395_1 : treeBlockF 16 32 (dagCheckNodeF m_395 g_395 bds_395 169 (dagTraceF m_395 s_395 6 f_395) l_395) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_395_2 : treeBlockF 32 48 (dagCheckNodeF m_395 g_395 bds_395 169 (dagTraceF m_395 s_395 6 f_395) l_395) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_395_3 : treeBlockF 48 64 (dagCheckNodeF m_395 g_395 bds_395 169 (dagTraceF m_395 s_395 6 f_395) l_395) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_395_4 : treeBlockF 64 80 (dagCheckNodeF m_395 g_395 bds_395 169 (dagTraceF m_395 s_395 6 f_395) l_395) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_395_5 : treeBlockF 80 96 (dagCheckNodeF m_395 g_395 bds_395 169 (dagTraceF m_395 s_395 6 f_395) l_395) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_395_6 : treeBlockF 96 112 (dagCheckNodeF m_395 g_395 bds_395 169 (dagTraceF m_395 s_395 6 f_395) l_395) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_395_7 : treeBlockF 112 128 (dagCheckNodeF m_395 g_395 bds_395 169 (dagTraceF m_395 s_395 6 f_395) l_395) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_395_8 : treeBlockF 128 144 (dagCheckNodeF m_395 g_395 bds_395 169 (dagTraceF m_395 s_395 6 f_395) l_395) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_395_9 : treeBlockF 144 160 (dagCheckNodeF m_395 g_395 bds_395 169 (dagTraceF m_395 s_395 6 f_395) l_395) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_395_10 : treeBlockF 160 169 (dagCheckNodeF m_395 g_395 bds_395 169 (dagTraceF m_395 s_395 6 f_395) l_395) = true := by decide +kernel
theorem nj_395_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_395 g_395 bds_395 169 (dagTraceF m_395 s_395 6 f_395) l_395) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_395_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_395_1 h1 h2)
theorem nj_395_2 : ∀ k, 0 ≤ k → k < 48 → (dagCheckNodeF m_395 g_395 bds_395 169 (dagTraceF m_395 s_395 6 f_395) l_395) k = true := block_join nj_395_1 (fun _ h1 h2 => treeBlockF_at nb_395_2 h1 h2)
theorem nj_395_3 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_395 g_395 bds_395 169 (dagTraceF m_395 s_395 6 f_395) l_395) k = true := block_join nj_395_2 (fun _ h1 h2 => treeBlockF_at nb_395_3 h1 h2)
theorem nj_395_4 : ∀ k, 0 ≤ k → k < 80 → (dagCheckNodeF m_395 g_395 bds_395 169 (dagTraceF m_395 s_395 6 f_395) l_395) k = true := block_join nj_395_3 (fun _ h1 h2 => treeBlockF_at nb_395_4 h1 h2)
theorem nj_395_5 : ∀ k, 0 ≤ k → k < 96 → (dagCheckNodeF m_395 g_395 bds_395 169 (dagTraceF m_395 s_395 6 f_395) l_395) k = true := block_join nj_395_4 (fun _ h1 h2 => treeBlockF_at nb_395_5 h1 h2)
theorem nj_395_6 : ∀ k, 0 ≤ k → k < 112 → (dagCheckNodeF m_395 g_395 bds_395 169 (dagTraceF m_395 s_395 6 f_395) l_395) k = true := block_join nj_395_5 (fun _ h1 h2 => treeBlockF_at nb_395_6 h1 h2)
theorem nj_395_7 : ∀ k, 0 ≤ k → k < 128 → (dagCheckNodeF m_395 g_395 bds_395 169 (dagTraceF m_395 s_395 6 f_395) l_395) k = true := block_join nj_395_6 (fun _ h1 h2 => treeBlockF_at nb_395_7 h1 h2)
theorem nj_395_8 : ∀ k, 0 ≤ k → k < 144 → (dagCheckNodeF m_395 g_395 bds_395 169 (dagTraceF m_395 s_395 6 f_395) l_395) k = true := block_join nj_395_7 (fun _ h1 h2 => treeBlockF_at nb_395_8 h1 h2)
theorem nj_395_9 : ∀ k, 0 ≤ k → k < 160 → (dagCheckNodeF m_395 g_395 bds_395 169 (dagTraceF m_395 s_395 6 f_395) l_395) k = true := block_join nj_395_8 (fun _ h1 h2 => treeBlockF_at nb_395_9 h1 h2)
theorem nj_395_10 : ∀ k, 0 ≤ k → k < 169 → (dagCheckNodeF m_395 g_395 bds_395 169 (dagTraceF m_395 s_395 6 f_395) l_395) k = true := block_join nj_395_9 (fun _ h1 h2 => treeBlockF_at nb_395_10 h1 h2)
theorem nc_395 : ∀ k, 0 ≤ k → k < 169 → (dagCheckNodeF m_395 g_395 bds_395 169 (dagTraceF m_395 s_395 6 f_395) l_395) k = true := nj_395_10
theorem lb_395 : LowerBin m_395 s_395 g_395 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_395 sub_395 gl_395 rc_395 nc_395
def m_188 : Nat := packedNum_69
def s_188 : List Nat := [packedNum_70, packedNum_71]
def g_188 : Nat := packedNum_72
def bds_188 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_188 : KnownBin bds_188 := by intro b hb; simp [bds_188] at hb
theorem sub_188 : ∀ b ∈ bds_188, m_188 &&& b.1 = b.1 := by intro b hb; simp [bds_188] at hb
theorem gl_188 : ∀ b ∈ bds_188, canon b.1 g_188 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_188] at hb
set_option maxRecDepth 10000 in
def f_188 : Nat → Nat × Nat := unpackForestF 0x3 1 2
set_option maxRecDepth 10000 in
def l_188 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x3 2 1 2 1 2
set_option maxHeartbeats 0 in
theorem rc_188 : dagCheckRootsF m_188 g_188 bds_188 (dagRefF 1 (dagTraceF m_188 s_188 2 f_188) l_188 0) s_188 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_188_0 : treeBlockF 0 1 (dagCheckNodeF m_188 g_188 bds_188 1 (dagTraceF m_188 s_188 2 f_188) l_188) = true := by decide +kernel
theorem nc_188 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_188 g_188 bds_188 1 (dagTraceF m_188 s_188 2 f_188) l_188) k = true := (fun _ h1 h2 => treeBlockF_at nb_188_0 h1 h2)
theorem lb_188 : LowerBin m_188 s_188 g_188 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_188 sub_188 gl_188 rc_188 nc_188
def m_328 : Nat := packedNum_73
def s_328 : List Nat := [packedNum_74, packedNum_75, packedNum_69]
def g_328 : Nat := packedNum_76
def bds_328 : List (Nat × List Nat × Nat × Nat) := [(m_188, s_188, 3, g_188)]
theorem kn_328 : KnownBin bds_328 := by
  intro b hb; simp only [bds_328, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_188
theorem sub_328 : ∀ b ∈ bds_328, m_328 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_328, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_328 : ∀ b ∈ bds_328, canon b.1 g_328 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_328, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_328 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_328 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_328 : dagCheckRootsF m_328 g_328 bds_328 (dagRefF 0 (dagTraceF m_328 s_328 3 f_328) l_328 0) s_328 3 = true := by decide +kernel
theorem nc_328 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_328 g_328 bds_328 0 (dagTraceF m_328 s_328 3 f_328) l_328) k = true := by omega
theorem lb_328 : LowerBin m_328 s_328 g_328 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_328 sub_328 gl_328 rc_328 nc_328
def m_288 : Nat := packedNum_77
def s_288 : List Nat := [packedNum_78, packedNum_79, 0xa0a]
def g_288 : Nat := packedNum_80
def bds_288 : List (Nat × List Nat × Nat × Nat) := [(m_118, s_118, 3, g_118)]
theorem kn_288 : KnownBin bds_288 := by
  intro b hb; simp only [bds_288, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_118
theorem sub_288 : ∀ b ∈ bds_288, m_288 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_288, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_288 : ∀ b ∈ bds_288, canon b.1 g_288 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_288, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_288 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_288 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_288 : dagCheckRootsF m_288 g_288 bds_288 (dagRefF 0 (dagTraceF m_288 s_288 3 f_288) l_288 0) s_288 3 = true := by decide +kernel
theorem nc_288 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_288 g_288 bds_288 0 (dagTraceF m_288 s_288 3 f_288) l_288) k = true := by omega
theorem lb_288 : LowerBin m_288 s_288 g_288 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_288 sub_288 gl_288 rc_288 nc_288
def m_399 : Nat := packedNum_81
def s_399 : List Nat := [packedNum_55, packedNum_82, packedNum_77, 0xa0a0a0a]
def g_399 : Nat := packedNum_83
def bds_399 : List (Nat × List Nat × Nat × Nat) := [(m_328, s_328, 4, g_328), (m_288, s_288, 4, g_288), (m_262, s_262, 4, g_262)]
theorem kn_399 : KnownBin bds_399 := by
  intro b hb; simp only [bds_399, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_328
  · exact lb_288
  · exact lb_262
theorem sub_399 : ∀ b ∈ bds_399, m_399 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_399, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_399 : ∀ b ∈ bds_399, canon b.1 g_399 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_399, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_399 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_399 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_399 : dagCheckRootsF m_399 g_399 bds_399 (dagRefF 1 (dagTraceF m_399 s_399 5 f_399) l_399 0) s_399 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_399_0 : treeBlockF 0 1 (dagCheckNodeF m_399 g_399 bds_399 1 (dagTraceF m_399 s_399 5 f_399) l_399) = true := by decide +kernel
theorem nc_399 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_399 g_399 bds_399 1 (dagTraceF m_399 s_399 5 f_399) l_399) k = true := (fun _ h1 h2 => treeBlockF_at nb_399_0 h1 h2)
theorem lb_399 : LowerBin m_399 s_399 g_399 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_399 sub_399 gl_399 rc_399 nc_399
def m_365 : Nat := packedNum_84
def s_365 : List Nat := [packedNum_85, packedNum_69, packedNum_86]
def g_365 : Nat := packedNum_72
def bds_365 : List (Nat × List Nat × Nat × Nat) := [(m_188, s_188, 3, g_188)]
theorem kn_365 : KnownBin bds_365 := by
  intro b hb; simp only [bds_365, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_188
theorem sub_365 : ∀ b ∈ bds_365, m_365 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_365, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_365 : ∀ b ∈ bds_365, canon b.1 g_365 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_365, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_365 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_365 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_365 : dagCheckRootsF m_365 g_365 bds_365 (dagRefF 0 (dagTraceF m_365 s_365 3 f_365) l_365 0) s_365 3 = true := by decide +kernel
theorem nc_365 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_365 g_365 bds_365 0 (dagTraceF m_365 s_365 3 f_365) l_365) k = true := by omega
theorem lb_365 : LowerBin m_365 s_365 g_365 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_365 sub_365 gl_365 rc_365 nc_365
def m_433 : Nat := packedNum_87
def s_433 : List Nat := [packedNum_88, packedNum_73, packedNum_89, packedNum_84]
def g_433 : Nat := packedNum_90
def bds_433 : List (Nat × List Nat × Nat × Nat) := [(m_365, s_365, 4, g_365)]
theorem kn_433 : KnownBin bds_433 := by
  intro b hb; simp only [bds_433, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_365
theorem sub_433 : ∀ b ∈ bds_433, m_433 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_433, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_433 : ∀ b ∈ bds_433, canon b.1 g_433 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_433, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_433 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_433 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_433 : dagCheckRootsF m_433 g_433 bds_433 (dagRefF 0 (dagTraceF m_433 s_433 4 f_433) l_433 0) s_433 4 = true := by decide +kernel
theorem nc_433 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_433 g_433 bds_433 0 (dagTraceF m_433 s_433 4 f_433) l_433) k = true := by omega
theorem lb_433 : LowerBin m_433 s_433 g_433 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_433 sub_433 gl_433 rc_433 nc_433
def m_419 : Nat := packedNum_91
def s_419 : List Nat := [packedNum_57, packedNum_77, packedNum_92, 0xaaaa]
def g_419 : Nat := packedNum_80
def bds_419 : List (Nat × List Nat × Nat × Nat) := [(m_365, s_365, 4, g_365)]
theorem kn_419 : KnownBin bds_419 := by
  intro b hb; simp only [bds_419, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_365
theorem sub_419 : ∀ b ∈ bds_419, m_419 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_419, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_419 : ∀ b ∈ bds_419, canon b.1 g_419 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_419, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_419 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_419 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_419 : dagCheckRootsF m_419 g_419 bds_419 (dagRefF 0 (dagTraceF m_419 s_419 4 f_419) l_419 0) s_419 4 = true := by decide +kernel
theorem nc_419 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_419 g_419 bds_419 0 (dagTraceF m_419 s_419 4 f_419) l_419) k = true := by omega
theorem lb_419 : LowerBin m_419 s_419 g_419 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_419 sub_419 gl_419 rc_419 nc_419
def m_417 : Nat := packedNum_93
def s_417 : List Nat := [packedNum_50, packedNum_94, packedNum_95, 0xaaaa0000]
def g_417 : Nat := packedNum_96
def bds_417 : List (Nat × List Nat × Nat × Nat) := [(m_297, s_297, 4, g_297)]
theorem kn_417 : KnownBin bds_417 := by
  intro b hb; simp only [bds_417, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_297
theorem sub_417 : ∀ b ∈ bds_417, m_417 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_417, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_417 : ∀ b ∈ bds_417, canon b.1 g_417 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_417, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_417 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_417 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_417 : dagCheckRootsF m_417 g_417 bds_417 (dagRefF 0 (dagTraceF m_417 s_417 4 f_417) l_417 0) s_417 4 = true := by decide +kernel
theorem nc_417 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_417 g_417 bds_417 0 (dagTraceF m_417 s_417 4 f_417) l_417) k = true := by omega
theorem lb_417 : LowerBin m_417 s_417 g_417 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_417 sub_417 gl_417 rc_417 nc_417
def m_393 : Nat := packedNum_97
def s_393 : List Nat := [packedNum_98, packedNum_99, packedNum_100, 0x88888888]
def g_393 : Nat := packedNum_101
def bds_393 : List (Nat × List Nat × Nat × Nat) := [(m_252, s_252, 4, g_252)]
theorem kn_393 : KnownBin bds_393 := by
  intro b hb; simp only [bds_393, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_252
theorem sub_393 : ∀ b ∈ bds_393, m_393 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_393, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_393 : ∀ b ∈ bds_393, canon b.1 g_393 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_393, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_393 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_393 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_393 : dagCheckRootsF m_393 g_393 bds_393 (dagRefF 0 (dagTraceF m_393 s_393 4 f_393) l_393 0) s_393 4 = true := by decide +kernel
theorem nc_393 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_393 g_393 bds_393 0 (dagTraceF m_393 s_393 4 f_393) l_393) k = true := by omega
theorem lb_393 : LowerBin m_393 s_393 g_393 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_393 sub_393 gl_393 rc_393 nc_393
def m_435 : Nat := 0xaaaaaaaa
def s_435 : List Nat := [0x22222222, 0xa0a0a0a, 0xaa00aa, 0xaaaa]
def g_435 : Nat := 0x222a2a2
def bds_435 : List (Nat × List Nat × Nat × Nat) := [(m_344, s_344, 3, g_344)]
theorem kn_435 : KnownBin bds_435 := by
  intro b hb; simp only [bds_435, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_344
theorem sub_435 : ∀ b ∈ bds_435, m_435 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_435, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_435 : ∀ b ∈ bds_435, canon b.1 g_435 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_435, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_435 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_435 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_435 : dagCheckRootsF m_435 g_435 bds_435 (dagRefF 0 (dagTraceF m_435 s_435 3 f_435) l_435 0) s_435 3 = true := by decide +kernel
theorem nc_435 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_435 g_435 bds_435 0 (dagTraceF m_435 s_435 3 f_435) l_435) k = true := by omega
theorem lb_435 : LowerBin m_435 s_435 g_435 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_435 sub_435 gl_435 rc_435 nc_435
def m_299 : Nat := packedNum_95
def s_299 : List Nat := [packedNum_52, packedNum_102, 0xaa0000]
def g_299 : Nat := packedNum_103
def bds_299 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_299 : KnownBin bds_299 := by intro b hb; simp [bds_299] at hb
theorem sub_299 : ∀ b ∈ bds_299, m_299 &&& b.1 = b.1 := by intro b hb; simp [bds_299] at hb
theorem gl_299 : ∀ b ∈ bds_299, canon b.1 g_299 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_299] at hb
set_option maxRecDepth 10000 in
def f_299 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_299 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_299 : dagCheckRootsF m_299 g_299 bds_299 (dagRefF 1 (dagTraceF m_299 s_299 2 f_299) l_299 0) s_299 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_299_0 : treeBlockF 0 1 (dagCheckNodeF m_299 g_299 bds_299 1 (dagTraceF m_299 s_299 2 f_299) l_299) = true := by decide +kernel
theorem nc_299 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_299 g_299 bds_299 1 (dagTraceF m_299 s_299 2 f_299) l_299) k = true := (fun _ h1 h2 => treeBlockF_at nb_299_0 h1 h2)
theorem lb_299 : LowerBin m_299 s_299 g_299 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_299 sub_299 gl_299 rc_299 nc_299
def m_407 : Nat := packedNum_104
def s_407 : List Nat := [packedNum_56, packedNum_82, packedNum_92, 0xaa00aa]
def g_407 : Nat := packedNum_105
def bds_407 : List (Nat × List Nat × Nat × Nat) := [(m_299, s_299, 3, g_299)]
theorem kn_407 : KnownBin bds_407 := by
  intro b hb; simp only [bds_407, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_299
theorem sub_407 : ∀ b ∈ bds_407, m_407 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_407, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_407 : ∀ b ∈ bds_407, canon b.1 g_407 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_407, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_407 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_407 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_407 : dagCheckRootsF m_407 g_407 bds_407 (dagRefF 1 (dagTraceF m_407 s_407 4 f_407) l_407 0) s_407 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_407_0 : treeBlockF 0 1 (dagCheckNodeF m_407 g_407 bds_407 1 (dagTraceF m_407 s_407 4 f_407) l_407) = true := by decide +kernel
theorem nc_407 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_407 g_407 bds_407 1 (dagTraceF m_407 s_407 4 f_407) l_407) k = true := (fun _ h1 h2 => treeBlockF_at nb_407_0 h1 h2)
theorem lb_407 : LowerBin m_407 s_407 g_407 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_407 sub_407 gl_407 rc_407 nc_407
def m_453 : Nat := packedNum_0
def s_453 : List Nat := [packedNum_54, packedNum_81, packedNum_104, packedNum_91, 0xaaaaaaaa]
def g_453 : Nat := packedNum_106
def bds_453 : List (Nat × List Nat × Nat × Nat) := [(m_405, s_405, 8, g_405), (m_395, s_395, 7, g_395), (m_399, s_399, 6, g_399), (m_433, s_433, 5, g_433), (m_419, s_419, 5, g_419), (m_417, s_417, 5, g_417), (m_328, s_328, 4, g_328), (m_393, s_393, 5, g_393), (m_288, s_288, 4, g_288), (m_365, s_365, 4, g_365), (m_435, s_435, 4, g_435), (m_277, s_277, 4, g_277), (m_407, s_407, 5, g_407), (m_188, s_188, 3, g_188), (m_301, s_301, 4, g_301), (m_299, s_299, 3, g_299), (m_262, s_262, 4, g_262), (m_297, s_297, 4, g_297)]
theorem kn_453 : KnownBin bds_453 := by
  intro b hb; simp only [bds_453, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_405
  · exact lb_395
  · exact lb_399
  · exact lb_433
  · exact lb_419
  · exact lb_417
  · exact lb_328
  · exact lb_393
  · exact lb_288
  · exact lb_365
  · exact lb_435
  · exact lb_277
  · exact lb_407
  · exact lb_188
  · exact lb_301
  · exact lb_299
  · exact lb_262
  · exact lb_297
theorem sub_453 : ∀ b ∈ bds_453, m_453 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_453, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_453 : ∀ b ∈ bds_453, canon b.1 g_453 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_453, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_453 : Nat → Nat × Nat := unpackForestF packedNum_111 9 11
set_option maxRecDepth 10000 in
def l_453 : Nat → Nat → Option Nat := unpackLinksF packedNum_115 packedNum_123 15 5 11 9 6
set_option maxHeartbeats 0 in
theorem rc_453 : dagCheckRootsF m_453 g_453 bds_453 (dagRefF 388 (dagTraceF m_453 s_453 9 f_453) l_453 0) s_453 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_453_0 : treeBlockF 0 16 (dagCheckNodeF m_453 g_453 bds_453 388 (dagTraceF m_453 s_453 9 f_453) l_453) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_453_1 : treeBlockF 16 32 (dagCheckNodeF m_453 g_453 bds_453 388 (dagTraceF m_453 s_453 9 f_453) l_453) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_453_2 : treeBlockF 32 48 (dagCheckNodeF m_453 g_453 bds_453 388 (dagTraceF m_453 s_453 9 f_453) l_453) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_453_3 : treeBlockF 48 64 (dagCheckNodeF m_453 g_453 bds_453 388 (dagTraceF m_453 s_453 9 f_453) l_453) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_453_4 : treeBlockF 64 80 (dagCheckNodeF m_453 g_453 bds_453 388 (dagTraceF m_453 s_453 9 f_453) l_453) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_453_5 : treeBlockF 80 96 (dagCheckNodeF m_453 g_453 bds_453 388 (dagTraceF m_453 s_453 9 f_453) l_453) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_453_6 : treeBlockF 96 112 (dagCheckNodeF m_453 g_453 bds_453 388 (dagTraceF m_453 s_453 9 f_453) l_453) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_453_7 : treeBlockF 112 128 (dagCheckNodeF m_453 g_453 bds_453 388 (dagTraceF m_453 s_453 9 f_453) l_453) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_453_8 : treeBlockF 128 144 (dagCheckNodeF m_453 g_453 bds_453 388 (dagTraceF m_453 s_453 9 f_453) l_453) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_453_9 : treeBlockF 144 160 (dagCheckNodeF m_453 g_453 bds_453 388 (dagTraceF m_453 s_453 9 f_453) l_453) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_453_10 : treeBlockF 160 176 (dagCheckNodeF m_453 g_453 bds_453 388 (dagTraceF m_453 s_453 9 f_453) l_453) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_453_11 : treeBlockF 176 192 (dagCheckNodeF m_453 g_453 bds_453 388 (dagTraceF m_453 s_453 9 f_453) l_453) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_453_12 : treeBlockF 192 208 (dagCheckNodeF m_453 g_453 bds_453 388 (dagTraceF m_453 s_453 9 f_453) l_453) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_453_13 : treeBlockF 208 224 (dagCheckNodeF m_453 g_453 bds_453 388 (dagTraceF m_453 s_453 9 f_453) l_453) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_453_14 : treeBlockF 224 240 (dagCheckNodeF m_453 g_453 bds_453 388 (dagTraceF m_453 s_453 9 f_453) l_453) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_453_15 : treeBlockF 240 256 (dagCheckNodeF m_453 g_453 bds_453 388 (dagTraceF m_453 s_453 9 f_453) l_453) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_453_16 : treeBlockF 256 272 (dagCheckNodeF m_453 g_453 bds_453 388 (dagTraceF m_453 s_453 9 f_453) l_453) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_453_17 : treeBlockF 272 288 (dagCheckNodeF m_453 g_453 bds_453 388 (dagTraceF m_453 s_453 9 f_453) l_453) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_453_18 : treeBlockF 288 304 (dagCheckNodeF m_453 g_453 bds_453 388 (dagTraceF m_453 s_453 9 f_453) l_453) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_453_19 : treeBlockF 304 320 (dagCheckNodeF m_453 g_453 bds_453 388 (dagTraceF m_453 s_453 9 f_453) l_453) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_453_20 : treeBlockF 320 336 (dagCheckNodeF m_453 g_453 bds_453 388 (dagTraceF m_453 s_453 9 f_453) l_453) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_453_21 : treeBlockF 336 352 (dagCheckNodeF m_453 g_453 bds_453 388 (dagTraceF m_453 s_453 9 f_453) l_453) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_453_22 : treeBlockF 352 368 (dagCheckNodeF m_453 g_453 bds_453 388 (dagTraceF m_453 s_453 9 f_453) l_453) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_453_23 : treeBlockF 368 384 (dagCheckNodeF m_453 g_453 bds_453 388 (dagTraceF m_453 s_453 9 f_453) l_453) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_453_24 : treeBlockF 384 388 (dagCheckNodeF m_453 g_453 bds_453 388 (dagTraceF m_453 s_453 9 f_453) l_453) = true := by decide +kernel
theorem nj_453_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_453 g_453 bds_453 388 (dagTraceF m_453 s_453 9 f_453) l_453) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_453_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_453_1 h1 h2)
theorem nj_453_2 : ∀ k, 0 ≤ k → k < 48 → (dagCheckNodeF m_453 g_453 bds_453 388 (dagTraceF m_453 s_453 9 f_453) l_453) k = true := block_join nj_453_1 (fun _ h1 h2 => treeBlockF_at nb_453_2 h1 h2)
theorem nj_453_3 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_453 g_453 bds_453 388 (dagTraceF m_453 s_453 9 f_453) l_453) k = true := block_join nj_453_2 (fun _ h1 h2 => treeBlockF_at nb_453_3 h1 h2)
theorem nj_453_4 : ∀ k, 0 ≤ k → k < 80 → (dagCheckNodeF m_453 g_453 bds_453 388 (dagTraceF m_453 s_453 9 f_453) l_453) k = true := block_join nj_453_3 (fun _ h1 h2 => treeBlockF_at nb_453_4 h1 h2)
theorem nj_453_5 : ∀ k, 0 ≤ k → k < 96 → (dagCheckNodeF m_453 g_453 bds_453 388 (dagTraceF m_453 s_453 9 f_453) l_453) k = true := block_join nj_453_4 (fun _ h1 h2 => treeBlockF_at nb_453_5 h1 h2)
theorem nj_453_6 : ∀ k, 0 ≤ k → k < 112 → (dagCheckNodeF m_453 g_453 bds_453 388 (dagTraceF m_453 s_453 9 f_453) l_453) k = true := block_join nj_453_5 (fun _ h1 h2 => treeBlockF_at nb_453_6 h1 h2)
theorem nj_453_7 : ∀ k, 0 ≤ k → k < 128 → (dagCheckNodeF m_453 g_453 bds_453 388 (dagTraceF m_453 s_453 9 f_453) l_453) k = true := block_join nj_453_6 (fun _ h1 h2 => treeBlockF_at nb_453_7 h1 h2)
theorem nj_453_8 : ∀ k, 0 ≤ k → k < 144 → (dagCheckNodeF m_453 g_453 bds_453 388 (dagTraceF m_453 s_453 9 f_453) l_453) k = true := block_join nj_453_7 (fun _ h1 h2 => treeBlockF_at nb_453_8 h1 h2)
theorem nj_453_9 : ∀ k, 0 ≤ k → k < 160 → (dagCheckNodeF m_453 g_453 bds_453 388 (dagTraceF m_453 s_453 9 f_453) l_453) k = true := block_join nj_453_8 (fun _ h1 h2 => treeBlockF_at nb_453_9 h1 h2)
theorem nj_453_10 : ∀ k, 0 ≤ k → k < 176 → (dagCheckNodeF m_453 g_453 bds_453 388 (dagTraceF m_453 s_453 9 f_453) l_453) k = true := block_join nj_453_9 (fun _ h1 h2 => treeBlockF_at nb_453_10 h1 h2)
theorem nj_453_11 : ∀ k, 0 ≤ k → k < 192 → (dagCheckNodeF m_453 g_453 bds_453 388 (dagTraceF m_453 s_453 9 f_453) l_453) k = true := block_join nj_453_10 (fun _ h1 h2 => treeBlockF_at nb_453_11 h1 h2)
theorem nj_453_12 : ∀ k, 0 ≤ k → k < 208 → (dagCheckNodeF m_453 g_453 bds_453 388 (dagTraceF m_453 s_453 9 f_453) l_453) k = true := block_join nj_453_11 (fun _ h1 h2 => treeBlockF_at nb_453_12 h1 h2)
theorem nj_453_13 : ∀ k, 0 ≤ k → k < 224 → (dagCheckNodeF m_453 g_453 bds_453 388 (dagTraceF m_453 s_453 9 f_453) l_453) k = true := block_join nj_453_12 (fun _ h1 h2 => treeBlockF_at nb_453_13 h1 h2)
theorem nj_453_14 : ∀ k, 0 ≤ k → k < 240 → (dagCheckNodeF m_453 g_453 bds_453 388 (dagTraceF m_453 s_453 9 f_453) l_453) k = true := block_join nj_453_13 (fun _ h1 h2 => treeBlockF_at nb_453_14 h1 h2)
theorem nj_453_15 : ∀ k, 0 ≤ k → k < 256 → (dagCheckNodeF m_453 g_453 bds_453 388 (dagTraceF m_453 s_453 9 f_453) l_453) k = true := block_join nj_453_14 (fun _ h1 h2 => treeBlockF_at nb_453_15 h1 h2)
theorem nj_453_16 : ∀ k, 0 ≤ k → k < 272 → (dagCheckNodeF m_453 g_453 bds_453 388 (dagTraceF m_453 s_453 9 f_453) l_453) k = true := block_join nj_453_15 (fun _ h1 h2 => treeBlockF_at nb_453_16 h1 h2)
theorem nj_453_17 : ∀ k, 0 ≤ k → k < 288 → (dagCheckNodeF m_453 g_453 bds_453 388 (dagTraceF m_453 s_453 9 f_453) l_453) k = true := block_join nj_453_16 (fun _ h1 h2 => treeBlockF_at nb_453_17 h1 h2)
theorem nj_453_18 : ∀ k, 0 ≤ k → k < 304 → (dagCheckNodeF m_453 g_453 bds_453 388 (dagTraceF m_453 s_453 9 f_453) l_453) k = true := block_join nj_453_17 (fun _ h1 h2 => treeBlockF_at nb_453_18 h1 h2)
theorem nj_453_19 : ∀ k, 0 ≤ k → k < 320 → (dagCheckNodeF m_453 g_453 bds_453 388 (dagTraceF m_453 s_453 9 f_453) l_453) k = true := block_join nj_453_18 (fun _ h1 h2 => treeBlockF_at nb_453_19 h1 h2)
theorem nj_453_20 : ∀ k, 0 ≤ k → k < 336 → (dagCheckNodeF m_453 g_453 bds_453 388 (dagTraceF m_453 s_453 9 f_453) l_453) k = true := block_join nj_453_19 (fun _ h1 h2 => treeBlockF_at nb_453_20 h1 h2)
theorem nj_453_21 : ∀ k, 0 ≤ k → k < 352 → (dagCheckNodeF m_453 g_453 bds_453 388 (dagTraceF m_453 s_453 9 f_453) l_453) k = true := block_join nj_453_20 (fun _ h1 h2 => treeBlockF_at nb_453_21 h1 h2)
theorem nj_453_22 : ∀ k, 0 ≤ k → k < 368 → (dagCheckNodeF m_453 g_453 bds_453 388 (dagTraceF m_453 s_453 9 f_453) l_453) k = true := block_join nj_453_21 (fun _ h1 h2 => treeBlockF_at nb_453_22 h1 h2)
theorem nj_453_23 : ∀ k, 0 ≤ k → k < 384 → (dagCheckNodeF m_453 g_453 bds_453 388 (dagTraceF m_453 s_453 9 f_453) l_453) k = true := block_join nj_453_22 (fun _ h1 h2 => treeBlockF_at nb_453_23 h1 h2)
theorem nj_453_24 : ∀ k, 0 ≤ k → k < 388 → (dagCheckNodeF m_453 g_453 bds_453 388 (dagTraceF m_453 s_453 9 f_453) l_453) k = true := block_join nj_453_23 (fun _ h1 h2 => treeBlockF_at nb_453_24 h1 h2)
theorem nc_453 : ∀ k, 0 ≤ k → k < 388 → (dagCheckNodeF m_453 g_453 bds_453 388 (dagTraceF m_453 s_453 9 f_453) l_453) k = true := nj_453_24
theorem lb_453 : LowerBin m_453 s_453 g_453 10 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_453 sub_453 gl_453 rc_453 nc_453
def m_157 : Nat := packedNum_124
def s_157 : List Nat := [packedNum_125, packedNum_126]
def g_157 : Nat := packedNum_127
def bds_157 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_157 : KnownBin bds_157 := by intro b hb; simp [bds_157] at hb
theorem sub_157 : ∀ b ∈ bds_157, m_157 &&& b.1 = b.1 := by intro b hb; simp [bds_157] at hb
theorem gl_157 : ∀ b ∈ bds_157, canon b.1 g_157 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_157] at hb
set_option maxRecDepth 10000 in
def f_157 : Nat → Nat × Nat := unpackForestF 0x3 1 2
set_option maxRecDepth 10000 in
def l_157 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x3 2 1 2 1 2
set_option maxHeartbeats 0 in
theorem rc_157 : dagCheckRootsF m_157 g_157 bds_157 (dagRefF 1 (dagTraceF m_157 s_157 2 f_157) l_157 0) s_157 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_157_0 : treeBlockF 0 1 (dagCheckNodeF m_157 g_157 bds_157 1 (dagTraceF m_157 s_157 2 f_157) l_157) = true := by decide +kernel
theorem nc_157 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_157 g_157 bds_157 1 (dagTraceF m_157 s_157 2 f_157) l_157) k = true := (fun _ h1 h2 => treeBlockF_at nb_157_0 h1 h2)
theorem lb_157 : LowerBin m_157 s_157 g_157 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_157 sub_157 gl_157 rc_157 nc_157
def m_357 : Nat := packedNum_128
def s_357 : List Nat := [packedNum_124, packedNum_129, packedNum_130]
def g_357 : Nat := packedNum_127
def bds_357 : List (Nat × List Nat × Nat × Nat) := [(m_157, s_157, 3, g_157)]
theorem kn_357 : KnownBin bds_357 := by
  intro b hb; simp only [bds_357, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_157
theorem sub_357 : ∀ b ∈ bds_357, m_357 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_357, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_357 : ∀ b ∈ bds_357, canon b.1 g_357 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_357, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_357 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_357 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_357 : dagCheckRootsF m_357 g_357 bds_357 (dagRefF 0 (dagTraceF m_357 s_357 3 f_357) l_357 0) s_357 3 = true := by decide +kernel
theorem nc_357 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_357 g_357 bds_357 0 (dagTraceF m_357 s_357 3 f_357) l_357) k = true := by omega
theorem lb_357 : LowerBin m_357 s_357 g_357 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_357 sub_357 gl_357 rc_357 nc_357
def m_114 : Nat := packedNum_131
def s_114 : List Nat := [packedNum_132, 0x500000]
def g_114 : Nat := packedNum_133
def bds_114 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_114 : KnownBin bds_114 := by intro b hb; simp [bds_114] at hb
theorem sub_114 : ∀ b ∈ bds_114, m_114 &&& b.1 = b.1 := by intro b hb; simp [bds_114] at hb
theorem gl_114 : ∀ b ∈ bds_114, canon b.1 g_114 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_114] at hb
set_option maxRecDepth 10000 in
def f_114 : Nat → Nat × Nat := unpackForestF 0x3 1 2
set_option maxRecDepth 10000 in
def l_114 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x3 2 1 2 1 2
set_option maxHeartbeats 0 in
theorem rc_114 : dagCheckRootsF m_114 g_114 bds_114 (dagRefF 1 (dagTraceF m_114 s_114 2 f_114) l_114 0) s_114 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_114_0 : treeBlockF 0 1 (dagCheckNodeF m_114 g_114 bds_114 1 (dagTraceF m_114 s_114 2 f_114) l_114) = true := by decide +kernel
theorem nc_114 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_114 g_114 bds_114 1 (dagTraceF m_114 s_114 2 f_114) l_114) k = true := (fun _ h1 h2 => treeBlockF_at nb_114_0 h1 h2)
theorem lb_114 : LowerBin m_114 s_114 g_114 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_114 sub_114 gl_114 rc_114 nc_114
def m_314 : Nat := packedNum_134
def s_314 : List Nat := [packedNum_131, packedNum_135, 0xf00000]
def g_314 : Nat := packedNum_136
def bds_314 : List (Nat × List Nat × Nat × Nat) := [(m_114, s_114, 3, g_114)]
theorem kn_314 : KnownBin bds_314 := by
  intro b hb; simp only [bds_314, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_114
theorem sub_314 : ∀ b ∈ bds_314, m_314 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_314, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_314 : ∀ b ∈ bds_314, canon b.1 g_314 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_314, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_314 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_314 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_314 : dagCheckRootsF m_314 g_314 bds_314 (dagRefF 0 (dagTraceF m_314 s_314 3 f_314) l_314 0) s_314 3 = true := by decide +kernel
theorem nc_314 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_314 g_314 bds_314 0 (dagTraceF m_314 s_314 3 f_314) l_314) k = true := by omega
theorem lb_314 : LowerBin m_314 s_314 g_314 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_314 sub_314 gl_314 rc_314 nc_314
def m_265 : Nat := packedNum_137
def s_265 : List Nat := [packedNum_138, packedNum_139, 0x500050]
def g_265 : Nat := packedNum_140
def bds_265 : List (Nat × List Nat × Nat × Nat) := [(m_114, s_114, 3, g_114)]
theorem kn_265 : KnownBin bds_265 := by
  intro b hb; simp only [bds_265, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_114
theorem sub_265 : ∀ b ∈ bds_265, m_265 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_265, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_265 : ∀ b ∈ bds_265, canon b.1 g_265 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_265, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_265 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_265 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_265 : dagCheckRootsF m_265 g_265 bds_265 (dagRefF 0 (dagTraceF m_265 s_265 3 f_265) l_265 0) s_265 3 = true := by decide +kernel
theorem nc_265 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_265 g_265 bds_265 0 (dagTraceF m_265 s_265 3 f_265) l_265) k = true := by omega
theorem lb_265 : LowerBin m_265 s_265 g_265 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_265 sub_265 gl_265 rc_265 nc_265
def m_272 : Nat := packedNum_141
def s_272 : List Nat := [packedNum_142, packedNum_143, 0xc000c0]
def g_272 : Nat := packedNum_144
def bds_272 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_272 : KnownBin bds_272 := by intro b hb; simp [bds_272] at hb
theorem sub_272 : ∀ b ∈ bds_272, m_272 &&& b.1 = b.1 := by intro b hb; simp [bds_272] at hb
theorem gl_272 : ∀ b ∈ bds_272, canon b.1 g_272 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_272] at hb
set_option maxRecDepth 10000 in
def f_272 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_272 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_272 : dagCheckRootsF m_272 g_272 bds_272 (dagRefF 1 (dagTraceF m_272 s_272 2 f_272) l_272 0) s_272 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_272_0 : treeBlockF 0 1 (dagCheckNodeF m_272 g_272 bds_272 1 (dagTraceF m_272 s_272 2 f_272) l_272) = true := by decide +kernel
theorem nc_272 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_272 g_272 bds_272 1 (dagTraceF m_272 s_272 2 f_272) l_272) k = true := (fun _ h1 h2 => treeBlockF_at nb_272_0 h1 h2)
theorem lb_272 : LowerBin m_272 s_272 g_272 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_272 sub_272 gl_272 rc_272 nc_272
def m_415 : Nat := packedNum_145
def s_415 : List Nat := [packedNum_137, packedNum_146, packedNum_147, 0xf000f0]
def g_415 : Nat := packedNum_148
def bds_415 : List (Nat × List Nat × Nat × Nat) := [(m_357, s_357, 4, g_357), (m_314, s_314, 4, g_314), (m_265, s_265, 4, g_265), (m_114, s_114, 3, g_114), (m_272, s_272, 3, g_272), (m_157, s_157, 3, g_157)]
theorem kn_415 : KnownBin bds_415 := by
  intro b hb; simp only [bds_415, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_357
  · exact lb_314
  · exact lb_265
  · exact lb_114
  · exact lb_272
  · exact lb_157
theorem sub_415 : ∀ b ∈ bds_415, m_415 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_415, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_415 : ∀ b ∈ bds_415, canon b.1 g_415 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_415, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_415 : Nat → Nat × Nat := unpackForestF packedNum_149 5 10
set_option maxRecDepth 10000 in
def l_415 : Nat → Nat → Option Nat := unpackLinksF packedNum_150 packedNum_151 10 4 10 6 5
set_option maxHeartbeats 0 in
theorem rc_415 : dagCheckRootsF m_415 g_415 bds_415 (dagRefF 38 (dagTraceF m_415 s_415 6 f_415) l_415 0) s_415 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_415_0 : treeBlockF 0 16 (dagCheckNodeF m_415 g_415 bds_415 38 (dagTraceF m_415 s_415 6 f_415) l_415) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_415_1 : treeBlockF 16 32 (dagCheckNodeF m_415 g_415 bds_415 38 (dagTraceF m_415 s_415 6 f_415) l_415) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_415_2 : treeBlockF 32 38 (dagCheckNodeF m_415 g_415 bds_415 38 (dagTraceF m_415 s_415 6 f_415) l_415) = true := by decide +kernel
theorem nj_415_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_415 g_415 bds_415 38 (dagTraceF m_415 s_415 6 f_415) l_415) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_415_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_415_1 h1 h2)
theorem nj_415_2 : ∀ k, 0 ≤ k → k < 38 → (dagCheckNodeF m_415 g_415 bds_415 38 (dagTraceF m_415 s_415 6 f_415) l_415) k = true := block_join nj_415_1 (fun _ h1 h2 => treeBlockF_at nb_415_2 h1 h2)
theorem nc_415 : ∀ k, 0 ≤ k → k < 38 → (dagCheckNodeF m_415 g_415 bds_415 38 (dagTraceF m_415 s_415 6 f_415) l_415) k = true := nj_415_2
theorem lb_415 : LowerBin m_415 s_415 g_415 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_415 sub_415 gl_415 rc_415 nc_415
def m_327 : Nat := packedNum_152
def s_327 : List Nat := [packedNum_153, packedNum_124, packedNum_154]
def g_327 : Nat := packedNum_155
def bds_327 : List (Nat × List Nat × Nat × Nat) := [(m_157, s_157, 3, g_157)]
theorem kn_327 : KnownBin bds_327 := by
  intro b hb; simp only [bds_327, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_157
theorem sub_327 : ∀ b ∈ bds_327, m_327 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_327, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_327 : ∀ b ∈ bds_327, canon b.1 g_327 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_327, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_327 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_327 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_327 : dagCheckRootsF m_327 g_327 bds_327 (dagRefF 0 (dagTraceF m_327 s_327 3 f_327) l_327 0) s_327 3 = true := by decide +kernel
theorem nc_327 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_327 g_327 bds_327 0 (dagTraceF m_327 s_327 3 f_327) l_327) k = true := by omega
theorem lb_327 : LowerBin m_327 s_327 g_327 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_327 sub_327 gl_327 rc_327 nc_327
def m_187 : Nat := packedNum_154
def s_187 : List Nat := [packedNum_156, packedNum_126]
def g_187 : Nat := packedNum_157
def bds_187 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_187 : KnownBin bds_187 := by intro b hb; simp [bds_187] at hb
theorem sub_187 : ∀ b ∈ bds_187, m_187 &&& b.1 = b.1 := by intro b hb; simp [bds_187] at hb
theorem gl_187 : ∀ b ∈ bds_187, canon b.1 g_187 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_187] at hb
set_option maxRecDepth 10000 in
def f_187 : Nat → Nat × Nat := unpackForestF 0x3 1 2
set_option maxRecDepth 10000 in
def l_187 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x3 2 1 2 1 2
set_option maxHeartbeats 0 in
theorem rc_187 : dagCheckRootsF m_187 g_187 bds_187 (dagRefF 1 (dagTraceF m_187 s_187 2 f_187) l_187 0) s_187 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_187_0 : treeBlockF 0 1 (dagCheckNodeF m_187 g_187 bds_187 1 (dagTraceF m_187 s_187 2 f_187) l_187) = true := by decide +kernel
theorem nc_187 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_187 g_187 bds_187 1 (dagTraceF m_187 s_187 2 f_187) l_187) k = true := (fun _ h1 h2 => treeBlockF_at nb_187_0 h1 h2)
theorem lb_187 : LowerBin m_187 s_187 g_187 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_187 sub_187 gl_187 rc_187 nc_187
def m_287 : Nat := packedNum_158
def s_287 : List Nat := [packedNum_159, packedNum_139, 0x5050]
def g_287 : Nat := packedNum_160
def bds_287 : List (Nat × List Nat × Nat × Nat) := [(m_187, s_187, 3, g_187)]
theorem kn_287 : KnownBin bds_287 := by
  intro b hb; simp only [bds_287, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_187
theorem sub_287 : ∀ b ∈ bds_287, m_287 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_287, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_287 : ∀ b ∈ bds_287, canon b.1 g_287 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_287, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_287 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_287 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_287 : dagCheckRootsF m_287 g_287 bds_287 (dagRefF 0 (dagTraceF m_287 s_287 3 f_287) l_287 0) s_287 3 = true := by decide +kernel
theorem nc_287 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_287 g_287 bds_287 0 (dagTraceF m_287 s_287 3 f_287) l_287) k = true := by omega
theorem lb_287 : LowerBin m_287 s_287 g_287 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_287 sub_287 gl_287 rc_287 nc_287
def m_284 : Nat := packedNum_161
def s_284 : List Nat := [packedNum_162, packedNum_131, 0x50500000]
def g_284 : Nat := packedNum_163
def bds_284 : List (Nat × List Nat × Nat × Nat) := [(m_114, s_114, 3, g_114)]
theorem kn_284 : KnownBin bds_284 := by
  intro b hb; simp only [bds_284, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_114
theorem sub_284 : ∀ b ∈ bds_284, m_284 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_284, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_284 : ∀ b ∈ bds_284, canon b.1 g_284 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_284, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_284 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_284 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_284 : dagCheckRootsF m_284 g_284 bds_284 (dagRefF 0 (dagTraceF m_284 s_284 3 f_284) l_284 0) s_284 3 = true := by decide +kernel
theorem nc_284 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_284 g_284 bds_284 0 (dagTraceF m_284 s_284 3 f_284) l_284) k = true := by omega
theorem lb_284 : LowerBin m_284 s_284 g_284 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_284 sub_284 gl_284 rc_284 nc_284
def m_398 : Nat := packedNum_164
def s_398 : List Nat := [packedNum_165, packedNum_137, packedNum_158, 0x50505050]
def g_398 : Nat := packedNum_166
def bds_398 : List (Nat × List Nat × Nat × Nat) := [(m_327, s_327, 4, g_327), (m_287, s_287, 4, g_287), (m_265, s_265, 4, g_265), (m_284, s_284, 4, g_284)]
theorem kn_398 : KnownBin bds_398 := by
  intro b hb; simp only [bds_398, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_327
  · exact lb_287
  · exact lb_265
  · exact lb_284
theorem sub_398 : ∀ b ∈ bds_398, m_398 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_398, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_398 : ∀ b ∈ bds_398, canon b.1 g_398 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_398, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_398 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_398 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_398 : dagCheckRootsF m_398 g_398 bds_398 (dagRefF 1 (dagTraceF m_398 s_398 5 f_398) l_398 0) s_398 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_0 : treeBlockF 0 1 (dagCheckNodeF m_398 g_398 bds_398 1 (dagTraceF m_398 s_398 5 f_398) l_398) = true := by decide +kernel
theorem nc_398 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_398 g_398 bds_398 1 (dagTraceF m_398 s_398 5 f_398) l_398) k = true := (fun _ h1 h2 => treeBlockF_at nb_398_0 h1 h2)
theorem lb_398 : LowerBin m_398 s_398 g_398 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_398 sub_398 gl_398 rc_398 nc_398
def m_379 : Nat := packedNum_167
def s_379 : List Nat := [packedNum_154, packedNum_168, packedNum_130]
def g_379 : Nat := packedNum_157
def bds_379 : List (Nat × List Nat × Nat × Nat) := [(m_187, s_187, 3, g_187)]
theorem kn_379 : KnownBin bds_379 := by
  intro b hb; simp only [bds_379, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_187
theorem sub_379 : ∀ b ∈ bds_379, m_379 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_379, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_379 : ∀ b ∈ bds_379, canon b.1 g_379 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_379, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_379 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_379 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_379 : dagCheckRootsF m_379 g_379 bds_379 (dagRefF 0 (dagTraceF m_379 s_379 3 f_379) l_379 0) s_379 3 = true := by decide +kernel
theorem nc_379 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_379 g_379 bds_379 0 (dagTraceF m_379 s_379 3 f_379) l_379) k = true := by omega
theorem lb_379 : LowerBin m_379 s_379 g_379 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_379 sub_379 gl_379 rc_379 nc_379
def m_441 : Nat := packedNum_169
def s_441 : List Nat := [packedNum_152, packedNum_170, packedNum_128, packedNum_167]
def g_441 : Nat := packedNum_155
def bds_441 : List (Nat × List Nat × Nat × Nat) := [(m_379, s_379, 4, g_379)]
theorem kn_441 : KnownBin bds_441 := by
  intro b hb; simp only [bds_441, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_379
theorem sub_441 : ∀ b ∈ bds_441, m_441 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_441, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_441 : ∀ b ∈ bds_441, canon b.1 g_441 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_441, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_441 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_441 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_441 : dagCheckRootsF m_441 g_441 bds_441 (dagRefF 0 (dagTraceF m_441 s_441 4 f_441) l_441 0) s_441 4 = true := by decide +kernel
theorem nc_441 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_441 g_441 bds_441 0 (dagTraceF m_441 s_441 4 f_441) l_441) k = true := by omega
theorem lb_441 : LowerBin m_441 s_441 g_441 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_441 sub_441 gl_441 rc_441 nc_441
def m_427 : Nat := packedNum_171
def s_427 : List Nat := [packedNum_158, packedNum_172, packedNum_147, 0xf0f0]
def g_427 : Nat := packedNum_160
def bds_427 : List (Nat × List Nat × Nat × Nat) := [(m_379, s_379, 4, g_379)]
theorem kn_427 : KnownBin bds_427 := by
  intro b hb; simp only [bds_427, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_379
theorem sub_427 : ∀ b ∈ bds_427, m_427 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_427, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_427 : ∀ b ∈ bds_427, canon b.1 g_427 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_427, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_427 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_427 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_427 : dagCheckRootsF m_427 g_427 bds_427 (dagRefF 0 (dagTraceF m_427 s_427 4 f_427) l_427 0) s_427 4 = true := by decide +kernel
theorem nc_427 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_427 g_427 bds_427 0 (dagTraceF m_427 s_427 4 f_427) l_427) k = true := by omega
theorem lb_427 : LowerBin m_427 s_427 g_427 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_427 sub_427 gl_427 rc_427 nc_427
def m_291 : Nat := packedNum_173
def s_291 : List Nat := [packedNum_162, packedNum_135, 0x30300000]
def g_291 : Nat := packedNum_174
def bds_291 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_291 : KnownBin bds_291 := by intro b hb; simp [bds_291] at hb
theorem sub_291 : ∀ b ∈ bds_291, m_291 &&& b.1 = b.1 := by intro b hb; simp [bds_291] at hb
theorem gl_291 : ∀ b ∈ bds_291, canon b.1 g_291 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_291] at hb
set_option maxRecDepth 10000 in
def f_291 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_291 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_291 : dagCheckRootsF m_291 g_291 bds_291 (dagRefF 1 (dagTraceF m_291 s_291 2 f_291) l_291 0) s_291 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_291_0 : treeBlockF 0 1 (dagCheckNodeF m_291 g_291 bds_291 1 (dagTraceF m_291 s_291 2 f_291) l_291) = true := by decide +kernel
theorem nc_291 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_291 g_291 bds_291 1 (dagTraceF m_291 s_291 2 f_291) l_291) k = true := (fun _ h1 h2 => treeBlockF_at nb_291_0 h1 h2)
theorem lb_291 : LowerBin m_291 s_291 g_291 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_291 sub_291 gl_291 rc_291 nc_291
def m_402 : Nat := packedNum_175
def s_402 : List Nat := [packedNum_165, packedNum_146, packedNum_172, 0x30303030]
def g_402 : Nat := packedNum_176
def bds_402 : List (Nat × List Nat × Nat × Nat) := [(m_291, s_291, 3, g_291)]
theorem kn_402 : KnownBin bds_402 := by
  intro b hb; simp only [bds_402, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_291
theorem sub_402 : ∀ b ∈ bds_402, m_402 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_402, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_402 : ∀ b ∈ bds_402, canon b.1 g_402 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_402, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_402 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_402 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_402 : dagCheckRootsF m_402 g_402 bds_402 (dagRefF 1 (dagTraceF m_402 s_402 4 f_402) l_402 0) s_402 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_402_0 : treeBlockF 0 1 (dagCheckNodeF m_402 g_402 bds_402 1 (dagTraceF m_402 s_402 4 f_402) l_402) = true := by decide +kernel
theorem nc_402 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_402 g_402 bds_402 1 (dagTraceF m_402 s_402 4 f_402) l_402) k = true := (fun _ h1 h2 => treeBlockF_at nb_402_0 h1 h2)
theorem lb_402 : LowerBin m_402 s_402 g_402 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_402 sub_402 gl_402 rc_402 nc_402
def m_425 : Nat := packedNum_177
def s_425 : List Nat := [packedNum_161, packedNum_173, packedNum_134, 0xf0f00000]
def g_425 : Nat := packedNum_178
def bds_425 : List (Nat × List Nat × Nat × Nat) := [(m_314, s_314, 4, g_314)]
theorem kn_425 : KnownBin bds_425 := by
  intro b hb; simp only [bds_425, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_314
theorem sub_425 : ∀ b ∈ bds_425, m_425 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_425, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_425 : ∀ b ∈ bds_425, canon b.1 g_425 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_425, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_425 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_425 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_425 : dagCheckRootsF m_425 g_425 bds_425 (dagRefF 0 (dagTraceF m_425 s_425 4 f_425) l_425 0) s_425 4 = true := by decide +kernel
theorem nc_425 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_425 g_425 bds_425 0 (dagTraceF m_425 s_425 4 f_425) l_425) k = true := by omega
theorem lb_425 : LowerBin m_425 s_425 g_425 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_425 sub_425 gl_425 rc_425 nc_425
def m_401 : Nat := packedNum_179
def s_401 : List Nat := [packedNum_180, packedNum_141, packedNum_181, 0xc0c0c0c0]
def g_401 : Nat := packedNum_182
def bds_401 : List (Nat × List Nat × Nat × Nat) := [(m_272, s_272, 3, g_272)]
theorem kn_401 : KnownBin bds_401 := by
  intro b hb; simp only [bds_401, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_272
theorem sub_401 : ∀ b ∈ bds_401, m_401 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_401, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_401 : ∀ b ∈ bds_401, canon b.1 g_401 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_401, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_401 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_401 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_401 : dagCheckRootsF m_401 g_401 bds_401 (dagRefF 0 (dagTraceF m_401 s_401 3 f_401) l_401 0) s_401 3 = true := by decide +kernel
theorem nc_401 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_401 g_401 bds_401 0 (dagTraceF m_401 s_401 3 f_401) l_401) k = true := by omega
theorem lb_401 : LowerBin m_401 s_401 g_401 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_401 sub_401 gl_401 rc_401 nc_401
def m_413 : Nat := packedNum_183
def s_413 : List Nat := [packedNum_184, packedNum_185, packedNum_186, 0xf000f000]
def g_413 : Nat := packedNum_187
def bds_413 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_413 : KnownBin bds_413 := by intro b hb; simp [bds_413] at hb
theorem sub_413 : ∀ b ∈ bds_413, m_413 &&& b.1 = b.1 := by intro b hb; simp [bds_413] at hb
theorem gl_413 : ∀ b ∈ bds_413, canon b.1 g_413 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_413] at hb
set_option maxRecDepth 10000 in
def f_413 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_413 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_413 : dagCheckRootsF m_413 g_413 bds_413 (dagRefF 1 (dagTraceF m_413 s_413 3 f_413) l_413 0) s_413 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_413_0 : treeBlockF 0 1 (dagCheckNodeF m_413 g_413 bds_413 1 (dagTraceF m_413 s_413 3 f_413) l_413) = true := by decide +kernel
theorem nc_413 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_413 g_413 bds_413 1 (dagTraceF m_413 s_413 3 f_413) l_413) k = true := (fun _ h1 h2 => treeBlockF_at nb_413_0 h1 h2)
theorem lb_413 : LowerBin m_413 s_413 g_413 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_413 sub_413 gl_413 rc_413 nc_413
def m_457 : Nat := packedNum_2
def s_457 : List Nat := [packedNum_164, packedNum_175, packedNum_145, packedNum_171, 0xf0f0f0f0]
def g_457 : Nat := packedNum_188
def bds_457 : List (Nat × List Nat × Nat × Nat) := [(m_415, s_415, 7, g_415), (m_398, s_398, 6, g_398), (m_441, s_441, 5, g_441), (m_427, s_427, 5, g_427), (m_402, s_402, 5, g_402), (m_425, s_425, 5, g_425), (m_327, s_327, 4, g_327), (m_401, s_401, 4, g_401), (m_379, s_379, 4, g_379), (m_287, s_287, 4, g_287), (m_284, s_284, 4, g_284), (m_413, s_413, 4, g_413), (m_187, s_187, 3, g_187), (m_291, s_291, 3, g_291), (m_357, s_357, 4, g_357)]
theorem kn_457 : KnownBin bds_457 := by
  intro b hb; simp only [bds_457, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_415
  · exact lb_398
  · exact lb_441
  · exact lb_427
  · exact lb_402
  · exact lb_425
  · exact lb_327
  · exact lb_401
  · exact lb_379
  · exact lb_287
  · exact lb_284
  · exact lb_413
  · exact lb_187
  · exact lb_291
  · exact lb_357
theorem sub_457 : ∀ b ∈ bds_457, m_457 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_457, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_457 : ∀ b ∈ bds_457, canon b.1 g_457 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_457, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_457 : Nat → Nat × Nat := unpackForestF packedNum_189 5 11
set_option maxRecDepth 10000 in
def l_457 : Nat → Nat → Option Nat := unpackLinksF packedNum_190 packedNum_191 11 5 11 6 6
set_option maxHeartbeats 0 in
theorem rc_457 : dagCheckRootsF m_457 g_457 bds_457 (dagRefF 48 (dagTraceF m_457 s_457 8 f_457) l_457 0) s_457 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_457_0 : treeBlockF 0 16 (dagCheckNodeF m_457 g_457 bds_457 48 (dagTraceF m_457 s_457 8 f_457) l_457) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_457_1 : treeBlockF 16 32 (dagCheckNodeF m_457 g_457 bds_457 48 (dagTraceF m_457 s_457 8 f_457) l_457) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_457_2 : treeBlockF 32 48 (dagCheckNodeF m_457 g_457 bds_457 48 (dagTraceF m_457 s_457 8 f_457) l_457) = true := by decide +kernel
theorem nj_457_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_457 g_457 bds_457 48 (dagTraceF m_457 s_457 8 f_457) l_457) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_457_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_457_1 h1 h2)
theorem nj_457_2 : ∀ k, 0 ≤ k → k < 48 → (dagCheckNodeF m_457 g_457 bds_457 48 (dagTraceF m_457 s_457 8 f_457) l_457) k = true := block_join nj_457_1 (fun _ h1 h2 => treeBlockF_at nb_457_2 h1 h2)
theorem nc_457 : ∀ k, 0 ≤ k → k < 48 → (dagCheckNodeF m_457 g_457 bds_457 48 (dagTraceF m_457 s_457 8 f_457) l_457) k = true := nj_457_2
theorem lb_457 : LowerBin m_457 s_457 g_457 9 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_457 sub_457 gl_457 rc_457 nc_457
def m_459 : Nat := packedNum_3
def s_459 : List Nat := [packedNum_192, packedNum_193, packedNum_194, packedNum_195, 0xff00ff00]
def g_459 : Nat := packedNum_196
def bds_459 : List (Nat × List Nat × Nat × Nat) := [(m_405, s_405, 8, g_405)]
theorem kn_459 : KnownBin bds_459 := by
  intro b hb; simp only [bds_459, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_405
theorem sub_459 : ∀ b ∈ bds_459, m_459 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_459, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_459 : ∀ b ∈ bds_459, canon b.1 g_459 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_459, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_459 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_459 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_459 : dagCheckRootsF m_459 g_459 bds_459 (dagRefF 0 (dagTraceF m_459 s_459 8 f_459) l_459 0) s_459 8 = true := by decide +kernel
theorem nc_459 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_459 g_459 bds_459 0 (dagTraceF m_459 s_459 8 f_459) l_459) k = true := by omega
theorem lb_459 : LowerBin m_459 s_459 g_459 9 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_459 sub_459 gl_459 rc_459 nc_459
def m_456 : Nat := packedNum_7
def s_456 : List Nat := [packedNum_197, packedNum_198, packedNum_199, packedNum_200, 0x33333333]
def g_456 : Nat := packedNum_201
def bds_456 : List (Nat × List Nat × Nat × Nat) := [(m_395, s_395, 7, g_395)]
theorem kn_456 : KnownBin bds_456 := by
  intro b hb; simp only [bds_456, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_395
theorem sub_456 : ∀ b ∈ bds_456, m_456 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_456, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_456 : ∀ b ∈ bds_456, canon b.1 g_456 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_456, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_456 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_456 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_456 : dagCheckRootsF m_456 g_456 bds_456 (dagRefF 0 (dagTraceF m_456 s_456 7 f_456) l_456 0) s_456 7 = true := by decide +kernel
theorem nc_456 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_456 g_456 bds_456 0 (dagTraceF m_456 s_456 7 f_456) l_456) k = true := by omega
theorem lb_456 : LowerBin m_456 s_456 g_456 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_456 sub_456 gl_456 rc_456 nc_456
def m_119 : Nat := packedNum_202
def s_119 : List Nat := [packedNum_203, 0x500]
def g_119 : Nat := packedNum_204
def bds_119 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_119 : KnownBin bds_119 := by intro b hb; simp [bds_119] at hb
theorem sub_119 : ∀ b ∈ bds_119, m_119 &&& b.1 = b.1 := by intro b hb; simp [bds_119] at hb
theorem gl_119 : ∀ b ∈ bds_119, canon b.1 g_119 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_119] at hb
set_option maxRecDepth 10000 in
def f_119 : Nat → Nat × Nat := unpackForestF 0x3 1 2
set_option maxRecDepth 10000 in
def l_119 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x3 2 1 2 1 2
set_option maxHeartbeats 0 in
theorem rc_119 : dagCheckRootsF m_119 g_119 bds_119 (dagRefF 1 (dagTraceF m_119 s_119 2 f_119) l_119 0) s_119 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_119_0 : treeBlockF 0 1 (dagCheckNodeF m_119 g_119 bds_119 1 (dagTraceF m_119 s_119 2 f_119) l_119) = true := by decide +kernel
theorem nc_119 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_119 g_119 bds_119 1 (dagTraceF m_119 s_119 2 f_119) l_119) k = true := (fun _ h1 h2 => treeBlockF_at nb_119_0 h1 h2)
theorem lb_119 : LowerBin m_119 s_119 g_119 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_119 sub_119 gl_119 rc_119 nc_119
def m_302 : Nat := packedNum_205
def s_302 : List Nat := [packedNum_206, packedNum_202, 0x5500]
def g_302 : Nat := packedNum_207
def bds_302 : List (Nat × List Nat × Nat × Nat) := [(m_119, s_119, 3, g_119)]
theorem kn_302 : KnownBin bds_302 := by
  intro b hb; simp only [bds_302, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_119
theorem sub_302 : ∀ b ∈ bds_302, m_302 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_302, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_302 : ∀ b ∈ bds_302, canon b.1 g_302 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_302, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_302 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_302 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_302 : dagCheckRootsF m_302 g_302 bds_302 (dagRefF 0 (dagTraceF m_302 s_302 3 f_302) l_302 0) s_302 3 = true := by decide +kernel
theorem nc_302 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_302 g_302 bds_302 0 (dagTraceF m_302 s_302 3 f_302) l_302) k = true := by omega
theorem lb_302 : LowerBin m_302 s_302 g_302 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_302 sub_302 gl_302 rc_302 nc_302
def m_317 : Nat := packedNum_208
def s_317 : List Nat := [packedNum_202, packedNum_209, 0xf00]
def g_317 : Nat := packedNum_210
def bds_317 : List (Nat × List Nat × Nat × Nat) := [(m_118, s_118, 3, g_118)]
theorem kn_317 : KnownBin bds_317 := by
  intro b hb; simp only [bds_317, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_118
theorem sub_317 : ∀ b ∈ bds_317, m_317 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_317, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_317 : ∀ b ∈ bds_317, canon b.1 g_317 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_317, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_317 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_317 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_317 : dagCheckRootsF m_317 g_317 bds_317 (dagRefF 0 (dagTraceF m_317 s_317 2 f_317) l_317 0) s_317 2 = true := by decide +kernel
theorem nc_317 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_317 g_317 bds_317 0 (dagTraceF m_317 s_317 2 f_317) l_317) k = true := by omega
theorem lb_317 : LowerBin m_317 s_317 g_317 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_317 sub_317 gl_317 rc_317 nc_317
def m_391 : Nat := 0xff00
def s_391 : List Nat := [0x5500, 0x3300, 0xf00]
def g_391 : Nat := 0x5c00
def bds_391 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_391 : KnownBin bds_391 := by intro b hb; simp [bds_391] at hb
theorem sub_391 : ∀ b ∈ bds_391, m_391 &&& b.1 = b.1 := by intro b hb; simp [bds_391] at hb
theorem gl_391 : ∀ b ∈ bds_391, canon b.1 g_391 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_391] at hb
set_option maxRecDepth 10000 in
def f_391 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_391 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_391 : dagCheckRootsF m_391 g_391 bds_391 (dagRefF 1 (dagTraceF m_391 s_391 2 f_391) l_391 0) s_391 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_391_0 : treeBlockF 0 1 (dagCheckNodeF m_391 g_391 bds_391 1 (dagTraceF m_391 s_391 2 f_391) l_391) = true := by decide +kernel
theorem nc_391 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_391 g_391 bds_391 1 (dagTraceF m_391 s_391 2 f_391) l_391) k = true := (fun _ h1 h2 => treeBlockF_at nb_391_0 h1 h2)
theorem lb_391 : LowerBin m_391 s_391 g_391 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_391 sub_391 gl_391 rc_391 nc_391
def m_310 : Nat := packedNum_211
def s_310 : List Nat := [packedNum_206, packedNum_209, 0x3300]
def g_310 : Nat := packedNum_212
def bds_310 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_310 : KnownBin bds_310 := by intro b hb; simp [bds_310] at hb
theorem sub_310 : ∀ b ∈ bds_310, m_310 &&& b.1 = b.1 := by intro b hb; simp [bds_310] at hb
theorem gl_310 : ∀ b ∈ bds_310, canon b.1 g_310 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_310] at hb
set_option maxRecDepth 10000 in
def f_310 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_310 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_310 : dagCheckRootsF m_310 g_310 bds_310 (dagRefF 1 (dagTraceF m_310 s_310 2 f_310) l_310 0) s_310 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_310_0 : treeBlockF 0 1 (dagCheckNodeF m_310 g_310 bds_310 1 (dagTraceF m_310 s_310 2 f_310) l_310) = true := by decide +kernel
theorem nc_310 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_310 g_310 bds_310 1 (dagTraceF m_310 s_310 2 f_310) l_310) k = true := (fun _ h1 h2 => treeBlockF_at nb_310_0 h1 h2)
theorem lb_310 : LowerBin m_310 s_310 g_310 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_310 sub_310 gl_310 rc_310 nc_310
def m_431 : Nat := packedNum_195
def s_431 : List Nat := [packedNum_205, packedNum_211, packedNum_208, 0xff00]
def g_431 : Nat := packedNum_213
def bds_431 : List (Nat × List Nat × Nat × Nat) := [(m_302, s_302, 4, g_302), (m_317, s_317, 3, g_317), (m_391, s_391, 3, g_391), (m_118, s_118, 3, g_118), (m_310, s_310, 3, g_310), (m_301, s_301, 4, g_301)]
theorem kn_431 : KnownBin bds_431 := by
  intro b hb; simp only [bds_431, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_302
  · exact lb_317
  · exact lb_391
  · exact lb_118
  · exact lb_310
  · exact lb_301
theorem sub_431 : ∀ b ∈ bds_431, m_431 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_431, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_431 : ∀ b ∈ bds_431, canon b.1 g_431 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_431, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_431 : Nat → Nat × Nat := unpackForestF 0x318f 1 6
set_option maxRecDepth 10000 in
def l_431 : Nat → Nat → Option Nat := unpackLinksF 0x119 0x318f 3 1 6 1 2
set_option maxHeartbeats 0 in
theorem rc_431 : dagCheckRootsF m_431 g_431 bds_431 (dagRefF 2 (dagTraceF m_431 s_431 5 f_431) l_431 0) s_431 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_431_0 : treeBlockF 0 2 (dagCheckNodeF m_431 g_431 bds_431 2 (dagTraceF m_431 s_431 5 f_431) l_431) = true := by decide +kernel
theorem nc_431 : ∀ k, 0 ≤ k → k < 2 → (dagCheckNodeF m_431 g_431 bds_431 2 (dagTraceF m_431 s_431 5 f_431) l_431) k = true := (fun _ h1 h2 => treeBlockF_at nb_431_0 h1 h2)
theorem lb_431 : LowerBin m_431 s_431 g_431 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_431 sub_431 gl_431 rc_431 nc_431
def m_289 : Nat := packedNum_214
def s_289 : List Nat := [packedNum_215, packedNum_216, 0x505]
def g_289 : Nat := packedNum_217
def bds_289 : List (Nat × List Nat × Nat × Nat) := [(m_119, s_119, 3, g_119)]
theorem kn_289 : KnownBin bds_289 := by
  intro b hb; simp only [bds_289, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_119
theorem sub_289 : ∀ b ∈ bds_289, m_289 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_289, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_289 : ∀ b ∈ bds_289, canon b.1 g_289 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_289, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_289 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_289 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_289 : dagCheckRootsF m_289 g_289 bds_289 (dagRefF 0 (dagTraceF m_289 s_289 3 f_289) l_289 0) s_289 3 = true := by decide +kernel
theorem nc_289 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_289 g_289 bds_289 0 (dagTraceF m_289 s_289 3 f_289) l_289) k = true := by omega
theorem lb_289 : LowerBin m_289 s_289 g_289 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_289 sub_289 gl_289 rc_289 nc_289
def m_366 : Nat := packedNum_218
def s_366 : List Nat := [packedNum_219, packedNum_220, packedNum_221]
def g_366 : Nat := packedNum_222
def bds_366 : List (Nat × List Nat × Nat × Nat) := [(m_187, s_187, 3, g_187)]
theorem kn_366 : KnownBin bds_366 := by
  intro b hb; simp only [bds_366, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_187
theorem sub_366 : ∀ b ∈ bds_366, m_366 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_366, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_366 : ∀ b ∈ bds_366, canon b.1 g_366 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_366, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_366 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_366 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_366 : dagCheckRootsF m_366 g_366 bds_366 (dagRefF 0 (dagTraceF m_366 s_366 2 f_366) l_366 0) s_366 2 = true := by decide +kernel
theorem nc_366 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_366 g_366 bds_366 0 (dagTraceF m_366 s_366 2 f_366) l_366) k = true := by omega
theorem lb_366 : LowerBin m_366 s_366 g_366 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_366 sub_366 gl_366 rc_366 nc_366
def m_420 : Nat := packedNum_223
def s_420 : List Nat := [packedNum_224, packedNum_214, packedNum_225, 0x5555]
def g_420 : Nat := packedNum_226
def bds_420 : List (Nat × List Nat × Nat × Nat) := [(m_302, s_302, 4, g_302), (m_289, s_289, 4, g_289), (m_187, s_187, 3, g_187), (m_287, s_287, 4, g_287), (m_366, s_366, 3, g_366)]
theorem kn_420 : KnownBin bds_420 := by
  intro b hb; simp only [bds_420, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact lb_302
  · exact lb_289
  · exact lb_187
  · exact lb_287
  · exact lb_366
theorem sub_420 : ∀ b ∈ bds_420, m_420 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_420, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_420 : ∀ b ∈ bds_420, canon b.1 g_420 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_420, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_420 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_420 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_420 : dagCheckRootsF m_420 g_420 bds_420 (dagRefF 1 (dagTraceF m_420 s_420 5 f_420) l_420 0) s_420 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_420_0 : treeBlockF 0 1 (dagCheckNodeF m_420 g_420 bds_420 1 (dagTraceF m_420 s_420 5 f_420) l_420) = true := by decide +kernel
theorem nc_420 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_420 g_420 bds_420 1 (dagTraceF m_420 s_420 5 f_420) l_420) k = true := (fun _ h1 h2 => treeBlockF_at nb_420_0 h1 h2)
theorem lb_420 : LowerBin m_420 s_420 g_420 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_420 sub_420 gl_420 rc_420 nc_420
def m_450 : Nat := packedNum_227
def s_450 : List Nat := [packedNum_218, packedNum_228, packedNum_229, packedNum_230]
def g_450 : Nat := packedNum_231
def bds_450 : List (Nat × List Nat × Nat × Nat) := [(m_379, s_379, 4, g_379)]
theorem kn_450 : KnownBin bds_450 := by
  intro b hb; simp only [bds_450, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_379
theorem sub_450 : ∀ b ∈ bds_450, m_450 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_450, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_450 : ∀ b ∈ bds_450, canon b.1 g_450 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_450, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_450 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_450 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_450 : dagCheckRootsF m_450 g_450 bds_450 (dagRefF 0 (dagTraceF m_450 s_450 4 f_450) l_450 0) s_450 4 = true := by decide +kernel
theorem nc_450 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_450 g_450 bds_450 0 (dagTraceF m_450 s_450 4 f_450) l_450) k = true := by omega
theorem lb_450 : LowerBin m_450 s_450 g_450 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_450 sub_450 gl_450 rc_450 nc_450
def m_452 : Nat := 0xffff
def s_452 : List Nat := [0x5555, 0x3333, 0xf0f, 0xff]
def g_452 : Nat := 0x5c4c
def bds_452 : List (Nat × List Nat × Nat × Nat) := [(m_391, s_391, 3, g_391)]
theorem kn_452 : KnownBin bds_452 := by
  intro b hb; simp only [bds_452, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_391
theorem sub_452 : ∀ b ∈ bds_452, m_452 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_452, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_452 : ∀ b ∈ bds_452, canon b.1 g_452 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_452, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_452 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_452 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_452 : dagCheckRootsF m_452 g_452 bds_452 (dagRefF 0 (dagTraceF m_452 s_452 3 f_452) l_452 0) s_452 3 = true := by decide +kernel
theorem nc_452 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_452 g_452 bds_452 0 (dagTraceF m_452 s_452 3 f_452) l_452) k = true := by omega
theorem lb_452 : LowerBin m_452 s_452 g_452 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_452 sub_452 gl_452 rc_452 nc_452
def m_428 : Nat := packedNum_232
def s_428 : List Nat := [packedNum_214, packedNum_233, packedNum_234, 0xf0f]
def g_428 : Nat := packedNum_235
def bds_428 : List (Nat × List Nat × Nat × Nat) := [(m_288, s_288, 4, g_288)]
theorem kn_428 : KnownBin bds_428 := by
  intro b hb; simp only [bds_428, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_288
theorem sub_428 : ∀ b ∈ bds_428, m_428 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_428, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_428 : ∀ b ∈ bds_428, canon b.1 g_428 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_428, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_428 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_428 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_428 : dagCheckRootsF m_428 g_428 bds_428 (dagRefF 0 (dagTraceF m_428 s_428 3 f_428) l_428 0) s_428 3 = true := by decide +kernel
theorem nc_428 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_428 g_428 bds_428 0 (dagTraceF m_428 s_428 3 f_428) l_428) k = true := by omega
theorem lb_428 : LowerBin m_428 s_428 g_428 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_428 sub_428 gl_428 rc_428 nc_428
def m_462 : Nat := packedNum_10
def s_462 : List Nat := [packedNum_223, packedNum_200, packedNum_232, packedNum_236, 0xffff]
def g_462 : Nat := packedNum_237
def bds_462 : List (Nat × List Nat × Nat × Nat) := [(m_431, s_431, 6, g_431), (m_420, s_420, 6, g_420), (m_450, s_450, 5, g_450), (m_427, s_427, 5, g_427), (m_419, s_419, 5, g_419), (m_452, s_452, 4, g_452), (m_379, s_379, 4, g_379), (m_288, s_288, 4, g_288), (m_428, s_428, 4, g_428)]
theorem kn_462 : KnownBin bds_462 := by
  intro b hb; simp only [bds_462, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_431
  · exact lb_420
  · exact lb_450
  · exact lb_427
  · exact lb_419
  · exact lb_452
  · exact lb_379
  · exact lb_288
  · exact lb_428
theorem sub_462 : ∀ b ∈ bds_462, m_462 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_462, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_462 : ∀ b ∈ bds_462, canon b.1 g_462 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_462, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_462 : Nat → Nat × Nat := unpackForestF packedNum_238 1 10
set_option maxRecDepth 10000 in
def l_462 : Nat → Nat → Option Nat := unpackLinksF 0x10840e1 packedNum_239 5 2 10 2 3
set_option maxHeartbeats 0 in
theorem rc_462 : dagCheckRootsF m_462 g_462 bds_462 (dagRefF 4 (dagTraceF m_462 s_462 7 f_462) l_462 0) s_462 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_462_0 : treeBlockF 0 4 (dagCheckNodeF m_462 g_462 bds_462 4 (dagTraceF m_462 s_462 7 f_462) l_462) = true := by decide +kernel
theorem nc_462 : ∀ k, 0 ≤ k → k < 4 → (dagCheckNodeF m_462 g_462 bds_462 4 (dagTraceF m_462 s_462 7 f_462) l_462) k = true := (fun _ h1 h2 => treeBlockF_at nb_462_0 h1 h2)
theorem lb_462 : LowerBin m_462 s_462 g_462 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_462 sub_462 gl_462 rc_462 nc_462
def m_460 : Nat := packedNum_9
def s_460 : List Nat := [packedNum_240, packedNum_199, packedNum_241, packedNum_236, 0xff00ff]
def g_460 : Nat := packedNum_242
def bds_460 : List (Nat × List Nat × Nat × Nat) := [(m_415, s_415, 7, g_415)]
theorem kn_460 : KnownBin bds_460 := by
  intro b hb; simp only [bds_460, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_415
theorem sub_460 : ∀ b ∈ bds_460, m_460 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_460, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_460 : ∀ b ∈ bds_460, canon b.1 g_460 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_460, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_460 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_460 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_460 : dagCheckRootsF m_460 g_460 bds_460 (dagRefF 0 (dagTraceF m_460 s_460 7 f_460) l_460 0) s_460 7 = true := by decide +kernel
theorem nc_460 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_460 g_460 bds_460 0 (dagTraceF m_460 s_460 7 f_460) l_460) k = true := by omega
theorem lb_460 : LowerBin m_460 s_460 g_460 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_460 sub_460 gl_460 rc_460 nc_460
def m_343 : Nat := packedNum_243
def s_343 : List Nat := [packedNum_244, packedNum_245, packedNum_221]
def g_343 : Nat := packedNum_246
def bds_343 : List (Nat × List Nat × Nat × Nat) := [(m_157, s_157, 3, g_157)]
theorem kn_343 : KnownBin bds_343 := by
  intro b hb; simp only [bds_343, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_157
theorem sub_343 : ∀ b ∈ bds_343, m_343 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_343, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_343 : ∀ b ∈ bds_343, canon b.1 g_343 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_343, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_343 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_343 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_343 : dagCheckRootsF m_343 g_343 bds_343 (dagRefF 0 (dagTraceF m_343 s_343 3 f_343) l_343 0) s_343 3 = true := by decide +kernel
theorem nc_343 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_343 g_343 bds_343 0 (dagTraceF m_343 s_343 3 f_343) l_343) k = true := by omega
theorem lb_343 : LowerBin m_343 s_343 g_343 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_343 sub_343 gl_343 rc_343 nc_343
def m_189 : Nat := packedNum_220
def s_189 : List Nat := [packedNum_247, packedNum_248]
def g_189 : Nat := packedNum_249
def bds_189 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_189 : KnownBin bds_189 := by intro b hb; simp [bds_189] at hb
theorem sub_189 : ∀ b ∈ bds_189, m_189 &&& b.1 = b.1 := by intro b hb; simp [bds_189] at hb
theorem gl_189 : ∀ b ∈ bds_189, canon b.1 g_189 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_189] at hb
set_option maxRecDepth 10000 in
def f_189 : Nat → Nat × Nat := unpackForestF 0x3 1 2
set_option maxRecDepth 10000 in
def l_189 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x3 2 1 2 1 2
set_option maxHeartbeats 0 in
theorem rc_189 : dagCheckRootsF m_189 g_189 bds_189 (dagRefF 1 (dagTraceF m_189 s_189 2 f_189) l_189 0) s_189 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_189_0 : treeBlockF 0 1 (dagCheckNodeF m_189 g_189 bds_189 1 (dagTraceF m_189 s_189 2 f_189) l_189) = true := by decide +kernel
theorem nc_189 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_189 g_189 bds_189 1 (dagTraceF m_189 s_189 2 f_189) l_189) k = true := (fun _ h1 h2 => treeBlockF_at nb_189_0 h1 h2)
theorem lb_189 : LowerBin m_189 s_189 g_189 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_189 sub_189 gl_189 rc_189 nc_189
def m_329 : Nat := packedNum_250
def s_329 : List Nat := [packedNum_251, packedNum_245, packedNum_220]
def g_329 : Nat := packedNum_252
def bds_329 : List (Nat × List Nat × Nat × Nat) := [(m_189, s_189, 3, g_189)]
theorem kn_329 : KnownBin bds_329 := by
  intro b hb; simp only [bds_329, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_189
theorem sub_329 : ∀ b ∈ bds_329, m_329 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_329, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_329 : ∀ b ∈ bds_329, canon b.1 g_329 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_329, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_329 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_329 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_329 : dagCheckRootsF m_329 g_329 bds_329 (dagRefF 0 (dagTraceF m_329 s_329 3 f_329) l_329 0) s_329 3 = true := by decide +kernel
theorem nc_329 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_329 g_329 bds_329 0 (dagTraceF m_329 s_329 3 f_329) l_329) k = true := by omega
theorem lb_329 : LowerBin m_329 s_329 g_329 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_329 sub_329 gl_329 rc_329 nc_329
def m_321 : Nat := packedNum_253
def s_321 : List Nat := [packedNum_254, packedNum_255, packedNum_256]
def g_321 : Nat := packedNum_257
def bds_321 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_321 : KnownBin bds_321 := by intro b hb; simp [bds_321] at hb
theorem sub_321 : ∀ b ∈ bds_321, m_321 &&& b.1 = b.1 := by intro b hb; simp [bds_321] at hb
theorem gl_321 : ∀ b ∈ bds_321, canon b.1 g_321 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_321] at hb
set_option maxRecDepth 10000 in
def f_321 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_321 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_321 : dagCheckRootsF m_321 g_321 bds_321 (dagRefF 1 (dagTraceF m_321 s_321 2 f_321) l_321 0) s_321 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_321_0 : treeBlockF 0 1 (dagCheckNodeF m_321 g_321 bds_321 1 (dagTraceF m_321 s_321 2 f_321) l_321) = true := by decide +kernel
theorem nc_321 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_321 g_321 bds_321 1 (dagTraceF m_321 s_321 2 f_321) l_321) k = true := (fun _ h1 h2 => treeBlockF_at nb_321_0 h1 h2)
theorem lb_321 : LowerBin m_321 s_321 g_321 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_321 sub_321 gl_321 rc_321 nc_321
def m_434 : Nat := packedNum_258
def s_434 : List Nat := [packedNum_259, packedNum_250, packedNum_243, packedNum_218]
def g_434 : Nat := packedNum_260
def bds_434 : List (Nat × List Nat × Nat × Nat) := [(m_343, s_343, 4, g_343), (m_329, s_329, 4, g_329), (m_189, s_189, 3, g_189), (m_327, s_327, 4, g_327), (m_366, s_366, 3, g_366), (m_321, s_321, 3, g_321)]
theorem kn_434 : KnownBin bds_434 := by
  intro b hb; simp only [bds_434, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_343
  · exact lb_329
  · exact lb_189
  · exact lb_327
  · exact lb_366
  · exact lb_321
theorem sub_434 : ∀ b ∈ bds_434, m_434 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_434, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_434 : ∀ b ∈ bds_434, canon b.1 g_434 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_434, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_434 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_434 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_434 : dagCheckRootsF m_434 g_434 bds_434 (dagRefF 1 (dagTraceF m_434 s_434 5 f_434) l_434 0) s_434 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_434_0 : treeBlockF 0 1 (dagCheckNodeF m_434 g_434 bds_434 1 (dagTraceF m_434 s_434 5 f_434) l_434) = true := by decide +kernel
theorem nc_434 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_434 g_434 bds_434 1 (dagTraceF m_434 s_434 5 f_434) l_434) k = true := (fun _ h1 h2 => treeBlockF_at nb_434_0 h1 h2)
theorem lb_434 : LowerBin m_434 s_434 g_434 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_434 sub_434 gl_434 rc_434 nc_434
def m_446 : Nat := packedNum_261
def s_446 : List Nat := [packedNum_243, packedNum_262, packedNum_263, packedNum_230]
def g_446 : Nat := packedNum_264
def bds_446 : List (Nat × List Nat × Nat × Nat) := [(m_357, s_357, 4, g_357)]
theorem kn_446 : KnownBin bds_446 := by
  intro b hb; simp only [bds_446, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_357
theorem sub_446 : ∀ b ∈ bds_446, m_446 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_446, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_446 : ∀ b ∈ bds_446, canon b.1 g_446 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_446, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_446 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_446 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_446 : dagCheckRootsF m_446 g_446 bds_446 (dagRefF 0 (dagTraceF m_446 s_446 4 f_446) l_446 0) s_446 4 = true := by decide +kernel
theorem nc_446 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_446 g_446 bds_446 0 (dagTraceF m_446 s_446 4 f_446) l_446) k = true := by omega
theorem lb_446 : LowerBin m_446 s_446 g_446 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_446 sub_446 gl_446 rc_446 nc_446
def m_445 : Nat := packedNum_265
def s_445 : List Nat := [packedNum_266, packedNum_267, packedNum_268, packedNum_269]
def g_445 : Nat := packedNum_270
def bds_445 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_445 : KnownBin bds_445 := by intro b hb; simp [bds_445] at hb
theorem sub_445 : ∀ b ∈ bds_445, m_445 &&& b.1 = b.1 := by intro b hb; simp [bds_445] at hb
theorem gl_445 : ∀ b ∈ bds_445, canon b.1 g_445 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_445] at hb
set_option maxRecDepth 10000 in
def f_445 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_445 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_445 : dagCheckRootsF m_445 g_445 bds_445 (dagRefF 1 (dagTraceF m_445 s_445 3 f_445) l_445 0) s_445 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_445_0 : treeBlockF 0 1 (dagCheckNodeF m_445 g_445 bds_445 1 (dagTraceF m_445 s_445 3 f_445) l_445) = true := by decide +kernel
theorem nc_445 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_445 g_445 bds_445 1 (dagTraceF m_445 s_445 3 f_445) l_445) k = true := (fun _ h1 h2 => treeBlockF_at nb_445_0 h1 h2)
theorem lb_445 : LowerBin m_445 s_445 g_445 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_445 sub_445 gl_445 rc_445 nc_445
def m_437 : Nat := packedNum_271
def s_437 : List Nat := [packedNum_253, packedNum_272, packedNum_273, packedNum_274]
def g_437 : Nat := packedNum_275
def bds_437 : List (Nat × List Nat × Nat × Nat) := [(m_321, s_321, 3, g_321)]
theorem kn_437 : KnownBin bds_437 := by
  intro b hb; simp only [bds_437, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_321
theorem sub_437 : ∀ b ∈ bds_437, m_437 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_437, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_437 : ∀ b ∈ bds_437, canon b.1 g_437 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_437, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_437 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_437 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_437 : dagCheckRootsF m_437 g_437 bds_437 (dagRefF 0 (dagTraceF m_437 s_437 3 f_437) l_437 0) s_437 3 = true := by decide +kernel
theorem nc_437 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_437 g_437 bds_437 0 (dagTraceF m_437 s_437 3 f_437) l_437) k = true := by omega
theorem lb_437 : LowerBin m_437 s_437 g_437 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_437 sub_437 gl_437 rc_437 nc_437
def m_442 : Nat := packedNum_276
def s_442 : List Nat := [packedNum_250, packedNum_277, packedNum_263, packedNum_229]
def g_442 : Nat := packedNum_278
def bds_442 : List (Nat × List Nat × Nat × Nat) := [(m_329, s_329, 4, g_329)]
theorem kn_442 : KnownBin bds_442 := by
  intro b hb; simp only [bds_442, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_329
theorem sub_442 : ∀ b ∈ bds_442, m_442 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_442, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_442 : ∀ b ∈ bds_442, canon b.1 g_442 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_442, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_442 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_442 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_442 : dagCheckRootsF m_442 g_442 bds_442 (dagRefF 0 (dagTraceF m_442 s_442 3 f_442) l_442 0) s_442 3 = true := by decide +kernel
theorem nc_442 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_442 g_442 bds_442 0 (dagTraceF m_442 s_442 3 f_442) l_442) k = true := by omega
theorem lb_442 : LowerBin m_442 s_442 g_442 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_442 sub_442 gl_442 rc_442 nc_442
def m_463 : Nat := packedNum_5
def s_463 : List Nat := [packedNum_258, packedNum_279, packedNum_276, packedNum_261, packedNum_227]
def g_463 : Nat := packedNum_280
def bds_463 : List (Nat × List Nat × Nat × Nat) := [(m_434, s_434, 6, g_434), (m_450, s_450, 5, g_450), (m_446, s_446, 5, g_446), (m_441, s_441, 5, g_441), (m_445, s_445, 4, g_445), (m_328, s_328, 4, g_328), (m_437, s_437, 4, g_437), (m_379, s_379, 4, g_379), (m_433, s_433, 5, g_433), (m_442, s_442, 4, g_442), (m_357, s_357, 4, g_357)]
theorem kn_463 : KnownBin bds_463 := by
  intro b hb; simp only [bds_463, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_434
  · exact lb_450
  · exact lb_446
  · exact lb_441
  · exact lb_445
  · exact lb_328
  · exact lb_437
  · exact lb_379
  · exact lb_433
  · exact lb_442
  · exact lb_357
theorem sub_463 : ∀ b ∈ bds_463, m_463 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_463, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_463 : ∀ b ∈ bds_463, canon b.1 g_463 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_463, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_463 : Nat → Nat × Nat := unpackForestF packedNum_281 4 10
set_option maxRecDepth 10000 in
def l_463 : Nat → Nat → Option Nat := unpackLinksF packedNum_282 packedNum_283 9 4 10 5 5
set_option maxHeartbeats 0 in
theorem rc_463 : dagCheckRootsF m_463 g_463 bds_463 (dagRefF 18 (dagTraceF m_463 s_463 7 f_463) l_463 0) s_463 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_463_0 : treeBlockF 0 16 (dagCheckNodeF m_463 g_463 bds_463 18 (dagTraceF m_463 s_463 7 f_463) l_463) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_463_1 : treeBlockF 16 18 (dagCheckNodeF m_463 g_463 bds_463 18 (dagTraceF m_463 s_463 7 f_463) l_463) = true := by decide +kernel
theorem nj_463_1 : ∀ k, 0 ≤ k → k < 18 → (dagCheckNodeF m_463 g_463 bds_463 18 (dagTraceF m_463 s_463 7 f_463) l_463) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_463_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_463_1 h1 h2)
theorem nc_463 : ∀ k, 0 ≤ k → k < 18 → (dagCheckNodeF m_463 g_463 bds_463 18 (dagTraceF m_463 s_463 7 f_463) l_463) k = true := nj_463_1
theorem lb_463 : LowerBin m_463 s_463 g_463 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_463 sub_463 gl_463 rc_463 nc_463
def m_298 : Nat := packedNum_284
def s_298 : List Nat := [packedNum_285, packedNum_286, 0x55000000]
def g_298 : Nat := packedNum_287
def bds_298 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_298 : KnownBin bds_298 := by intro b hb; simp [bds_298] at hb
theorem sub_298 : ∀ b ∈ bds_298, m_298 &&& b.1 = b.1 := by intro b hb; simp [bds_298] at hb
theorem gl_298 : ∀ b ∈ bds_298, canon b.1 g_298 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_298] at hb
set_option maxRecDepth 10000 in
def f_298 : Nat → Nat × Nat := unpackForestF packedNum_288 4 10
set_option maxRecDepth 10000 in
def l_298 : Nat → Nat → Option Nat := unpackLinksF packedNum_289 packedNum_290 9 4 10 5 5
set_option maxHeartbeats 0 in
theorem rc_298 : dagCheckRootsF m_298 g_298 bds_298 (dagRefF 28 (dagTraceF m_298 s_298 4 f_298) l_298 0) s_298 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_298_0 : treeBlockF 0 16 (dagCheckNodeF m_298 g_298 bds_298 28 (dagTraceF m_298 s_298 4 f_298) l_298) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_298_1 : treeBlockF 16 28 (dagCheckNodeF m_298 g_298 bds_298 28 (dagTraceF m_298 s_298 4 f_298) l_298) = true := by decide +kernel
theorem nj_298_1 : ∀ k, 0 ≤ k → k < 28 → (dagCheckNodeF m_298 g_298 bds_298 28 (dagTraceF m_298 s_298 4 f_298) l_298) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_298_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_298_1 h1 h2)
theorem nc_298 : ∀ k, 0 ≤ k → k < 28 → (dagCheckNodeF m_298 g_298 bds_298 28 (dagTraceF m_298 s_298 4 f_298) l_298) k = true := nj_298_1
theorem lb_298 : LowerBin m_298 s_298 g_298 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_298 sub_298 gl_298 rc_298 nc_298
def m_429 : Nat := packedNum_291
def s_429 : List Nat := [packedNum_284, packedNum_292, packedNum_293, 0xff000000]
def g_429 : Nat := packedNum_294
def bds_429 : List (Nat × List Nat × Nat × Nat) := [(m_298, s_298, 5, g_298)]
theorem kn_429 : KnownBin bds_429 := by
  intro b hb; simp only [bds_429, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_298
theorem sub_429 : ∀ b ∈ bds_429, m_429 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_429, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_429 : ∀ b ∈ bds_429, canon b.1 g_429 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_429, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_429 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_429 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_429 : dagCheckRootsF m_429 g_429 bds_429 (dagRefF 0 (dagTraceF m_429 s_429 5 f_429) l_429 0) s_429 5 = true := by decide +kernel
theorem nc_429 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_429 g_429 bds_429 0 (dagTraceF m_429 s_429 5 f_429) l_429) k = true := by omega
theorem lb_429 : LowerBin m_429 s_429 g_429 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_429 sub_429 gl_429 rc_429 nc_429
def m_461 : Nat := packedNum_4
def s_461 : List Nat := [packedNum_295, packedNum_296, packedNum_297, packedNum_298, 0xffff0000]
def g_461 : Nat := packedNum_299
def bds_461 : List (Nat × List Nat × Nat × Nat) := [(m_429, s_429, 6, g_429)]
theorem kn_461 : KnownBin bds_461 := by
  intro b hb; simp only [bds_461, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_429
theorem sub_461 : ∀ b ∈ bds_461, m_461 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_461, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_461 : ∀ b ∈ bds_461, canon b.1 g_461 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_461, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_461 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_461 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_461 : dagCheckRootsF m_461 g_461 bds_461 (dagRefF 0 (dagTraceF m_461 s_461 6 f_461) l_461 0) s_461 6 = true := by decide +kernel
theorem nc_461 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_461 g_461 bds_461 0 (dagTraceF m_461 s_461 6 f_461) l_461) k = true := by omega
theorem lb_461 : LowerBin m_461 s_461 g_461 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_461 sub_461 gl_461 rc_461 nc_461
def m_409 : Nat := packedNum_300
def s_409 : List Nat := [packedNum_301, packedNum_302, packedNum_303, 0xcc00cc00]
def g_409 : Nat := packedNum_304
def bds_409 : List (Nat × List Nat × Nat × Nat) := [(m_252, s_252, 4, g_252)]
theorem kn_409 : KnownBin bds_409 := by
  intro b hb; simp only [bds_409, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_252
theorem sub_409 : ∀ b ∈ bds_409, m_409 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_409, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_409 : ∀ b ∈ bds_409, canon b.1 g_409 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_409, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_409 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_409 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_409 : dagCheckRootsF m_409 g_409 bds_409 (dagRefF 0 (dagTraceF m_409 s_409 4 f_409) l_409 0) s_409 4 = true := by decide +kernel
theorem nc_409 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_409 g_409 bds_409 0 (dagTraceF m_409 s_409 4 f_409) l_409) k = true := by omega
theorem lb_409 : LowerBin m_409 s_409 g_409 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_409 sub_409 gl_409 rc_409 nc_409
def m_394 : Nat := packedNum_305
def s_394 : List Nat := [packedNum_306, packedNum_307, packedNum_308, 0x44444444]
def g_394 : Nat := packedNum_309
def bds_394 : List (Nat × List Nat × Nat × Nat) := [(m_321, s_321, 3, g_321)]
theorem kn_394 : KnownBin bds_394 := by
  intro b hb; simp only [bds_394, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_321
theorem sub_394 : ∀ b ∈ bds_394, m_394 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_394, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_394 : ∀ b ∈ bds_394, canon b.1 g_394 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_394, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_394 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_394 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_394 : dagCheckRootsF m_394 g_394 bds_394 (dagRefF 0 (dagTraceF m_394 s_394 3 f_394) l_394 0) s_394 3 = true := by decide +kernel
theorem nc_394 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_394 g_394 bds_394 0 (dagTraceF m_394 s_394 3 f_394) l_394) k = true := by omega
theorem lb_394 : LowerBin m_394 s_394 g_394 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_394 sub_394 gl_394 rc_394 nc_394
def m_411 : Nat := packedNum_310
def s_411 : List Nat := [packedNum_307, packedNum_311, packedNum_312, 0xcc00cc]
def g_411 : Nat := packedNum_313
def bds_411 : List (Nat × List Nat × Nat × Nat) := [(m_272, s_272, 3, g_272)]
theorem kn_411 : KnownBin bds_411 := by
  intro b hb; simp only [bds_411, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_272
theorem sub_411 : ∀ b ∈ bds_411, m_411 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_411, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_411 : ∀ b ∈ bds_411, canon b.1 g_411 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_411, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_411 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_411 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_411 : dagCheckRootsF m_411 g_411 bds_411 (dagRefF 0 (dagTraceF m_411 s_411 3 f_411) l_411 0) s_411 3 = true := by decide +kernel
theorem nc_411 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_411 g_411 bds_411 0 (dagTraceF m_411 s_411 3 f_411) l_411) k = true := by omega
theorem lb_411 : LowerBin m_411 s_411 g_411 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_411 sub_411 gl_411 rc_411 nc_411
def m_455 : Nat := packedNum_1
def s_455 : List Nat := [packedNum_305, packedNum_314, packedNum_310, packedNum_315, 0xcccccccc]
def g_455 : Nat := packedNum_316
def bds_455 : List (Nat × List Nat × Nat × Nat) := [(m_409, s_409, 5, g_409), (m_393, s_393, 5, g_393), (m_272, s_272, 3, g_272), (m_321, s_321, 3, g_321), (m_394, s_394, 4, g_394), (m_411, s_411, 4, g_411), (m_437, s_437, 4, g_437), (m_401, s_401, 4, g_401)]
theorem kn_455 : KnownBin bds_455 := by
  intro b hb; simp only [bds_455, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_409
  · exact lb_393
  · exact lb_272
  · exact lb_321
  · exact lb_394
  · exact lb_411
  · exact lb_437
  · exact lb_401
theorem sub_455 : ∀ b ∈ bds_455, m_455 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_455, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_455 : ∀ b ∈ bds_455, canon b.1 g_455 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_455, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_455 : Nat → Nat × Nat := unpackForestF packedNum_317 4 10
set_option maxRecDepth 10000 in
def l_455 : Nat → Nat → Option Nat := unpackLinksF packedNum_318 packedNum_319 9 4 10 5 5
set_option maxHeartbeats 0 in
theorem rc_455 : dagCheckRootsF m_455 g_455 bds_455 (dagRefF 17 (dagTraceF m_455 s_455 6 f_455) l_455 0) s_455 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_455_0 : treeBlockF 0 16 (dagCheckNodeF m_455 g_455 bds_455 17 (dagTraceF m_455 s_455 6 f_455) l_455) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_455_1 : treeBlockF 16 17 (dagCheckNodeF m_455 g_455 bds_455 17 (dagTraceF m_455 s_455 6 f_455) l_455) = true := by decide +kernel
theorem nj_455_1 : ∀ k, 0 ≤ k → k < 17 → (dagCheckNodeF m_455 g_455 bds_455 17 (dagTraceF m_455 s_455 6 f_455) l_455) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_455_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_455_1 h1 h2)
theorem nc_455 : ∀ k, 0 ≤ k → k < 17 → (dagCheckNodeF m_455 g_455 bds_455 17 (dagTraceF m_455 s_455 6 f_455) l_455) k = true := nj_455_1
theorem lb_455 : LowerBin m_455 s_455 g_455 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_455 sub_455 gl_455 rc_455 nc_455
def m_406 : Nat := packedNum_192
def s_406 : List Nat := [packedNum_320, packedNum_321, packedNum_205, 0x55005500]
def g_406 : Nat := packedNum_322
def bds_406 : List (Nat × List Nat × Nat × Nat) := [(m_298, s_298, 5, g_298)]
theorem kn_406 : KnownBin bds_406 := by
  intro b hb; simp only [bds_406, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_298
theorem sub_406 : ∀ b ∈ bds_406, m_406 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_406, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_406 : ∀ b ∈ bds_406, canon b.1 g_406 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_406, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_406 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_406 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_406 : dagCheckRootsF m_406 g_406 bds_406 (dagRefF 0 (dagTraceF m_406 s_406 5 f_406) l_406 0) s_406 5 = true := by decide +kernel
theorem nc_406 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_406 g_406 bds_406 0 (dagTraceF m_406 s_406 5 f_406) l_406) k = true := by omega
theorem lb_406 : LowerBin m_406 s_406 g_406 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_406 sub_406 gl_406 rc_406 nc_406
def m_418 : Nat := packedNum_295
def s_418 : List Nat := [packedNum_323, packedNum_324, packedNum_325, 0x55550000]
def g_418 : Nat := packedNum_326
def bds_418 : List (Nat × List Nat × Nat × Nat) := [(m_298, s_298, 5, g_298)]
theorem kn_418 : KnownBin bds_418 := by
  intro b hb; simp only [bds_418, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_298
theorem sub_418 : ∀ b ∈ bds_418, m_418 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_418, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_418 : ∀ b ∈ bds_418, canon b.1 g_418 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_418, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_418 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_418 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_418 : dagCheckRootsF m_418 g_418 bds_418 (dagRefF 0 (dagTraceF m_418 s_418 5 f_418) l_418 0) s_418 5 = true := by decide +kernel
theorem nc_418 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_418 g_418 bds_418 0 (dagTraceF m_418 s_418 5 f_418) l_418) k = true := by omega
theorem lb_418 : LowerBin m_418 s_418 g_418 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_418 sub_418 gl_418 rc_418 nc_418
def m_263 : Nat := packedNum_321
def s_263 : List Nat := [packedNum_327, packedNum_202, 0x5000500]
def g_263 : Nat := packedNum_328
def bds_263 : List (Nat × List Nat × Nat × Nat) := [(m_119, s_119, 3, g_119)]
theorem kn_263 : KnownBin bds_263 := by
  intro b hb; simp only [bds_263, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_119
theorem sub_263 : ∀ b ∈ bds_263, m_263 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_263, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_263 : ∀ b ∈ bds_263, canon b.1 g_263 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_263, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_263 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_263 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_263 : dagCheckRootsF m_263 g_263 bds_263 (dagRefF 0 (dagTraceF m_263 s_263 3 f_263) l_263 0) s_263 3 = true := by decide +kernel
theorem nc_263 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_263 g_263 bds_263 0 (dagTraceF m_263 s_263 3 f_263) l_263) k = true := by omega
theorem lb_263 : LowerBin m_263 s_263 g_263 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_263 sub_263 gl_263 rc_263 nc_263
def m_400 : Nat := packedNum_329
def s_400 : List Nat := [packedNum_330, packedNum_331, packedNum_214, 0x5050505]
def g_400 : Nat := packedNum_332
def bds_400 : List (Nat × List Nat × Nat × Nat) := [(m_329, s_329, 4, g_329), (m_289, s_289, 4, g_289), (m_263, s_263, 4, g_263)]
theorem kn_400 : KnownBin bds_400 := by
  intro b hb; simp only [bds_400, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_329
  · exact lb_289
  · exact lb_263
theorem sub_400 : ∀ b ∈ bds_400, m_400 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_400, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_400 : ∀ b ∈ bds_400, canon b.1 g_400 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_400, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_400 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_400 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_400 : dagCheckRootsF m_400 g_400 bds_400 (dagRefF 1 (dagTraceF m_400 s_400 5 f_400) l_400 0) s_400 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_400_0 : treeBlockF 0 1 (dagCheckNodeF m_400 g_400 bds_400 1 (dagTraceF m_400 s_400 5 f_400) l_400) = true := by decide +kernel
theorem nc_400 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_400 g_400 bds_400 1 (dagTraceF m_400 s_400 5 f_400) l_400) k = true := (fun _ h1 h2 => treeBlockF_at nb_400_0 h1 h2)
theorem lb_400 : LowerBin m_400 s_400 g_400 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_400 sub_400 gl_400 rc_400 nc_400
def m_408 : Nat := packedNum_240
def s_408 : List Nat := [packedNum_333, packedNum_331, packedNum_225, 0x550055]
def g_408 : Nat := packedNum_334
def bds_408 : List (Nat × List Nat × Nat × Nat) := [(m_265, s_265, 4, g_265)]
theorem kn_408 : KnownBin bds_408 := by
  intro b hb; simp only [bds_408, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_265
theorem sub_408 : ∀ b ∈ bds_408, m_408 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_408, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_408 : ∀ b ∈ bds_408, canon b.1 g_408 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_408, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_408 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_408 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_408 : dagCheckRootsF m_408 g_408 bds_408 (dagRefF 0 (dagTraceF m_408 s_408 4 f_408) l_408 0) s_408 4 = true := by decide +kernel
theorem nc_408 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_408 g_408 bds_408 0 (dagTraceF m_408 s_408 4 f_408) l_408) k = true := by omega
theorem lb_408 : LowerBin m_408 s_408 g_408 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_408 sub_408 gl_408 rc_408 nc_408
def m_396 : Nat := packedNum_197
def s_396 : List Nat := [packedNum_330, packedNum_333, packedNum_224, 0x11111111]
def g_396 : Nat := packedNum_335
def bds_396 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_396 : KnownBin bds_396 := by intro b hb; simp [bds_396] at hb
theorem sub_396 : ∀ b ∈ bds_396, m_396 &&& b.1 = b.1 := by intro b hb; simp [bds_396] at hb
theorem gl_396 : ∀ b ∈ bds_396, canon b.1 g_396 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_396] at hb
set_option maxRecDepth 10000 in
def f_396 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_396 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_396 : dagCheckRootsF m_396 g_396 bds_396 (dagRefF 1 (dagTraceF m_396 s_396 3 f_396) l_396 0) s_396 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_396_0 : treeBlockF 0 1 (dagCheckNodeF m_396 g_396 bds_396 1 (dagTraceF m_396 s_396 3 f_396) l_396) = true := by decide +kernel
theorem nc_396 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_396 g_396 bds_396 1 (dagTraceF m_396 s_396 3 f_396) l_396) k = true := (fun _ h1 h2 => treeBlockF_at nb_396_0 h1 h2)
theorem lb_396 : LowerBin m_396 s_396 g_396 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_396 sub_396 gl_396 rc_396 nc_396
def m_454 : Nat := packedNum_6
def s_454 : List Nat := [packedNum_197, packedNum_329, packedNum_240, packedNum_223, 0x55555555]
def g_454 : Nat := packedNum_336
def bds_454 : List (Nat × List Nat × Nat × Nat) := [(m_406, s_406, 6, g_406), (m_434, s_434, 6, g_434), (m_418, s_418, 6, g_418), (m_420, s_420, 6, g_420), (m_400, s_400, 6, g_400), (m_398, s_398, 6, g_398), (m_408, s_408, 5, g_408), (m_343, s_343, 4, g_343), (m_394, s_394, 4, g_394), (m_298, s_298, 5, g_298), (m_396, s_396, 4, g_396)]
theorem kn_454 : KnownBin bds_454 := by
  intro b hb; simp only [bds_454, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_406
  · exact lb_434
  · exact lb_418
  · exact lb_420
  · exact lb_400
  · exact lb_398
  · exact lb_408
  · exact lb_343
  · exact lb_394
  · exact lb_298
  · exact lb_396
theorem sub_454 : ∀ b ∈ bds_454, m_454 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_454, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_454 : ∀ b ∈ bds_454, canon b.1 g_454 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_454, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_454 : Nat → Nat × Nat := unpackForestF packedNum_337 3 10
set_option maxRecDepth 10000 in
def l_454 : Nat → Nat → Option Nat := unpackLinksF packedNum_338 packedNum_339 8 3 10 4 4
set_option maxHeartbeats 0 in
theorem rc_454 : dagCheckRootsF m_454 g_454 bds_454 (dagRefF 14 (dagTraceF m_454 s_454 8 f_454) l_454 0) s_454 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_454_0 : treeBlockF 0 14 (dagCheckNodeF m_454 g_454 bds_454 14 (dagTraceF m_454 s_454 8 f_454) l_454) = true := by decide +kernel
theorem nc_454 : ∀ k, 0 ≤ k → k < 14 → (dagCheckNodeF m_454 g_454 bds_454 14 (dagTraceF m_454 s_454 8 f_454) l_454) k = true := (fun _ h1 h2 => treeBlockF_at nb_454_0 h1 h2)
theorem lb_454 : LowerBin m_454 s_454 g_454 9 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_454 sub_454 gl_454 rc_454 nc_454
def m_464 : Nat := 0xffffffff
def s_464 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_464 : Nat := 0x333a3b3
def bds_464 : List (Nat × List Nat × Nat × Nat) := [(m_452, s_452, 4, g_452)]
theorem kn_464 : KnownBin bds_464 := by
  intro b hb; simp only [bds_464, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_452
theorem sub_464 : ∀ b ∈ bds_464, m_464 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_464, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_464 : ∀ b ∈ bds_464, canon b.1 g_464 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_464, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_464 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_464 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_464 : dagCheckRootsF m_464 g_464 bds_464 (dagRefF 0 (dagTraceF m_464 s_464 4 f_464) l_464 0) s_464 4 = true := by decide +kernel
theorem nc_464 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_464 g_464 bds_464 0 (dagTraceF m_464 s_464 4 f_464) l_464) k = true := by omega
theorem lb_464 : LowerBin m_464 s_464 g_464 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_464 sub_464 gl_464 rc_464 nc_464
def m_458 : Nat := packedNum_8
def s_458 : List Nat := [packedNum_329, packedNum_198, packedNum_241, packedNum_232, 0xf0f0f0f]
def g_458 : Nat := packedNum_340
def bds_458 : List (Nat × List Nat × Nat × Nat) := [(m_400, s_400, 6, g_400)]
theorem kn_458 : KnownBin bds_458 := by
  intro b hb; simp only [bds_458, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_400
theorem sub_458 : ∀ b ∈ bds_458, m_458 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_458, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_458 : ∀ b ∈ bds_458, canon b.1 g_458 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_458, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_458 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_458 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_458 : dagCheckRootsF m_458 g_458 bds_458 (dagRefF 0 (dagTraceF m_458 s_458 5 f_458) l_458 0) s_458 5 = true := by decide +kernel
theorem nc_458 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_458 g_458 bds_458 0 (dagTraceF m_458 s_458 5 f_458) l_458) k = true := by omega
theorem lb_458 : LowerBin m_458 s_458 g_458 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_458 sub_458 gl_458 rc_458 nc_458
def m_306 : Nat := packedNum_292
def s_306 : List Nat := [packedNum_285, packedNum_341, 0x33000000]
def g_306 : Nat := packedNum_342
def bds_306 : List (Nat × List Nat × Nat × Nat) := [(m_98, s_98, 3, g_98)]
theorem kn_306 : KnownBin bds_306 := by
  intro b hb; simp only [bds_306, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_98
theorem sub_306 : ∀ b ∈ bds_306, m_306 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_306, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_306 : ∀ b ∈ bds_306, canon b.1 g_306 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_306, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_306 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_306 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_306 : dagCheckRootsF m_306 g_306 bds_306 (dagRefF 0 (dagTraceF m_306 s_306 3 f_306) l_306 0) s_306 3 = true := by decide +kernel
theorem nc_306 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_306 g_306 bds_306 0 (dagTraceF m_306 s_306 3 f_306) l_306) k = true := by omega
theorem lb_306 : LowerBin m_306 s_306 g_306 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_306 sub_306 gl_306 rc_306 nc_306
def m_422 : Nat := packedNum_296
def s_422 : List Nat := [packedNum_323, packedNum_343, packedNum_344, 0x33330000]
def g_422 : Nat := packedNum_345
def bds_422 : List (Nat × List Nat × Nat × Nat) := [(m_306, s_306, 4, g_306)]
theorem kn_422 : KnownBin bds_422 := by
  intro b hb; simp only [bds_422, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_306
theorem sub_422 : ∀ b ∈ bds_422, m_422 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_422, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_422 : ∀ b ∈ bds_422, canon b.1 g_422 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_422, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_422 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_422 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_422 : dagCheckRootsF m_422 g_422 bds_422 (dagRefF 0 (dagTraceF m_422 s_422 4 f_422) l_422 0) s_422 4 = true := by decide +kernel
theorem nc_422 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_422 g_422 bds_422 0 (dagTraceF m_422 s_422 4 f_422) l_422) k = true := by omega
theorem lb_422 : LowerBin m_422 s_422 g_422 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_422 sub_422 gl_422 rc_422 nc_422
def m_430 : Nat := packedNum_298
def s_430 : List Nat := [packedNum_325, packedNum_344, packedNum_346, 0xff0000]
def g_430 : Nat := packedNum_347
def bds_430 : List (Nat × List Nat × Nat × Nat) := [(m_314, s_314, 4, g_314)]
theorem kn_430 : KnownBin bds_430 := by
  intro b hb; simp only [bds_430, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_314
theorem sub_430 : ∀ b ∈ bds_430, m_430 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_430, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_430 : ∀ b ∈ bds_430, canon b.1 g_430 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_430, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_430 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_430 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_430 : dagCheckRootsF m_430 g_430 bds_430 (dagRefF 0 (dagTraceF m_430 s_430 4 f_430) l_430 0) s_430 4 = true := by decide +kernel
theorem nc_430 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_430 g_430 bds_430 0 (dagTraceF m_430 s_430 4 f_430) l_430) k = true := by omega
theorem lb_430 : LowerBin m_430 s_430 g_430 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_430 sub_430 gl_430 rc_430 nc_430
def m_447 : Nat := 0xff00ff00
def s_447 : List Nat := [0x55005500, 0x33003300, 0xf000f00, 0xff00]
def g_447 : Nat := 0x300a300
def bds_447 : List (Nat × List Nat × Nat × Nat) := [(m_391, s_391, 3, g_391)]
theorem kn_447 : KnownBin bds_447 := by
  intro b hb; simp only [bds_447, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_391
theorem sub_447 : ∀ b ∈ bds_447, m_447 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_447, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_447 : ∀ b ∈ bds_447, canon b.1 g_447 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_447, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_447 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_447 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_447 : dagCheckRootsF m_447 g_447 bds_447 (dagRefF 0 (dagTraceF m_447 s_447 3 f_447) l_447 0) s_447 3 = true := by decide +kernel
theorem nc_447 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_447 g_447 bds_447 0 (dagTraceF m_447 s_447 3 f_447) l_447) k = true := by omega
theorem lb_447 : LowerBin m_447 s_447 g_447 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_447 sub_447 gl_447 rc_447 nc_447
def m_410 : Nat := packedNum_193
def s_410 : List Nat := [packedNum_320, packedNum_348, packedNum_211, 0x33003300]
def g_410 : Nat := packedNum_349
def bds_410 : List (Nat × List Nat × Nat × Nat) := [(m_306, s_306, 4, g_306)]
theorem kn_410 : KnownBin bds_410 := by
  intro b hb; simp only [bds_410, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_306
theorem sub_410 : ∀ b ∈ bds_410, m_410 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_410, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_410 : ∀ b ∈ bds_410, canon b.1 g_410 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_410, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_410 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_410 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_410 : dagCheckRootsF m_410 g_410 bds_410 (dagRefF 0 (dagTraceF m_410 s_410 4 f_410) l_410 0) s_410 4 = true := by decide +kernel
theorem nc_410 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_410 g_410 bds_410 0 (dagTraceF m_410 s_410 4 f_410) l_410) k = true := by omega
theorem lb_410 : LowerBin m_410 s_410 g_410 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_410 sub_410 gl_410 rc_410 nc_410
def m_465 : Nat := packedNum_350
def s_465 : List Nat := [packedNum_6, packedNum_7, packedNum_8, packedNum_9, packedNum_10, 0xffffffff]
def g_465 : Nat := packedNum_351
def bds_465 : List (Nat × List Nat × Nat × Nat) := [(m_453, s_453, 10, g_453), (m_457, s_457, 9, g_457), (m_459, s_459, 9, g_459), (m_456, s_456, 8, g_456), (m_462, s_462, 8, g_462), (m_460, s_460, 8, g_460), (m_463, s_463, 8, g_463), (m_461, s_461, 7, g_461), (m_455, s_455, 7, g_455), (m_415, s_415, 7, g_415), (m_454, s_454, 9, g_454), (m_464, s_464, 5, g_464), (m_458, s_458, 6, g_458), (m_400, s_400, 6, g_400), (m_429, s_429, 6, g_429), (m_427, s_427, 5, g_427), (m_441, s_441, 5, g_441), (m_450, s_450, 5, g_450), (m_422, s_422, 5, g_422), (m_418, s_418, 6, g_418), (m_446, s_446, 5, g_446), (m_402, s_402, 5, g_402), (m_452, s_452, 4, g_452), (m_425, s_425, 5, g_425), (m_430, s_430, 5, g_430), (m_428, s_428, 4, g_428), (m_431, s_431, 6, g_431), (m_437, s_437, 4, g_437), (m_401, s_401, 4, g_401), (m_420, s_420, 6, g_420), (m_447, s_447, 4, g_447), (m_409, s_409, 5, g_409), (m_442, s_442, 4, g_442), (m_410, s_410, 5, g_410)]
theorem kn_465 : KnownBin bds_465 := by
  intro b hb; simp only [bds_465, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_453
  · exact lb_457
  · exact lb_459
  · exact lb_456
  · exact lb_462
  · exact lb_460
  · exact lb_463
  · exact lb_461
  · exact lb_455
  · exact lb_415
  · exact lb_454
  · exact lb_464
  · exact lb_458
  · exact lb_400
  · exact lb_429
  · exact lb_427
  · exact lb_441
  · exact lb_450
  · exact lb_422
  · exact lb_418
  · exact lb_446
  · exact lb_402
  · exact lb_452
  · exact lb_425
  · exact lb_430
  · exact lb_428
  · exact lb_431
  · exact lb_437
  · exact lb_401
  · exact lb_420
  · exact lb_447
  · exact lb_409
  · exact lb_442
  · exact lb_410
theorem sub_465 : ∀ b ∈ bds_465, m_465 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_465, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_465 : ∀ b ∈ bds_465, canon b.1 g_465 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_465, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_465 : Nat → Nat × Nat := unpackForestF packedNum_358 10 11
set_option maxRecDepth 10000 in
def l_465 : Nat → Nat → Option Nat := unpackLinksF packedNum_364 packedNum_375 15 5 11 10 6
set_option maxHeartbeats 0 in
theorem rc_465 : dagCheckRootsF m_465 g_465 bds_465 (dagRefF 579 (dagTraceF m_465 s_465 11 f_465) l_465 0) s_465 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_465_0 : treeBlockF 0 16 (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_465_1 : treeBlockF 16 32 (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_465_2 : treeBlockF 32 48 (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_465_3 : treeBlockF 48 64 (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_465_4 : treeBlockF 64 80 (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_465_5 : treeBlockF 80 96 (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_465_6 : treeBlockF 96 112 (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_465_7 : treeBlockF 112 128 (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_465_8 : treeBlockF 128 144 (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_465_9 : treeBlockF 144 160 (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_465_10 : treeBlockF 160 176 (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_465_11 : treeBlockF 176 192 (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_465_12 : treeBlockF 192 208 (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_465_13 : treeBlockF 208 224 (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_465_14 : treeBlockF 224 240 (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_465_15 : treeBlockF 240 256 (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_465_16 : treeBlockF 256 272 (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_465_17 : treeBlockF 272 288 (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_465_18 : treeBlockF 288 304 (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_465_19 : treeBlockF 304 320 (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_465_20 : treeBlockF 320 336 (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_465_21 : treeBlockF 336 352 (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_465_22 : treeBlockF 352 368 (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_465_23 : treeBlockF 368 384 (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_465_24 : treeBlockF 384 400 (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_465_25 : treeBlockF 400 416 (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_465_26 : treeBlockF 416 432 (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_465_27 : treeBlockF 432 448 (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_465_28 : treeBlockF 448 464 (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_465_29 : treeBlockF 464 480 (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_465_30 : treeBlockF 480 496 (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_465_31 : treeBlockF 496 512 (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_465_32 : treeBlockF 512 528 (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_465_33 : treeBlockF 528 544 (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_465_34 : treeBlockF 544 560 (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_465_35 : treeBlockF 560 576 (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_465_36 : treeBlockF 576 579 (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) = true := by decide +kernel
theorem nj_465_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_465_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_465_1 h1 h2)
theorem nj_465_2 : ∀ k, 0 ≤ k → k < 48 → (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) k = true := block_join nj_465_1 (fun _ h1 h2 => treeBlockF_at nb_465_2 h1 h2)
theorem nj_465_3 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) k = true := block_join nj_465_2 (fun _ h1 h2 => treeBlockF_at nb_465_3 h1 h2)
theorem nj_465_4 : ∀ k, 0 ≤ k → k < 80 → (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) k = true := block_join nj_465_3 (fun _ h1 h2 => treeBlockF_at nb_465_4 h1 h2)
theorem nj_465_5 : ∀ k, 0 ≤ k → k < 96 → (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) k = true := block_join nj_465_4 (fun _ h1 h2 => treeBlockF_at nb_465_5 h1 h2)
theorem nj_465_6 : ∀ k, 0 ≤ k → k < 112 → (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) k = true := block_join nj_465_5 (fun _ h1 h2 => treeBlockF_at nb_465_6 h1 h2)
theorem nj_465_7 : ∀ k, 0 ≤ k → k < 128 → (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) k = true := block_join nj_465_6 (fun _ h1 h2 => treeBlockF_at nb_465_7 h1 h2)
theorem nj_465_8 : ∀ k, 0 ≤ k → k < 144 → (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) k = true := block_join nj_465_7 (fun _ h1 h2 => treeBlockF_at nb_465_8 h1 h2)
theorem nj_465_9 : ∀ k, 0 ≤ k → k < 160 → (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) k = true := block_join nj_465_8 (fun _ h1 h2 => treeBlockF_at nb_465_9 h1 h2)
theorem nj_465_10 : ∀ k, 0 ≤ k → k < 176 → (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) k = true := block_join nj_465_9 (fun _ h1 h2 => treeBlockF_at nb_465_10 h1 h2)
theorem nj_465_11 : ∀ k, 0 ≤ k → k < 192 → (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) k = true := block_join nj_465_10 (fun _ h1 h2 => treeBlockF_at nb_465_11 h1 h2)
theorem nj_465_12 : ∀ k, 0 ≤ k → k < 208 → (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) k = true := block_join nj_465_11 (fun _ h1 h2 => treeBlockF_at nb_465_12 h1 h2)
theorem nj_465_13 : ∀ k, 0 ≤ k → k < 224 → (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) k = true := block_join nj_465_12 (fun _ h1 h2 => treeBlockF_at nb_465_13 h1 h2)
theorem nj_465_14 : ∀ k, 0 ≤ k → k < 240 → (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) k = true := block_join nj_465_13 (fun _ h1 h2 => treeBlockF_at nb_465_14 h1 h2)
theorem nj_465_15 : ∀ k, 0 ≤ k → k < 256 → (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) k = true := block_join nj_465_14 (fun _ h1 h2 => treeBlockF_at nb_465_15 h1 h2)
theorem nj_465_16 : ∀ k, 0 ≤ k → k < 272 → (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) k = true := block_join nj_465_15 (fun _ h1 h2 => treeBlockF_at nb_465_16 h1 h2)
theorem nj_465_17 : ∀ k, 0 ≤ k → k < 288 → (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) k = true := block_join nj_465_16 (fun _ h1 h2 => treeBlockF_at nb_465_17 h1 h2)
theorem nj_465_18 : ∀ k, 0 ≤ k → k < 304 → (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) k = true := block_join nj_465_17 (fun _ h1 h2 => treeBlockF_at nb_465_18 h1 h2)
theorem nj_465_19 : ∀ k, 0 ≤ k → k < 320 → (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) k = true := block_join nj_465_18 (fun _ h1 h2 => treeBlockF_at nb_465_19 h1 h2)
theorem nj_465_20 : ∀ k, 0 ≤ k → k < 336 → (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) k = true := block_join nj_465_19 (fun _ h1 h2 => treeBlockF_at nb_465_20 h1 h2)
theorem nj_465_21 : ∀ k, 0 ≤ k → k < 352 → (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) k = true := block_join nj_465_20 (fun _ h1 h2 => treeBlockF_at nb_465_21 h1 h2)
theorem nj_465_22 : ∀ k, 0 ≤ k → k < 368 → (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) k = true := block_join nj_465_21 (fun _ h1 h2 => treeBlockF_at nb_465_22 h1 h2)
theorem nj_465_23 : ∀ k, 0 ≤ k → k < 384 → (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) k = true := block_join nj_465_22 (fun _ h1 h2 => treeBlockF_at nb_465_23 h1 h2)
theorem nj_465_24 : ∀ k, 0 ≤ k → k < 400 → (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) k = true := block_join nj_465_23 (fun _ h1 h2 => treeBlockF_at nb_465_24 h1 h2)
theorem nj_465_25 : ∀ k, 0 ≤ k → k < 416 → (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) k = true := block_join nj_465_24 (fun _ h1 h2 => treeBlockF_at nb_465_25 h1 h2)
theorem nj_465_26 : ∀ k, 0 ≤ k → k < 432 → (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) k = true := block_join nj_465_25 (fun _ h1 h2 => treeBlockF_at nb_465_26 h1 h2)
theorem nj_465_27 : ∀ k, 0 ≤ k → k < 448 → (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) k = true := block_join nj_465_26 (fun _ h1 h2 => treeBlockF_at nb_465_27 h1 h2)
theorem nj_465_28 : ∀ k, 0 ≤ k → k < 464 → (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) k = true := block_join nj_465_27 (fun _ h1 h2 => treeBlockF_at nb_465_28 h1 h2)
theorem nj_465_29 : ∀ k, 0 ≤ k → k < 480 → (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) k = true := block_join nj_465_28 (fun _ h1 h2 => treeBlockF_at nb_465_29 h1 h2)
theorem nj_465_30 : ∀ k, 0 ≤ k → k < 496 → (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) k = true := block_join nj_465_29 (fun _ h1 h2 => treeBlockF_at nb_465_30 h1 h2)
theorem nj_465_31 : ∀ k, 0 ≤ k → k < 512 → (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) k = true := block_join nj_465_30 (fun _ h1 h2 => treeBlockF_at nb_465_31 h1 h2)
theorem nj_465_32 : ∀ k, 0 ≤ k → k < 528 → (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) k = true := block_join nj_465_31 (fun _ h1 h2 => treeBlockF_at nb_465_32 h1 h2)
theorem nj_465_33 : ∀ k, 0 ≤ k → k < 544 → (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) k = true := block_join nj_465_32 (fun _ h1 h2 => treeBlockF_at nb_465_33 h1 h2)
theorem nj_465_34 : ∀ k, 0 ≤ k → k < 560 → (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) k = true := block_join nj_465_33 (fun _ h1 h2 => treeBlockF_at nb_465_34 h1 h2)
theorem nj_465_35 : ∀ k, 0 ≤ k → k < 576 → (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) k = true := block_join nj_465_34 (fun _ h1 h2 => treeBlockF_at nb_465_35 h1 h2)
theorem nj_465_36 : ∀ k, 0 ≤ k → k < 579 → (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) k = true := block_join nj_465_35 (fun _ h1 h2 => treeBlockF_at nb_465_36 h1 h2)
theorem nc_465 : ∀ k, 0 ≤ k → k < 579 → (dagCheckNodeF m_465 g_465 bds_465 579 (dagTraceF m_465 s_465 11 f_465) l_465) k = true := nj_465_36
theorem lb_465 : LowerBin m_465 s_465 g_465 12 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_465 sub_465 gl_465 rc_465 nc_465

theorem root_lb : LowerBin fullMask rootStock (canon fullMask targetTable) 12 := by
  exact lb_465

def wg : List Gate := [⟨.or, [4, 3]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [2, 0]⟩, ⟨.or, [1, 9]⟩, ⟨.not, [13]⟩, ⟨.not, [4]⟩, ⟨.or, [15, 10]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [18, 14]⟩]
def witness : Circuit := ⟨wg, 19⟩
theorem witness_fan : FanInTwo witness := by simp [FanInTwo, witness, wg]
set_option maxHeartbeats 0 in
theorem witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = targetTable.testBit (tableIndex x) := by decide +kernel
end PEqualNP.Outside.V_meta_128117__k14

theorem PEqualNP.Outside.V_meta_128117__k14 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16204211712876061619 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16204211712876061619 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t) := by
  constructor
  · exact ⟨PEqualNP.Outside.V_meta_128117__k14.witness, PEqualNP.Outside.V_meta_128117__k14.witness_fan, by decide +kernel, PEqualNP.Outside.V_meta_128117__k14.witness_eval⟩
  · exact PEqualNP.Outside.V_meta_128117__k14.size_from_lowerBin_two_not PEqualNP.Outside.V_meta_128117__k14.targetTable 12 PEqualNP.Outside.V_meta_128117__k14.root_lb (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
