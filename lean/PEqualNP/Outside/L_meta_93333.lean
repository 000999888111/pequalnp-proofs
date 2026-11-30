import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_93333

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def fullMask : Nat := 0xffffffffffffffff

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

def rawVars : List Nat :=
  [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]

def rootStock : List Nat :=
  [0x5555555555555555, 0x3333333333333333, 0x0f0f0f0f0f0f0f0f,
   0x00ff00ff00ff00ff, 0x0000ffff0000ffff, 0x00000000ffffffff]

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

theorem rawVars_ofFn (x : Fin 6 → Bool) :
    List.ofFn x = rawVars.map (evalBit (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0)) := by
  have hx : ∀ (b0 b1 b2 b3 b4 b5 : Bool),
      [b0, b1, b2, b3, b4, b5] =
      rawVars.map (evalBit ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
        (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0))) := by
    decide +kernel
  have hsum : (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) =
      (if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0) +
      (if x 3 then 8 else 0) + (if x 4 then 16 else 0) + (if x 5 then 32 else 0) := by
    simp [Fin.sum_univ_six]
  rw [hsum, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  exact hx (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

theorem sum_bits_6 (n : Nat) (hn : n < 64) :
    (∑ i : Fin 6, if n.testBit i.val then 2 ^ (i : Nat) else 0) = n := by
  simp only [Fin.sum_univ_six, Fin.val_zero, Fin.val_one, Fin.val_two]
  change (if n.testBit 0 then 1 else 0) + (if n.testBit 1 then 2 else 0) +
    (if n.testBit 2 then 4 else 0) + (if n.testBit 3 then 8 else 0) +
    (if n.testBit 4 then 16 else 0) + (if n.testBit 5 then 32 else 0) = n
  revert n; decide +kernel

theorem table2_from_lowerBin (target m : Nat)
    (hlow : LowerBin fullMask rootStock (canon fullMask target) (m - 1))
    (wg : List Gate) (wout : Nat) (hsz : wg.length = m)
    (hmono : Monotone2 ⟨wg, wout⟩)
    (heval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, wout⟩ (List.ofFn x) =
      Nat.testBit target (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0)) :
    ∀ s : Nat, HasCircuitSize 6 (fun x : Fin 6 → Bool =>
      Nat.testBit target (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0)) s →
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool,
      C.eval (List.ofFn x) = Nat.testBit target (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) := by
  intro s ⟨C, hfan, hsize, hC⟩
  by_cases hasNot : ∃ g ∈ C.gates, g.op = GateOp.not
  · obtain ⟨g, hgm, hgop⟩ := hasNot
    have hshort : binaryCost C.gates < C.gates.length :=
      (List.length_filter_lt_length_iff_exists (p := isBinary)).mpr ⟨g, hgm, by simp [isBinary, hgop]⟩
    have hleg : ∀ g ∈ C.gates, legal g := by
      intro g hg
      obtain ⟨hop, hlen⟩ := hfan g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
      exact ⟨hop, hlen⟩
    obtain ⟨vs, hvlen, hvbd, hvhit⟩ := compileBin_aux C.gates hleg rawVars rootStock rawVars_avail
    set finalW := C.gates.foldl (fun acc g => acc ++ [actionWord acc g]) rawVars
    have hout_eq : finalW.getD C.output 0 &&& fullMask = target &&& fullMask := by
      apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < 64
      · have hfm := fullMask_bit hk
        simp only [Nat.testBit_and, hfm, Bool.and_true]
        let x : Fin 6 → Bool := fun i => k.testBit i.val
        have hxidx : (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) = k := sum_bits_6 k hk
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
    have hwsz : (⟨wg, wout⟩ : Circuit).size = m := hsz
    exact ⟨⟨wg, wout⟩, hmono, by omega, heval⟩
  · refine ⟨C, ?_, hsize, hC⟩
    intro g hg
    obtain ⟨hop, hlen⟩ := hfan g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop ⊢
    refine ⟨?_, hlen⟩
    rcases hop with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hasNot ⟨g, hg, h⟩).elim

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

theorem knownCloses_of_mem {target : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    {state : Nat × List Nat × List (Nat × Nat × Nat)} {b : Nat × List Nat × Nat × Nat}
    (hmem : b ∈ bounds) (hb : boundCloses target state b = true) :
    knownCloses target bounds state = true := by
  induction bounds with
  | nil => cases hmem
  | cons x xs ih =>
    change (boundCloses target state x || knownCloses target xs state) = true
    rcases List.mem_cons.mp hmem with rfl | htl
    · rw [hb]; rfl
    · rw [ih htl]; cases boundCloses target state x <;> rfl

theorem treeBlock_mono {lo hi : Nat} {f g : Nat → Bool}
    (hf : treeBlock lo hi f = true)
    (himp : ∀ i, lo ≤ i → i < hi → f i = true → g i = true) :
    treeBlock lo hi g = true := by
  unfold treeBlock at hf ⊢
  suffices ∀ steps a b,
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          if Nat.blt x y then
            let m := (x + y) / 2
            if Nat.beq x m then f x else next x m && next m y
          else true) steps) a b = true →
      (∀ i, a ≤ i → i < b → f i = true → g i = true) →
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          if Nat.blt x y then
            let m := (x + y) / 2
            if Nat.beq x m then g x else next x m && next m y
          else true) steps) a b = true from
    this (hi - lo + 1) lo hi hf himp
  intro steps
  induction steps with
  | zero => intro a b _ _; rfl
  | succ s ih =>
    intro a b h hfg
    dsimp only at h ⊢
    cases hlt : Nat.blt a b
    · rfl
    · simp only [hlt, ite_true] at h ⊢
      have hab : a < b := Nat.blt_eq.mp hlt
      cases heq : Nat.beq a ((a + b) / 2)
      · simp only [heq, Bool.false_eq_true, ite_false, Bool.and_eq_true] at h ⊢
        exact ⟨ih a ((a + b) / 2) h.1 (fun i h1 h2 => hfg i h1 (by omega)),
               ih ((a + b) / 2) b h.2 (fun i h1 h2 => hfg i (by omega) h2)⟩
      · simp only [heq, ite_true] at h ⊢
        exact hfg a (Nat.le_refl a) hab h

def nthBound (bounds : List (Nat × List Nat × Nat × Nat)) (i : Nat) :
    Option (Nat × List Nat × Nat × Nat) :=
  (List.rec (motive := fun _ => Nat → Option (Nat × List Nat × Nat × Nat))
    (fun _ => none)
    (fun b _ ih k => Nat.rec (some b) (fun m _ => ih m) k) bounds) i

theorem nthBound_mem {bounds : List (Nat × List Nat × Nat × Nat)} {i : Nat} {b : Nat × List Nat × Nat × Nat}
    (h : nthBound bounds i = some b) : b ∈ bounds := by
  induction bounds generalizing i with
  | nil => simp [nthBound] at h
  | cons x xs ih =>
    cases i with
    | zero => cases h; exact List.mem_cons_self
    | succ m => exact List.mem_cons_of_mem _ (ih h)

def knownClosesTopF (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  match bounds with
  | [] => false
  | b0 :: rest =>
    Bool.rec
      (match rest with
       | [] => false
       | b1 :: rest1 =>
         Bool.rec
           (match rest1 with
            | [] => false
            | b2 :: _ => boundClosesF state b2)
           true (boundClosesF state b1))
      true (boundClosesF state b0)

theorem knownClosesTopF_imp {target : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 target = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    {state : Nat × List Nat × List (Nat × Nat × Nat)}
    (h : knownClosesTopF bounds state = true) :
    knownCloses target bounds state = true := by
  cases bounds with
  | nil => exact Bool.noConfusion h
  | cons b0 rest =>
    unfold knownClosesTopF at h; dsimp only at h
    have h0 := hgoals b0 List.mem_cons_self
    cases hb0 : boundClosesF state b0
    · rw [hb0] at h; dsimp only at h
      cases rest with
      | nil => exact Bool.noConfusion h
      | cons b1 rest1 =>
        dsimp only at h
        have h1 := hgoals b1 (List.mem_cons_of_mem _ List.mem_cons_self)
        cases hb1 : boundClosesF state b1
        · rw [hb1] at h; dsimp only at h
          cases rest1 with
          | nil => exact Bool.noConfusion h
          | cons b2 rest2 =>
            dsimp only at h
            have h2 := hgoals b2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            rw [boundClosesF_eq h2.1 h2.2] at h
            exact knownCloses_of_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) h
        · rw [boundClosesF_eq h1.1 h1.2] at hb1
          exact knownCloses_of_mem (List.mem_cons_of_mem _ List.mem_cons_self) hb1
    · rw [boundClosesF_eq h0.1 h0.2] at hb0
      exact knownCloses_of_mem List.mem_cons_self hb0

def edgeAxis (mask goal stride lm : Nat) : Nat :=
  let neg := Nat.xor mask goal
  Nat.land (Nat.lor (Nat.land (Nat.shiftRight goal stride) neg)
    (Nat.land goal (Nat.shiftRight neg stride))) lm

def edgePack (mask goal : Nat) : Nat :=
  Nat.lor (edgeAxis mask goal 1 0x5555555555555555)
    (Nat.lor (Nat.shiftLeft (edgeAxis mask goal 2 0x3333333333333333) 64)
      (Nat.lor (Nat.shiftLeft (edgeAxis mask goal 4 0x0f0f0f0f0f0f0f0f) 128)
        (Nat.lor (Nat.shiftLeft (edgeAxis mask goal 8 0x00ff00ff00ff00ff) 192)
          (Nat.lor (Nat.shiftLeft (edgeAxis mask goal 16 0x0000ffff0000ffff) 256)
            (Nat.shiftLeft (edgeAxis mask goal 32 0x00000000ffffffff) 320)))))

def sepAxis (stride lm w : Nat) : Nat :=
  Nat.land (Nat.xor (Nat.shiftRight w stride) w) lm

def sepPack (w : Nat) : Nat :=
  Nat.lor (sepAxis 1 0x5555555555555555 w)
    (Nat.lor (Nat.shiftLeft (sepAxis 2 0x3333333333333333 w) 64)
      (Nat.lor (Nat.shiftLeft (sepAxis 4 0x0f0f0f0f0f0f0f0f w) 128)
        (Nat.lor (Nat.shiftLeft (sepAxis 8 0x00ff00ff00ff00ff w) 192)
          (Nat.lor (Nat.shiftLeft (sepAxis 16 0x0000ffff0000ffff w) 256)
            (Nat.shiftLeft (sepAxis 32 0x00000000ffffffff w) 320)))))

def orSep (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ ih => Nat.lor (sepPack w) ih) ws

theorem edgeAxis_live {mask goal stride lm k : Nat} {ws : List Nat}
    (hgm : Masked mask goal) (hlive : LiveBin mask goal k ws.toFinset)
    {n : Nat} (he : (edgeAxis mask goal stride lm).testBit n = true) :
    ∃ w ∈ ws, (sepAxis stride lm w).testBit n = true := by
  unfold edgeAxis at he
  change (((goal >>> stride &&& (mask ^^^ goal)) ||| (goal &&& ((mask ^^^ goal) >>> stride))) &&& lm).testBit n = true at he
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight, Bool.and_eq_true, Bool.or_eq_true] at he
  obtain ⟨hcases, hlm⟩ := he
  have hpm : ∀ j, goal.testBit j = true → mask.testBit j = true := fun j hg => by
    have e := congrArg (fun x => x.testBit j) hgm
    simp only [Nat.testBit_and, hg, Bool.true_and] at e; exact e
  have hnm : ∀ j, (mask ^^^ goal).testBit j = true → mask.testBit j = true ∧ goal.testBit j = false := fun j hn => by
    rw [Nat.testBit_xor] at hn
    cases hm : mask.testBit j <;> cases hg : goal.testBit j <;> simp_all
  have hsep : ∃ w ∈ ws, w.testBit (stride + n) ≠ w.testBit n := by
    by_contra! hall
    rcases hcases with ⟨hg1, hn0⟩ | ⟨hg0, hn1⟩
    · have h1 := hpm (stride + n) hg1
      have h0 := hnm n hn0
      have eq := liveBin_agrees h1 h0.1 hlive (fun w hw => hall w (List.mem_toFinset.mp hw))
      rw [hg1, h0.2] at eq; exact Bool.noConfusion eq
    · have h0 := hpm n hg0
      have h1 := hnm (stride + n) hn1
      have eq := liveBin_agrees h0 h1.1 hlive (fun w hw => (hall w (List.mem_toFinset.mp hw)).symm)
      rw [hg0, h1.2] at eq; exact Bool.noConfusion eq
  obtain ⟨w, hw, hne⟩ := hsep
  refine ⟨w, hw, ?_⟩
  unfold sepAxis
  change (((w >>> stride) ^^^ w) &&& lm).testBit n = true
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, hlm, Bool.and_true]
  cases hb1 : w.testBit (stride + n) <;> cases hb2 : w.testBit n <;> simp_all

theorem orSep_testBit {ws : List Nat} {w j : Nat}
    (hw : w ∈ ws) (hb : (sepPack w).testBit j = true) : (orSep ws).testBit j = true := by
  induction ws with
  | nil => cases hw
  | cons x xs ih =>
    change (sepPack x ||| orSep xs).testBit j = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp hw with rfl | htl
    · exact Or.inl hb
    · exact Or.inr (ih htl)

theorem sepPack_live {mask goal k : Nat} {ws : List Nat}
    (hgm : Masked mask goal) (hlive : LiveBin mask goal k ws.toFinset) :
    Nat.beq (Nat.land (edgePack mask goal) (orSep ws)) (edgePack mask goal) = true := by
  apply Nat.beq_eq.mpr
  apply Nat.eq_of_testBit_eq; intro j
  change ((edgePack mask goal) &&& (orSep ws)).testBit j = (edgePack mask goal).testBit j
  rw [Nat.testBit_and]
  cases he : (edgePack mask goal).testBit j
  · rfl
  · simp only [Bool.true_and]
    have hlane (stride lm shift : Nat)
        (hl : (edgeAxis mask goal stride lm <<< shift).testBit j = true)
        (hs : ∀ w, (sepAxis stride lm w <<< shift).testBit j = true → (sepPack w).testBit j = true) :
        (orSep ws).testBit j = true := by
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hl
      obtain ⟨w, hw, hsw⟩ := edgeAxis_live hgm hlive hl.2
      apply orSep_testBit hw
      apply hs w
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hl.1, hsw⟩
    unfold edgePack at he
    change (edgeAxis mask goal 1 0x5555555555555555 |||
      ((edgeAxis mask goal 2 0x3333333333333333 <<< 64) |||
        ((edgeAxis mask goal 4 0x0f0f0f0f0f0f0f0f <<< 128) |||
          ((edgeAxis mask goal 8 0x00ff00ff00ff00ff <<< 192) |||
            ((edgeAxis mask goal 16 0x0000ffff0000ffff <<< 256) |||
              (edgeAxis mask goal 32 0x00000000ffffffff <<< 320)))))).testBit j = true at he
    simp only [Nat.testBit_or, Bool.or_eq_true] at he
    rcases he with h0 | h1 | h2 | h3 | h4 | h5
    · obtain ⟨w, hw, hsw⟩ := edgeAxis_live hgm hlive h0
      exact orSep_testBit hw (by
        unfold sepPack
        change (sepAxis 1 0x5555555555555555 w ||| _).testBit j = true
        simp [Nat.testBit_or, hsw])
    · exact hlane 2 0x3333333333333333 64 h1 (fun w hw => by
        unfold sepPack
        change (_ ||| ((sepAxis 2 0x3333333333333333 w <<< 64) ||| _)).testBit j = true
        simp [Nat.testBit_or, hw])
    · exact hlane 4 0x0f0f0f0f0f0f0f0f 128 h2 (fun w hw => by
        unfold sepPack
        change (_ ||| (_ ||| ((sepAxis 4 0x0f0f0f0f0f0f0f0f w <<< 128) ||| _))).testBit j = true
        simp [Nat.testBit_or, hw])
    · exact hlane 8 0x00ff00ff00ff00ff 192 h3 (fun w hw => by
        unfold sepPack
        change (_ ||| (_ ||| (_ ||| ((sepAxis 8 0x00ff00ff00ff00ff w <<< 192) ||| _)))).testBit j = true
        simp [Nat.testBit_or, hw])
    · exact hlane 16 0x0000ffff0000ffff 256 h4 (fun w hw => by
        unfold sepPack
        change (_ ||| (_ ||| (_ ||| (_ ||| ((sepAxis 16 0x0000ffff0000ffff w <<< 256) ||| _))))).testBit j = true
        simp [Nat.testBit_or, hw])
    · exact hlane 32 0x00000000ffffffff 320 h5 (fun w hw => by
        unfold sepPack
        change (_ ||| (_ ||| (_ ||| (_ ||| (_ ||| (sepAxis 32 0x00000000ffffffff w <<< 320)))))).testBit j = true
        simp [Nat.testBit_or, hw])

def mapSep (ws : List Nat) : List (Nat × Nat) :=
  List.rec [] (fun w _ ih => (w, sepPack w) :: ih) ws

def forceSepPairs : List Nat → (List (Nat × Nat) → Bool) → Bool
  | [], k => k []
  | w :: ws, k => forceW (sepPack w) (fun sp => forceSepPairs ws (fun rest => k ((w, sp) :: rest)))

theorem forceSepPairs_eq (ws : List Nat) (k : List (Nat × Nat) → Bool) :
    forceSepPairs ws k = k (mapSep ws) := by
  induction ws generalizing k with
  | nil => rfl
  | cons w ws ih =>
    change forceW (sepPack w) (fun sp => forceSepPairs ws (fun rest => k ((w, sp) :: rest))) = _
    rw [forceW_eq, ih]; rfl

def orSepAll (ps : List (Nat × Nat)) : Nat :=
  List.rec 0 (fun p _ ih => Nat.lor p.2 ih) ps

def orSepSkip (x : Nat) (ps : List (Nat × Nat)) : Nat :=
  List.rec 0 (fun p _ ih => Bool.rec (Nat.lor p.2 ih) ih (Nat.beq p.1 x)) ps

def orSepSkip2 (x y : Nat) (ps : List (Nat × Nat)) : Nat :=
  List.rec 0 (fun p _ ih => Bool.rec (Bool.rec (Nat.lor p.2 ih) ih (Nat.beq p.1 y)) ih (Nat.beq p.1 x)) ps

theorem orSepAll_mapSep (ws : List Nat) : orSepAll (mapSep ws) = orSep ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => change Nat.lor (sepPack w) (orSepAll (mapSep ws)) = Nat.lor (sepPack w) (orSep ws); rw [ih]

theorem orSepSkip_mapSep (x : Nat) (ws : List Nat) :
    orSepSkip x (mapSep ws) = orSep (dropVal true x ws) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec (Nat.lor (sepPack w) (orSepSkip x (mapSep ws))) (orSepSkip x (mapSep ws)) (Nat.beq w x) =
      orSep (bsel (Nat.beq w x) (dropVal true x ws) (w :: dropVal true x ws))
    rw [ih]
    cases Nat.beq w x <;> rfl

theorem dropVal_comm (x y : Nat) (l : List Nat) :
    dropVal true y (dropVal true x l) = dropVal true x (dropVal true y l) := by
  induction l with
  | nil => rfl
  | cons u us ih =>
    change dropVal true y (bsel (Nat.beq u x) (dropVal true x us) (u :: dropVal true x us)) =
      dropVal true x (bsel (Nat.beq u y) (dropVal true y us) (u :: dropVal true y us))
    cases hux : Nat.beq u x <;> cases huy : Nat.beq u y
    · simp only [bsel_false]
      change bsel (Nat.beq u y) (dropVal true y (dropVal true x us)) (u :: dropVal true y (dropVal true x us)) =
        bsel (Nat.beq u x) (dropVal true x (dropVal true y us)) (u :: dropVal true x (dropVal true y us))
      rw [huy, hux, bsel_false, bsel_false, ih]
    · simp only [bsel_false, bsel_true]
      change bsel (Nat.beq u y) (dropVal true y (dropVal true x us)) (u :: dropVal true y (dropVal true x us)) = _
      rw [huy, bsel_true, ih]
    · simp only [bsel_true, bsel_false]
      change _ = bsel (Nat.beq u x) (dropVal true x (dropVal true y us)) (u :: dropVal true x (dropVal true y us))
      rw [hux, bsel_true, ih]
    · simp only [bsel_true]; exact ih

theorem orSepSkip2_mapSep (x y : Nat) (ws : List Nat) :
    orSepSkip2 x y (mapSep ws) = orSep (dropVal true y (dropVal true x ws)) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec (Bool.rec (Nat.lor (sepPack w) (orSepSkip2 x y (mapSep ws))) (orSepSkip2 x y (mapSep ws)) (Nat.beq w y))
      (orSepSkip2 x y (mapSep ws)) (Nat.beq w x) =
      orSep (dropVal true y (bsel (Nat.beq w x) (dropVal true x ws) (w :: dropVal true x ws)))
    rw [ih]
    cases hx : Nat.beq w x
    · rw [bsel_false]
      change Bool.rec (Nat.lor (sepPack w) (orSep (dropVal true y (dropVal true x ws))))
        (orSep (dropVal true y (dropVal true x ws))) (Nat.beq w y) =
        orSep (bsel (Nat.beq w y) (dropVal true y (dropVal true x ws)) (w :: dropVal true y (dropVal true x ws)))
      cases Nat.beq w y <;> rfl
    · rw [bsel_true]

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

theorem treeBlockF_at {lo hi : Nat} {f : Nat → Bool} (h : treeBlockF lo hi f = true) :
    ∀ {i : Nat}, lo ≤ i → i < hi → f i = true := by
  rw [treeBlockF_eq] at h; exact treeBlock_at h

def forceWC (w : Nat) (k : Nat → Bool × List (Nat × Nat)) : Bool × List (Nat × Nat) :=
  match w with
  | 0 => k 0
  | m + 1 => k (m + 1)

theorem forceWC_eq (w : Nat) (k : Nat → Bool × List (Nat × Nat)) : forceWC w k = k w := by
  cases w <;> rfl

def closeFallbackV4 (mask goal ep : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (st : Nat × List Nat × List (Nat × Nat × Nat)) (sp : Nat) : Bool :=
  Bool.rec true
    (Bool.rec true false (dagPartF st.2.1 goal (Nat.xor mask goal)))
    (Nat.beq (Nat.land ep sp) ep)

theorem closeFallbackV4_open {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    {st : Nat × List Nat × List (Nat × Nat × Nat)}
    (hgm : Masked mask goal) (hknown : KnownBin bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (nd : st.2.1.Nodup) {k : Nat} (hk : k ≤ st.1)
    (hlive : LiveBin mask goal k st.2.1.toFinset) :
    closeFallbackV4 mask goal (edgePack mask goal) bounds st (orSep st.2.1) = false := by
  unfold closeFallbackV4
  have hsp : Nat.beq (Nat.land (edgePack mask goal) (orSep st.2.1)) (edgePack mask goal) = true :=
    sepPack_live hgm hlive
  have hdp : dagPartF st.2.1 goal (Nat.xor mask goal) = true := by
    have heq : dagPartF st.2.1 goal (Nat.xor mask goal) = dagPart st.2.1 goal (mask ^^^ goal) :=
      dagPartF_eq st.2.1 goal (mask ^^^ goal)
    rw [heq]; exact dagPart_live hgm hlive
  rw [hsp, hdp]

def stepLeafV4 (mask goal ep count : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (fuel1 z spZ baseSp : Nat) (rest : List Nat) (hist1 : List (Nat × Nat × Nat))
    (tok : Nat) (cur : List (Nat × Nat)) : Bool × List (Nat × Nat) :=
  match cur with
  | (t, code) :: tl =>
    Bool.rec
      (closeFallbackV4 mask goal ep bounds (fuel1, z :: rest, hist1) (Nat.lor spZ baseSp), cur)
      (Bool.rec
        (match nthBound bounds (Nat.shiftRight code 1) with
         | none => (false, tl)
         | some b => (boundClosesF (fuel1, z :: rest, hist1) b, tl))
        (let dest := Nat.shiftRight code 1
         let ok := Bool.rec false
           (match states dest with
            | none => false
            | some saved => Bool.rec false (eqListN saved.2.1 (insertSortedF z rest)) (Nat.beq saved.1 fuel1))
           (Nat.blt dest count)
         (ok, tl))
        (Nat.beq (Nat.land code 1) 0))
      (Nat.beq tok t)
  | [] =>
    (closeFallbackV4 mask goal ep bounds (fuel1, z :: rest, hist1) (Nat.lor spZ baseSp), [])

theorem stepLeafV4_ref {mask goal count fuel1 z tok : Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {rest : List Nat} {hist1 : List (Nat × Nat × Nat)} {cur : List (Nat × Nat)}
    (hgm : Masked mask goal) (hknown : KnownBin bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (nd : (z :: rest).Nodup) {k : Nat} (hk : k ≤ fuel1)
    (hlive : LiveBin mask goal k (z :: rest).toFinset)
    (h : (stepLeafV4 mask goal (edgePack mask goal) count bounds states fuel1 z (sepPack z) (orSep rest) rest hist1 tok cur).1 = true) :
    ∃ dest < count, ∃ saved, states dest = some saved ∧ saved.1 = fuel1 ∧ saved.2.1 = insertSorted z rest := by
  have hfb : closeFallbackV4 mask goal (edgePack mask goal) bounds (fuel1, z :: rest, hist1) (Nat.lor (sepPack z) (orSep rest)) = false :=
    closeFallbackV4_open (st := (fuel1, z :: rest, hist1)) hgm hknown hsub hgoals nd hk hlive
  unfold stepLeafV4 at h
  cases cur with
  | nil => dsimp only at h; rw [hfb] at h; exact Bool.noConfusion h
  | cons hd tl =>
    obtain ⟨t, code⟩ := hd
    dsimp only at h
    cases ht : Nat.beq tok t
    · rw [ht] at h; dsimp only at h; rw [hfb] at h; exact Bool.noConfusion h
    · rw [ht] at h; dsimp only at h
      cases hev : Nat.beq (Nat.land code 1) 0
      · rw [hev] at h; dsimp only at h
        cases hb : nthBound bounds (Nat.shiftRight code 1) with
        | none => rw [hb] at h; exact Bool.noConfusion h
        | some b =>
          rw [hb] at h; dsimp only at h
          have hmem := nthBound_mem hb
          have hg := hgoals b hmem
          rw [boundClosesF_eq hg.1 hg.2] at h
          have h0 := boundCloses_sound (state := (fuel1, z :: rest, hist1)) (hknown b hmem) (hsub b hmem) nd hk hlive
          rw [h0] at h; exact Bool.noConfusion h
      · rw [hev] at h; dsimp only at h
        cases hlt : Nat.blt (Nat.shiftRight code 1) count
        · rw [hlt] at h; exact Bool.noConfusion h
        · rw [hlt] at h; dsimp only at h
          cases hst : states (Nat.shiftRight code 1) with
          | none => rw [hst] at h; exact Bool.noConfusion h
          | some saved =>
            rw [hst] at h; dsimp only at h
            cases hf : Nat.beq saved.1 fuel1
            · rw [hf] at h; exact Bool.noConfusion h
            · rw [hf] at h; dsimp only at h
              rw [eqListN_eq, insertSortedF_eq, beq_iff_eq] at h
              exact ⟨Nat.shiftRight code 1, Nat.blt_eq.mp hlt, saved, hst, Nat.beq_eq.mp hf, h⟩

def checkKeepsV4 (mask goal ep count : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (fuel fuel1 n z spZ spAll spNoA spNoB spNoAB : Nat)
    (ws0 wsNoA wsNoB wsNoAB : List Nat) (hist1 : List (Nat × Nat × Nat))
    (tokBase : Nat) (cur : List (Nat × Nat)) : Bool × List (Nat × Nat) :=
  let (ok0, c1) : Bool × List (Nat × Nat) := Bool.rec
    (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoAB wsNoAB hist1 tokBase cur)
    (true, cur) (Nat.blt fuel (Nat.sub n 1))
  Bool.rec (false, c1)
    (let (ok1, c2) : Bool × List (Nat × Nat) := Bool.rec
       (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoB wsNoB hist1 (Nat.add tokBase 1) c1)
       (true, c1) (Nat.blt fuel n)
     Bool.rec (false, c2)
       (let (ok2, c3) : Bool × List (Nat × Nat) := Bool.rec
          (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoA wsNoA hist1 (Nat.add tokBase 2) c2)
          (true, c2) (Nat.blt fuel n)
        Bool.rec (false, c3)
          (Bool.rec
            (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spAll ws0 hist1 (Nat.add tokBase 3) c3)
            (true, c3) (Nat.blt fuel (Nat.add n 1)))
          ok2)
       ok1)
    ok0

theorem checkKeepsV4_at {mask goal ep count fuel fuel1 n z spZ spAll spNoA spNoB spNoAB tokBase : Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {ws0 wsNoA wsNoB wsNoAB : List Nat} {hist1 : List (Nat × Nat × Nat)} {cur : List (Nat × Nat)}
    (h : (checkKeepsV4 mask goal ep count bounds states fuel fuel1 n z spZ spAll spNoA spNoB spNoAB
      ws0 wsNoA wsNoB wsNoAB hist1 tokBase cur).1 = true)
    (keepA keepB : Bool) :
    match keepA, keepB with
    | false, false => Nat.blt fuel (n - 1) = true ∨ ∃ c, (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoAB wsNoAB hist1 tokBase c).1 = true
    | true, false => Nat.blt fuel n = true ∨ ∃ c, (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoB wsNoB hist1 (tokBase + 1) c).1 = true
    | false, true => Nat.blt fuel n = true ∨ ∃ c, (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoA wsNoA hist1 (tokBase + 2) c).1 = true
    | true, true => Nat.blt fuel (n + 1) = true ∨ ∃ c, (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spAll ws0 hist1 (tokBase + 3) c).1 = true := by
  unfold checkKeepsV4 at h
  generalize hp0 : (Bool.rec (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoAB wsNoAB hist1 tokBase cur)
    (true, cur) (Nat.blt fuel (Nat.sub n 1)) : Bool × List (Nat × Nat)) = p0 at h
  obtain ⟨ok0, c1⟩ := p0
  dsimp only at h
  cases ok0
  · exact Bool.noConfusion h
  · dsimp only at h
    generalize hp1 : (Bool.rec (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoB wsNoB hist1 (Nat.add tokBase 1) c1)
      (true, c1) (Nat.blt fuel n) : Bool × List (Nat × Nat)) = p1 at h
    obtain ⟨ok1, c2⟩ := p1
    dsimp only at h
    cases ok1
    · exact Bool.noConfusion h
    · dsimp only at h
      generalize hp2 : (Bool.rec (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoA wsNoA hist1 (Nat.add tokBase 2) c2)
        (true, c2) (Nat.blt fuel n) : Bool × List (Nat × Nat)) = p2 at h
      obtain ⟨ok2, c3⟩ := p2
      dsimp only at h
      cases ok2
      · exact Bool.noConfusion h
      · dsimp only at h
        cases keepA <;> cases keepB
        · cases hw : Nat.blt fuel (n - 1)
          · have hw' : Nat.blt fuel (Nat.sub n 1) = false := hw
            rw [hw'] at hp0; exact Or.inr ⟨cur, congrArg Prod.fst hp0⟩
          · exact Or.inl rfl
        · cases hw : Nat.blt fuel n
          · rw [hw] at hp2; exact Or.inr ⟨c2, congrArg Prod.fst hp2⟩
          · exact Or.inl rfl
        · cases hw : Nat.blt fuel n
          · rw [hw] at hp1; exact Or.inr ⟨c1, congrArg Prod.fst hp1⟩
          · exact Or.inl rfl
        · cases hw : Nat.blt fuel (n + 1)
          · have hw' : Nat.blt fuel (Nat.add n 1) = false := hw
            rw [hw'] at h; exact Or.inr ⟨c3, h⟩
          · exact Or.inl rfl

def checkOpV4 (mask goal ep count : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (fuel fuel1 n x y rawZ op : Nat) (spAll spNoA spNoB spNoAB : Nat)
    (ws0 wsNoA wsNoB wsNoAB : List Nat) (hist : List (Nat × Nat × Nat))
    (tokAB : Nat) (cur : List (Nat × Nat)) : Bool × List (Nat × Nat) :=
  forceWC (canonF mask rawZ) (fun z =>
    Bool.rec
      (Bool.rec
        (forceWC (sepPack z) (fun spZ =>
          checkKeepsV4 mask goal ep count bounds states fuel fuel1 n z spZ spAll spNoA spNoB spNoAB
            ws0 wsNoA wsNoB wsNoAB ((z, x, y) :: hist) (Nat.shiftLeft (Nat.add tokAB op) 2) cur))
        (true, cur) (memN z ws0))
      (true, cur) (Nat.beq z 0))

def check4OpsV4 (mask goal ep count : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (fuel fuel1 n x nx y : Nat) (spAll spNoA spNoB spNoAB : Nat)
    (ws0 wsNoA wsNoB wsNoAB : List Nat) (hist : List (Nat × Nat × Nat))
    (tokAB : Nat) (cur : List (Nat × Nat)) : Bool × List (Nat × Nat) :=
  let (o0, c1) := checkOpV4 mask goal ep count bounds states fuel fuel1 n x y (Nat.land x y) 0 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB cur
  Bool.rec (false, c1)
    (let (o1, c2) := checkOpV4 mask goal ep count bounds states fuel fuel1 n x y (Nat.lor x y) 1 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB c1
     Bool.rec (false, c2)
       (let (o2, c3) := checkOpV4 mask goal ep count bounds states fuel fuel1 n x y (Nat.land x (Nat.xor mask y)) 2 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB c2
        Bool.rec (false, c3)
          (checkOpV4 mask goal ep count bounds states fuel fuel1 n x y (Nat.land nx y) 3 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB c3) o2) o1) o0

theorem check4OpsV4_at {mask goal ep count fuel fuel1 n x y spAll spNoA spNoB spNoAB tokAB op : Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {ws0 wsNoA wsNoB wsNoAB : List Nat} {hist : List (Nat × Nat × Nat)} {cur : List (Nat × Nat)}
    (hop : op < 4)
    (h : (check4OpsV4 mask goal ep count bounds states fuel fuel1 n x (Nat.xor mask x) y
      spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB cur).1 = true) :
    let z := binOp mask op x y
    z = 0 ∨ ws0.contains z = true ∨
      ∃ c, (checkKeepsV4 mask goal ep count bounds states fuel fuel1 n z (sepPack z) spAll spNoA spNoB spNoAB
        ws0 wsNoA wsNoB wsNoAB ((z, x, y) :: hist) (Nat.shiftLeft (Nat.add tokAB op) 2) c).1 = true := by
  unfold check4OpsV4 at h
  generalize hp0 : checkOpV4 mask goal ep count bounds states fuel fuel1 n x y (Nat.land x y) 0 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB cur = p0 at h
  obtain ⟨o0, c1⟩ := p0; dsimp only at h
  cases o0
  · exact Bool.noConfusion h
  · dsimp only at h
    generalize hp1 : checkOpV4 mask goal ep count bounds states fuel fuel1 n x y (Nat.lor x y) 1 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB c1 = p1 at h
    obtain ⟨o1, c2⟩ := p1; dsimp only at h
    cases o1
    · exact Bool.noConfusion h
    · dsimp only at h
      generalize hp2 : checkOpV4 mask goal ep count bounds states fuel fuel1 n x y (Nat.land x (Nat.xor mask y)) 2 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB c2 = p2 at h
      obtain ⟨o2, c3⟩ := p2; dsimp only at h
      cases o2
      · exact Bool.noConfusion h
      · dsimp only at h
        have extract (rawZ op' : Nat) (c0 : List (Nat × Nat))
            (hz : canon mask rawZ = binOp mask op' x y)
            (hok : (checkOpV4 mask goal ep count bounds states fuel fuel1 n x y rawZ op' spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB c0).1 = true) :
            binOp mask op' x y = 0 ∨ ws0.contains (binOp mask op' x y) = true ∨
              ∃ c, (checkKeepsV4 mask goal ep count bounds states fuel fuel1 n (binOp mask op' x y) (sepPack (binOp mask op' x y))
                spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB ((binOp mask op' x y, x, y) :: hist) (Nat.shiftLeft (Nat.add tokAB op') 2) c).1 = true := by
          unfold checkOpV4 at hok
          rw [forceWC_eq, canonF_eq, hz] at hok
          cases h0 : Nat.beq (binOp mask op' x y) 0
          · rw [h0] at hok; dsimp only at hok
            cases hm : memN (binOp mask op' x y) ws0
            · rw [hm] at hok; dsimp only at hok
              rw [forceWC_eq] at hok
              exact Or.inr (Or.inr ⟨c0, hok⟩)
            · rw [memN_eq] at hm; exact Or.inr (Or.inl hm)
          · exact Or.inl (Nat.beq_eq.mp h0)
        rcases (by omega : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3) with rfl | rfl | rfl | rfl
        · exact extract _ 0 cur rfl (congrArg Prod.fst hp0)
        · exact extract _ 1 c1 rfl (congrArg Prod.fst hp1)
        · exact extract _ 2 c2 rfl (congrArg Prod.fst hp2)
        · exact extract _ 3 c3 rfl h

def loopB_V4 (mask goal ep count : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (fuel fuel1 n a x nx spAll spNoA : Nat) (ws0 wsNoA : List Nat) (ps : List (Nat × Nat)) (hist : List (Nat × Nat × Nat)) :
    Nat → Nat → List (Nat × Nat) → Bool × List (Nat × Nat)
  | 0, _, c => (true, c)
  | rem + 1, b, cur =>
    let y := getDN ws0 b
    let wsNoB := dropValF true y ws0
    let wsNoAB := dropValF true y wsNoA
    forceWC (orSepSkip y ps) (fun spNoB =>
      forceWC (orSepSkip2 x y ps) (fun spNoAB =>
        let tokAB := Nat.shiftLeft (Nat.add (Nat.shiftLeft a 4) b) 2
        let (ok, cur1) := check4OpsV4 mask goal ep count bounds states fuel fuel1 n x nx y spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB cur
        Bool.rec (false, cur1) (loopB_V4 mask goal ep count bounds states fuel fuel1 n a x nx spAll spNoA ws0 wsNoA ps hist rem (Nat.add b 1) cur1) ok))

theorem loopB_V4_at {mask goal ep count fuel fuel1 n a x nx spAll spNoA : Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {ws0 wsNoA : List Nat} {ps : List (Nat × Nat)} {hist : List (Nat × Nat × Nat)}
    {rem b0 b : Nat} {cur : List (Nat × Nat)}
    (hb1 : b0 ≤ b) (hb2 : b < b0 + rem)
    (h : (loopB_V4 mask goal ep count bounds states fuel fuel1 n a x nx spAll spNoA ws0 wsNoA ps hist rem b0 cur).1 = true) :
    let y := getDN ws0 b
    ∃ c, (check4OpsV4 mask goal ep count bounds states fuel fuel1 n x nx y spAll spNoA
      (orSepSkip y ps) (orSepSkip2 x y ps) ws0 wsNoA (dropValF true y ws0) (dropValF true y wsNoA)
      hist (Nat.shiftLeft (Nat.add (Nat.shiftLeft a 4) b) 2) c).1 = true := by
  induction rem generalizing b0 cur with
  | zero => omega
  | succ r ih =>
    unfold loopB_V4 at h; dsimp only at h
    rw [forceWC_eq, forceWC_eq] at h
    cases hp : check4OpsV4 mask goal ep count bounds states fuel fuel1 n x nx (getDN ws0 b0) spAll spNoA
      (orSepSkip (getDN ws0 b0) ps) (orSepSkip2 x (getDN ws0 b0) ps) ws0 wsNoA
      (dropValF true (getDN ws0 b0) ws0) (dropValF true (getDN ws0 b0) wsNoA)
      hist (Nat.shiftLeft (Nat.add (Nat.shiftLeft a 4) b0) 2) cur with
    | mk ok cur1 =>
      rw [hp] at h; dsimp only at h
      cases ok
      · exact Bool.noConfusion h
      · dsimp only at h
        by_cases heq : b = b0
        · subst heq; exact ⟨cur, by rw [hp]⟩
        · exact ih (by change b0 + 1 ≤ b; omega) (by change b < (b0 + 1) + r; omega) h

def loopA_V4 (mask goal ep count : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (fuel fuel1 n spAll : Nat) (ws0 : List Nat) (ps : List (Nat × Nat)) (hist : List (Nat × Nat × Nat)) :
    Nat → Nat → List (Nat × Nat) → Bool × List (Nat × Nat)
  | 0, _, c => (true, c)
  | rem + 1, a, cur =>
    let x := getDN ws0 a
    let wsNoA := dropValF true x ws0
    forceWC (Nat.xor mask x) (fun nx =>
      forceWC (orSepSkip x ps) (fun spNoA =>
        let (ok, cur1) := loopB_V4 mask goal ep count bounds states fuel fuel1 n a x nx spAll spNoA ws0 wsNoA ps hist (Nat.sub n (Nat.add a 1)) (Nat.add a 1) cur
        Bool.rec (false, cur1) (loopA_V4 mask goal ep count bounds states fuel fuel1 n spAll ws0 ps hist rem (Nat.add a 1) cur1) ok))

theorem loopA_V4_at {mask goal ep count fuel fuel1 n spAll : Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {ws0 : List Nat} {ps : List (Nat × Nat)} {hist : List (Nat × Nat × Nat)}
    {rem a0 a : Nat} {cur : List (Nat × Nat)}
    (ha1 : a0 ≤ a) (ha2 : a < a0 + rem)
    (h : (loopA_V4 mask goal ep count bounds states fuel fuel1 n spAll ws0 ps hist rem a0 cur).1 = true) :
    let x := getDN ws0 a
    ∃ c, (loopB_V4 mask goal ep count bounds states fuel fuel1 n a x (Nat.xor mask x) spAll
      (orSepSkip x ps) ws0 (dropValF true x ws0) ps hist (Nat.sub n (Nat.add a 1)) (Nat.add a 1) c).1 = true := by
  induction rem generalizing a0 cur with
  | zero => omega
  | succ r ih =>
    unfold loopA_V4 at h; dsimp only at h
    rw [forceWC_eq, forceWC_eq] at h
    cases hp : loopB_V4 mask goal ep count bounds states fuel fuel1 n a0 (getDN ws0 a0) (Nat.xor mask (getDN ws0 a0)) spAll
      (orSepSkip (getDN ws0 a0) ps) ws0 (dropValF true (getDN ws0 a0) ws0) ps hist (Nat.sub n (Nat.add a0 1)) (Nat.add a0 1) cur with
    | mk ok cur1 =>
      rw [hp] at h; dsimp only at h
      cases ok
      · exact Bool.noConfusion h
      · dsimp only at h
        by_cases heq : a = a0
        · subst heq; exact ⟨cur, by rw [hp]⟩
        · exact ih (by change a0 + 1 ≤ a; omega) (by change a < (a0 + 1) + r; omega) h

def dagCheckNodeV4 (mask goal ep : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (cursors : Nat → List (Nat × Nat)) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, ws, hist) =>
    forceWs ws (fun ws0 =>
      let n := lenN ws0
      Bool.rec
        (Bool.rec
          (Bool.rec false
            (forceSepPairs ws0 (fun ps =>
              forceW (orSepAll ps) (fun spAll =>
                (loopA_V4 mask goal ep count bounds states fuel (Nat.sub fuel 1) n spAll ws0 ps hist n 0 (cursors (Nat.add i 1))).1)))
            (Nat.blt n 17))
          true (Nat.beq fuel 0))
        false (memN goal ws0))

def stepRootV4 (mask goal ep count fuel : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (ws : List Nat) (tok : Nat) (cur : List (Nat × Nat)) : Bool × List (Nat × Nat) :=
  Bool.rec
    (match cur with
     | (t, code) :: tl =>
       Bool.rec
         (closeFallbackV4 mask goal ep bounds (fuel, ws, []) (orSep ws), cur)
         (Bool.rec
           (match nthBound bounds (Nat.shiftRight code 1) with
            | none => (false, tl)
            | some b => (boundClosesF (fuel, ws, []) b, tl))
           (let dest := Nat.shiftRight code 1
            let ok := Bool.rec false
              (match states dest with
               | none => false
               | some saved => Bool.rec false (eqListN saved.2.1 ws) (Nat.beq saved.1 fuel))
              (Nat.blt dest count)
            (ok, tl))
           (Nat.beq (Nat.land code 1) 0))
         (Nat.beq tok t)
     | [] =>
       (closeFallbackV4 mask goal ep bounds (fuel, ws, []) (orSep ws), []))
    (true, cur) (Nat.blt (Nat.add fuel 1) (lenN ws))

def loopRootsV4 (mask goal ep count fuel : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (stock : List Nat) : Nat → Nat → List (Nat × Nat) → Bool × List (Nat × Nat)
  | 0, _, c => (true, c)
  | rem + 1, tok, cur =>
    let ws := subsetWordsF stock tok
    let (ok, cur1) := stepRootV4 mask goal ep count fuel bounds states ws tok cur
    Bool.rec (false, cur1) (loopRootsV4 mask goal ep count fuel bounds states stock rem (Nat.add tok 1) cur1) ok

def dagCheckRootsV4 (mask goal ep count : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (rootCur : List (Nat × Nat)) (stock : List Nat) (fuel : Nat) : Bool :=
  (loopRootsV4 mask goal ep count fuel bounds states stock (Nat.shiftLeft 1 (lenN stock)) 0 rootCur).1

theorem loopRootsV4_at {mask goal ep count fuel : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {stock : List Nat} {rem t0 tok : Nat} {cur : List (Nat × Nat)}
    (ht1 : t0 ≤ tok) (ht2 : tok < t0 + rem)
    (h : (loopRootsV4 mask goal ep count fuel bounds states stock rem t0 cur).1 = true) :
    ∃ c, (stepRootV4 mask goal ep count fuel bounds states (subsetWordsF stock tok) tok c).1 = true := by
  induction rem generalizing t0 cur with
  | zero => omega
  | succ r ih =>
    unfold loopRootsV4 at h; dsimp only at h
    cases hp : stepRootV4 mask goal ep count fuel bounds states (subsetWordsF stock t0) t0 cur with
    | mk ok cur1 =>
      rw [hp] at h; dsimp only at h
      cases ok
      · exact Bool.noConfusion h
      · dsimp only at h
        by_cases heq : tok = t0
        · subst heq; exact ⟨cur, by rw [hp]⟩
        · exact ih (by change t0 + 1 ≤ tok; omega) (by change tok < (t0 + 1) + r; omega) h

theorem dagAllNodesV4 {mask goal fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {cursors : Nat → List (Nat × Nat)}
    (hgm : Masked mask goal) (hknown : KnownBin bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (snd : stock.Nodup)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNodeV4 mask goal (edgePack mask goal) bounds count
      (dagTrace mask stock fuel forest) cursors i = true) :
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
    unfold dagCheckNodeV4 at hchk
    rw [htr] at hchk; dsimp only at hchk
    rw [forceWs_eq, lenN_eq, memN_eq] at hchk
    generalize hS : ws.toFinset = S at hlive
    cases hlive with
    | done =>
      have hgm' : goal ∈ ws := List.mem_toFinset.mp (hS.symm ▸ Finset.mem_singleton_self goal)
      have hc : ws.contains goal = true := List.contains_iff_mem.mpr hgm'
      rw [hc] at hchk; exact Bool.noConfusion hchk
    | @step k' _ a0 b0 op0 ha0 hb0 hab0 _ _ hop0 hz0 hf0 keepA0 keepB0 tail0 =>
      rw [← hS] at ha0 hb0 hf0 tail0
      have hrem_pos : rem ≠ 0 := by omega
      cases hcg : ws.contains goal
      · rw [hcg] at hchk; dsimp only at hchk
        have hrem0 : Nat.beq rem 0 = false := beq_false_ne hrem_pos
        rw [hrem0] at hchk; dsimp only at hchk
        cases h17 : Nat.blt ws.length 17
        · rw [h17] at hchk; exact Bool.noConfusion hchk
        · rw [h17] at hchk; dsimp only at hchk
          rw [forceSepPairs_eq, forceW_eq] at hchk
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
          obtain ⟨cA, hB⟩ := loopA_V4_at (a := a) (Nat.zero_le a) (by omega) hchk
          obtain ⟨cB, hO⟩ := loopB_V4_at (b := b) (by change a + 1 ≤ b; omega) (by change b < (a + 1) + (ws.length - (a + 1)); omega) hB
          simp only [getDN_eq, dropValF_eq, orSepAll_mapSep, orSepSkip_mapSep, orSepSkip2_mapSep] at hO
          set x := ws.getD a 0
          set y := ws.getD b 0
          set z := binOp mask op x y
          have hznz : z ≠ 0 := hzeq.symm ▸ hz0
          have hznm : ws.contains z = false := by
            cases h : ws.contains z
            · rfl
            · exact absurd (List.mem_toFinset.mpr (List.contains_iff_mem.mp h)) (hzeq.symm ▸ hf0)
          rcases check4OpsV4_at hop_lt hO with hz' | hcm | ⟨cK, hK⟩
          · exact hznz hz'
          · rw [hznm] at hcm; exact Bool.noConfusion hcm
          · have hxM : x ∈ ws := by simp only [x, hax]; split; exact haM; exact hbM
            have hyM : y ∈ ws := by simp only [y, hby]; split; exact hbM; exact haM
            have hxy : x ≠ y := by simp only [x, y, hax, hby]; split; exact hab0; exact hab0.symm
            have hzNotW : z ∉ ws := fun hm => by
              have := List.contains_iff_mem.mpr hm; rw [hznm] at this; exact Bool.noConfusion this
            have hdropComm : dropVal true y (dropVal true x ws) = dropVal true x (dropVal true y ws) :=
              dropVal_comm x y ws
            set rest := dropVal (!keepA) x (dropVal (!keepB) y ws)
            have hnd_u : (z :: rest).Nodup :=
              List.nodup_cons.mpr ⟨fun hm => hzNotW (dropVal_mem.mp (dropVal_mem.mp hm).1).1,
                dropVal_nodup (dropVal_nodup nd)⟩
            have hset_u : (z :: rest).toFinset = insert z (dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset)) := by
              ext w; simp only [rest, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, ← dropVal_toFinset]
            have hlive_u : LiveBin mask goal k' (z :: rest).toFinset := by rwa [hset_u]
            have hset_s : (insertSorted z rest).toFinset = (z :: rest).toFinset := by
              ext w; simp only [List.mem_toFinset, insertSorted_mem, List.mem_cons]
            have hlive_s : LiveBin mask goal k' (insertSorted z rest).toFinset := by rwa [hset_s]
            have hlen' : (insertSorted z rest).length =
                ws.length - 1 + (if keepA then 1 else 0) + (if keepB then 1 else 0) :=
              list_len_child (z := z) (keepA := keepA) (keepB := keepB) nd hxM hyM hxy hzNotW
            have hcard' : (insertSorted z rest).length ≤ rem := by
              have hnd_s : (insertSorted z rest).Nodup :=
                insertSorted_nodup (fun hm => hzNotW (dropVal_mem.mp (dropVal_mem.mp hm).1).1) (dropVal_nodup (dropVal_nodup nd))
              have := liveBin_card_le hlive_s
              rw [List.toFinset_card_of_nodup hnd_s] at this; omega
            have h2len : 2 ≤ ws.length := by
              have hsub2 : ({x, y} : Finset Nat) ⊆ ws.toFinset := by
                intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
                · exact List.mem_toFinset.mpr hxM
                · rw [Finset.mem_singleton.mp hw]; exact List.mem_toFinset.mpr hyM
              have hpair : ({x, y} : Finset Nat).card = 2 := Finset.card_pair hxy
              have hc := Finset.card_le_card hsub2
              rw [List.toFinset_card_of_nodup nd] at hc; omega
            have hka := checkKeepsV4_at hK keepA keepB
            have finish {tok' : Nat} {c' : List (Nat × Nat)}
                (hstep : (stepLeafV4 mask goal (edgePack mask goal) count bounds (dagTrace mask stock fuel forest)
                  (Nat.sub rem 1) z (sepPack z) (orSep rest) rest ((z, x, y) :: hist) tok' c').1 = true) : False := by
              obtain ⟨dest, hdest, saved, htr2, hfEq, hwEq⟩ :=
                stepLeafV4_ref hgm hknown hsub hgoals hnd_u (k := k') (by change k' ≤ rem - 1; omega) hlive_u hstep
              exact ih (rem - 1) (by omega) dest saved hdest htr2 hfEq k' (by omega) (hwEq ▸ hlive_s)
            cases keepA <;> cases keepB
            · rcases hka with hwide | ⟨c', hst⟩
              · have := Nat.blt_eq.mp hwide; simp only [Bool.false_eq_true, ite_false] at hlen'; omega
              · rw [hdropComm] at hst
                exact finish hst
            · rcases hka with hwide | ⟨c', hst⟩
              · have := Nat.blt_eq.mp hwide; simp only [Bool.false_eq_true, ite_false, ite_true] at hlen'; omega
              · exact finish hst
            · rcases hka with hwide | ⟨c', hst⟩
              · have := Nat.blt_eq.mp hwide; simp only [Bool.false_eq_true, ite_false, ite_true] at hlen'; omega
              · exact finish hst
            · rcases hka with hwide | ⟨c', hst⟩
              · have := Nat.blt_eq.mp hwide; simp only [ite_true] at hlen'; omega
              · exact finish hst
      · rw [hcg] at hchk; exact Bool.noConfusion hchk

theorem lowerDagV4 {mask goal ep fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {cursors : Nat → List (Nat × Nat)}
    (hgm : Masked mask goal) (hgnz : goal ≠ 0)
    (hcs : stock.all (fun w => Nat.beq (canon mask w) w) = true)
    (snd : stock.Nodup)
    (hep : ep = edgePack mask goal)
    (hknown : KnownBin bounds) (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (hroots : dagCheckRootsV4 mask goal ep count bounds
      (dagTraceF mask stock fuel forest) (cursors 0) stock fuel = true)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNodeV4 mask goal ep bounds count
      (dagTraceF mask stock fuel forest) cursors i = true) :
    LowerBin mask stock goal (fuel + 1) := by
  subst hep
  have htr : dagTraceF mask stock fuel forest = dagTrace mask stock fuel forest := by
    funext i; exact dagTraceF_eq mask stock fuel forest i
  rw [htr] at hroots hnodes
  intro vs hbuild hhit
  by_contra! hlt
  have hcs' : ∀ w ∈ stock, canon mask w = w := fun w hw =>
    Nat.beq_eq.mp (List.all_eq_true.mp hcs w hw)
  obtain ⟨k, S, hk, hSsub, hlive⟩ := extractLiveBin hgnz hcs' hbuild hhit
  obtain ⟨tok, htok, hteq⟩ := exists_subsetToken stock S
  rw [Finset.inter_eq_left.mpr hSsub] at hteq
  unfold dagCheckRootsV4 at hroots
  have hpow : Nat.shiftLeft 1 (lenN stock) = 2 ^ stock.length := by
    rw [lenN_eq]; change 1 <<< stock.length = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [hpow] at hroots
  obtain ⟨c, hsr⟩ := loopRootsV4_at (tok := tok) (Nat.zero_le tok) (by omega) hroots
  rw [subsetWordsF_eq] at hsr
  have hnd : (subsetWords stock tok).Nodup := subsetWords_nodup snd tok
  have hlive' : LiveBin mask goal k (subsetWords stock tok).toFinset := by rwa [hteq]
  have hcard : (subsetWords stock tok).length ≤ fuel + 1 := by
    have := liveBin_card_le hlive'
    rw [List.toFinset_card_of_nodup hnd] at this; omega
  have hnw : Nat.blt (Nat.add fuel 1) (lenN (subsetWords stock tok)) = false := by
    rw [lenN_eq]
    cases h : Nat.blt (Nat.add fuel 1) (subsetWords stock tok).length
    · rfl
    · have hlt' : fuel + 1 < (subsetWords stock tok).length := Nat.blt_eq.mp h
      omega
  have hfb := closeFallbackV4_open (st := (fuel, subsetWords stock tok, [])) hgm hknown hsub hgoals hnd (k := k) (by omega) hlive'
  unfold stepRootV4 at hsr
  rw [hnw] at hsr; dsimp only at hsr
  cases c with
  | nil => dsimp only at hsr; rw [hfb] at hsr; exact Bool.noConfusion hsr
  | cons hd tl =>
    obtain ⟨t, code⟩ := hd
    dsimp only at hsr
    cases ht : Nat.beq tok t
    · rw [ht] at hsr; dsimp only at hsr; rw [hfb] at hsr; exact Bool.noConfusion hsr
    · rw [ht] at hsr; dsimp only at hsr
      cases hev : Nat.beq (Nat.land code 1) 0
      · rw [hev] at hsr; dsimp only at hsr
        cases hb : nthBound bounds (Nat.shiftRight code 1) with
        | none => rw [hb] at hsr; exact Bool.noConfusion hsr
        | some b =>
          rw [hb] at hsr; dsimp only at hsr
          have hmem := nthBound_mem hb
          have hg := hgoals b hmem
          rw [boundClosesF_eq hg.1 hg.2] at hsr
          have h0 := boundCloses_sound (state := (fuel, subsetWords stock tok, [])) (hknown b hmem) (hsub b hmem) hnd (k := k) (by omega) hlive'
          rw [h0] at hsr; exact Bool.noConfusion hsr
      · rw [hev] at hsr; dsimp only at hsr
        cases hltc : Nat.blt (Nat.shiftRight code 1) count
        · rw [hltc] at hsr; exact Bool.noConfusion hsr
        · rw [hltc] at hsr; dsimp only at hsr
          cases htr2 : dagTrace mask stock fuel forest (Nat.shiftRight code 1) with
          | none => rw [htr2] at hsr; exact Bool.noConfusion hsr
          | some saved =>
            rw [htr2] at hsr; dsimp only at hsr
            cases hf : Nat.beq saved.1 fuel
            · rw [hf] at hsr; exact Bool.noConfusion hsr
            · rw [hf] at hsr; dsimp only at hsr
              rw [eqListN_eq, beq_iff_eq] at hsr
              exact dagAllNodesV4 hgm hknown hsub hgoals snd hnodes fuel (Nat.shiftRight code 1) saved
                (Nat.blt_eq.mp hltc) htr2 (Nat.beq_eq.mp hf) k (by omega) (hsr ▸ hlive')

def unpackF (data width idx : Nat) : Nat :=
  Nat.land (Nat.shiftRight data (Nat.mul idx width)) (Nat.sub (Nat.shiftLeft 1 width) 1)

def unpackForestF (data pBits tBits : Nat) : Nat → Nat × Nat := fun i =>
  let w := Nat.add pBits tBits
  let code := unpackF data w i
  (Nat.shiftRight code tBits, Nat.land code (Nat.sub (Nat.shiftLeft 1 tBits) 1))

def unpackListAux (data off w wMask tokBits tokMask : Nat) : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, acc => acc
  | k + 1, acc =>
    let code := Nat.land (Nat.shiftRight data (Nat.mul (Nat.add off k) w)) wMask
    unpackListAux data off w wMask tokBits tokMask k ((Nat.land code tokMask, Nat.shiftRight code tokBits) :: acc)

def unpackCursorV4 (index data idxW idxMask sizeBits sizeMask tokBits tokMask w wMask : Nat) :
    Nat → List (Nat × Nat) :=
  fun parent =>
    let entry := Nat.land (Nat.shiftRight index (Nat.mul parent idxW)) idxMask
    let sz := Nat.land entry sizeMask
    let off := Nat.shiftRight entry sizeBits
    unpackListAux data off w wMask tokBits tokMask sz []

def m_0 : Nat := 0x88008800880088
def s_0 : List Nat := [0x8000800080008, 0x8800000088, 0x880088]
def g_0 : Nat := 0x800080088
def ep_0 : Nat := 0x8008000000008000000800000000000000000000000080008000000000000000000000000000000000000
theorem epk_0 : ep_0 = edgePack 0x88008800880088 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0x88008800880088 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
theorem gl_0 : ∀ b ∈ bds_0, canon b.1 g_0 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_0] at hb
def cur_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_0 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_0 : dagCheckRootsV4 m_0 g_0 ep_0 1 bds_0 (dagTraceF m_0 s_0 3 f_0) (cur_0 0) s_0 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_0 : treeBlockF 0 1 (dagCheckNodeV4 m_0 g_0 ep_0 bds_0 1 (dagTraceF m_0 s_0 3 f_0) cur_0) = true := by decide +kernel
theorem nc_0 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_0 g_0 ep_0 bds_0 1 (dagTraceF m_0 s_0 3 f_0) cur_0) i = true := fun _ h1 h2 => treeBlockF_at nb_0 h1 h2
theorem lb_0 : LowerBin m_0 s_0 g_0 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_0 kn_0 sub_0 gl_0 rc_0 nc_0

def m_1 : Nat := 0xa000a000a000a0
def s_1 : List Nat := [0x20002000200020, 0xa0000000a0, 0xa000a0]
def g_1 : Nat := 0x20002000a0
def ep_1 : Nat := 0x20008000000020000000800000000000000000000000000000000000000020002000000000000000000000
theorem epk_1 : ep_1 = edgePack 0xa000a000a000a0 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0xa000a000a000a0 &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
theorem gl_1 : ∀ b ∈ bds_1, canon b.1 g_1 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_1] at hb
def cur_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_1 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_1 : dagCheckRootsV4 m_1 g_1 ep_1 1 bds_1 (dagTraceF m_1 s_1 3 f_1) (cur_1 0) s_1 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1 : treeBlockF 0 1 (dagCheckNodeV4 m_1 g_1 ep_1 bds_1 1 (dagTraceF m_1 s_1 3 f_1) cur_1) = true := by decide +kernel
theorem nc_1 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_1 g_1 ep_1 bds_1 1 (dagTraceF m_1 s_1 3 f_1) cur_1) i = true := fun _ h1 h2 => treeBlockF_at nb_1 h1 h2
theorem lb_1 : LowerBin m_1 s_1 g_1 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_1 kn_1 sub_1 gl_1 rc_1 nc_1

def m_2 : Nat := 0xc000c000c000c0
def s_2 : List Nat := [0x40004000400040, 0xc0000000c0, 0xc000c0]
def g_2 : Nat := 0x40004000c0
def ep_2 : Nat := 0x40008000000040000000800000000000000000000000000000000000000000000000000000004000400000
theorem epk_2 : ep_2 = edgePack 0xc000c000c000c0 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0xc000c000c000c0 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
theorem gl_2 : ∀ b ∈ bds_2, canon b.1 g_2 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_2] at hb
def cur_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_2 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_2 : dagCheckRootsV4 m_2 g_2 ep_2 1 bds_2 (dagTraceF m_2 s_2 3 f_2) (cur_2 0) s_2 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2 : treeBlockF 0 1 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 1 (dagTraceF m_2 s_2 3 f_2) cur_2) = true := by decide +kernel
theorem nc_2 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 1 (dagTraceF m_2 s_2 3 f_2) cur_2) i = true := fun _ h1 h2 => treeBlockF_at nb_2 h1 h2
theorem lb_2 : LowerBin m_2 s_2 g_2 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_2 kn_2 sub_2 gl_2 rc_2 nc_2

def m_3 : Nat := 0xaa000000aa0000
def s_3 : List Nat := [0x22000000220000, 0xa0000000a0000, 0xaa0000]
def g_3 : Nat := 0x20000002a0000
def ep_3 : Nat := 0x28000000000000000000000000000000000000000200000008000000020000002000000000000000000000
theorem epk_3 : ep_3 = edgePack 0xaa000000aa0000 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0xaa000000aa0000 &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
theorem gl_3 : ∀ b ∈ bds_3, canon b.1 g_3 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_3] at hb
def cur_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_3 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_3 : dagCheckRootsV4 m_3 g_3 ep_3 1 bds_3 (dagTraceF m_3 s_3 3 f_3) (cur_3 0) s_3 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3 : treeBlockF 0 1 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 1 (dagTraceF m_3 s_3 3 f_3) cur_3) = true := by decide +kernel
theorem nc_3 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 1 (dagTraceF m_3 s_3 3 f_3) cur_3) i = true := fun _ h1 h2 => treeBlockF_at nb_3 h1 h2
theorem lb_3 : LowerBin m_3 s_3 g_3 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_3 kn_3 sub_3 gl_3 rc_3 nc_3

def m_4 : Nat := 0xcc000000cc0000
def s_4 : List Nat := [0x44000000440000, 0xc0000000c0000, 0xcc0000]
def g_4 : Nat := 0x40000004c0000
def ep_4 : Nat := 0x48000000000000000000000000000000000000000400000008000000000000000000000004000000400000
theorem epk_4 : ep_4 = edgePack 0xcc000000cc0000 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xcc000000cc0000 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
theorem gl_4 : ∀ b ∈ bds_4, canon b.1 g_4 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_4] at hb
def cur_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_4 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_4 : dagCheckRootsV4 m_4 g_4 ep_4 1 bds_4 (dagTraceF m_4 s_4 3 f_4) (cur_4 0) s_4 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_4 : treeBlockF 0 1 (dagCheckNodeV4 m_4 g_4 ep_4 bds_4 1 (dagTraceF m_4 s_4 3 f_4) cur_4) = true := by decide +kernel
theorem nc_4 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_4 g_4 ep_4 bds_4 1 (dagTraceF m_4 s_4 3 f_4) cur_4) i = true := fun _ h1 h2 => treeBlockF_at nb_4 h1 h2
theorem lb_4 : LowerBin m_4 s_4 g_4 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_4 kn_4 sub_4 gl_4 rc_4 nc_4

def m_5 : Nat := 0xf0000000f00000
def s_5 : List Nat := [0x50000000500000, 0x30000000300000, 0xf00000]
def g_5 : Nat := 0x10000000700000
def ep_5 : Nat := 0x60000000000000000000000000000000000000000000000000000000100000002000000010000000400000
theorem epk_5 : ep_5 = edgePack 0xf0000000f00000 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0xf0000000f00000 &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
theorem gl_5 : ∀ b ∈ bds_5, canon b.1 g_5 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_5] at hb
def cur_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_5 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_5 : dagCheckRootsV4 m_5 g_5 ep_5 1 bds_5 (dagTraceF m_5 s_5 3 f_5) (cur_5 0) s_5 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5 : treeBlockF 0 1 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 1 (dagTraceF m_5 s_5 3 f_5) cur_5) = true := by decide +kernel
theorem nc_5 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 1 (dagTraceF m_5 s_5 3 f_5) cur_5) i = true := fun _ h1 h2 => treeBlockF_at nb_5 h1 h2
theorem lb_5 : LowerBin m_5 s_5 g_5 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_5 kn_5 sub_5 gl_5 rc_5 nc_5

def m_6 : Nat := 0xaa00aa00000000
def s_6 : List Nat := [0x22002200000000, 0xa000a00000000, 0xaa00000000]
def g_6 : Nat := 0x2002a00000000
def ep_6 : Nat := 0x28000000000000000000000000000200080000000000020020000000000000000000000000
theorem epk_6 : ep_6 = edgePack 0xaa00aa00000000 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_6 : KnownBin bds_6 := by intro b hb; simp [bds_6] at hb
theorem sub_6 : ∀ b ∈ bds_6, 0xaa00aa00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_6] at hb
theorem gl_6 : ∀ b ∈ bds_6, canon b.1 g_6 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_6] at hb
def cur_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_6 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_6 : dagCheckRootsV4 m_6 g_6 ep_6 1 bds_6 (dagTraceF m_6 s_6 3 f_6) (cur_6 0) s_6 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_6 : treeBlockF 0 1 (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 1 (dagTraceF m_6 s_6 3 f_6) cur_6) = true := by decide +kernel
theorem nc_6 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 1 (dagTraceF m_6 s_6 3 f_6) cur_6) i = true := fun _ h1 h2 => treeBlockF_at nb_6 h1 h2
theorem lb_6 : LowerBin m_6 s_6 g_6 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_6 kn_6 sub_6 gl_6 rc_6 nc_6

def m_7 : Nat := 0xcc00cc00000000
def s_7 : List Nat := [0x44004400000000, 0xc000c00000000, 0xcc00000000]
def g_7 : Nat := 0x4004c00000000
def ep_7 : Nat := 0x48000000000000000000000000000400080000000000000000000000000004004000000000
theorem epk_7 : ep_7 = edgePack 0xcc00cc00000000 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_7 : KnownBin bds_7 := by intro b hb; simp [bds_7] at hb
theorem sub_7 : ∀ b ∈ bds_7, 0xcc00cc00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_7] at hb
theorem gl_7 : ∀ b ∈ bds_7, canon b.1 g_7 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_7] at hb
def cur_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_7 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_7 : dagCheckRootsV4 m_7 g_7 ep_7 1 bds_7 (dagTraceF m_7 s_7 3 f_7) (cur_7 0) s_7 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_7 : treeBlockF 0 1 (dagCheckNodeV4 m_7 g_7 ep_7 bds_7 1 (dagTraceF m_7 s_7 3 f_7) cur_7) = true := by decide +kernel
theorem nc_7 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_7 g_7 ep_7 bds_7 1 (dagTraceF m_7 s_7 3 f_7) cur_7) i = true := fun _ h1 h2 => treeBlockF_at nb_7 h1 h2
theorem lb_7 : LowerBin m_7 s_7 g_7 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_7 kn_7 sub_7 gl_7 rc_7 nc_7

def m_8 : Nat := 0xf000f000000000
def s_8 : List Nat := [0x50005000000000, 0x30003000000000, 0xf000000000]
def g_8 : Nat := 0x10007000000000
def ep_8 : Nat := 0x60000000000000000000000000000000000000000000100020000000000010004000000000
theorem epk_8 : ep_8 = edgePack 0xf000f000000000 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_8 : KnownBin bds_8 := by intro b hb; simp [bds_8] at hb
theorem sub_8 : ∀ b ∈ bds_8, 0xf000f000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_8] at hb
theorem gl_8 : ∀ b ∈ bds_8, canon b.1 g_8 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_8] at hb
def cur_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_8 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_8 : dagCheckRootsV4 m_8 g_8 ep_8 1 bds_8 (dagTraceF m_8 s_8 3 f_8) (cur_8 0) s_8 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8 : treeBlockF 0 1 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1 (dagTraceF m_8 s_8 3 f_8) cur_8) = true := by decide +kernel
theorem nc_8 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1 (dagTraceF m_8 s_8 3 f_8) cur_8) i = true := fun _ h1 h2 => treeBlockF_at nb_8 h1 h2
theorem lb_8 : LowerBin m_8 s_8 g_8 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_8 kn_8 sub_8 gl_8 rc_8 nc_8

def m_9 : Nat := 0xff000000000000
def s_9 : List Nat := [0x55000000000000, 0x33000000000000, 0xf000000000000]
def g_9 : Nat := 0x17000000000000
def ep_9 : Nat := 0x600000000000000120000000000000014000000000000
theorem epk_9 : ep_9 = edgePack 0xff000000000000 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_9 : KnownBin bds_9 := by intro b hb; simp [bds_9] at hb
theorem sub_9 : ∀ b ∈ bds_9, 0xff000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_9] at hb
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_9] at hb
def cur_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_9 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 1 bds_9 (dagTraceF m_9 s_9 3 f_9) (cur_9 0) s_9 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9 : treeBlockF 0 1 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1 (dagTraceF m_9 s_9 3 f_9) cur_9) = true := by decide +kernel
theorem nc_9 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1 (dagTraceF m_9 s_9 3 f_9) cur_9) i = true := fun _ h1 h2 => treeBlockF_at nb_9 h1 h2
theorem lb_9 : LowerBin m_9 s_9 g_9 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0xaa00aa00aa00aa
def s_10 : List Nat := [0x22002200220022, 0xa000a000a000a, 0xaa000000aa, 0xaa00aa]
def g_10 : Nat := 0x2002a002a00aa
def ep_10 : Nat := 0x28008000000028000000800000000000000000000200080008000000020020002000000000000000000000
theorem epk_10 : ep_10 = edgePack 0xaa00aa00aa00aa g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_1, s_1, 4, g_1), (m_3, s_3, 4, g_3), (m_6, s_6, 4, g_6)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_0
  · exact lb_1
  · exact lb_3
  · exact lb_6
theorem sub_10 : ∀ b ∈ bds_10, 0xaa00aa00aa00aa &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_10_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0258025f32e093249823c8ed97603b01d04e047003611a46ca44cca6013009424a025012048844021e8ce486c33220ce4070001 0x320018c01a80f93403a746d2a168c07420725409182c7c0e3d0aa53c5181a7c0d3d0697054a41a440d2106903a0f4387240350e18830b5104a141d180a83d001c601c40401205d002a601c40140a07d380e9ada4d0724a89141c82063d691ab25342a9259450aa0814f5826a044e0226810f8387204320218810c0385478260e0d08059529815400320018c0388080340b1805480386018140718014c00a4006400318035010268074e59a528d180e840e4a4d23078f81c7a913d0a9c904d42a620d2d449287128f08c0c3e061e830b838520c22061083080383410163126039009690074002a0014c038802834069803480386018240b18010c008400540029805100506815200610030401a600d200a18060900c9c6a4a2d23019081c7c523a211b038c82a9439460a9d0c4d83a5c152d0e2508118387410360a17050b4283c1c190a09050442820063f071dd08dc0c66053f0a9dc84dc0a660d2f0a95b849c1a46043f0e1dae0dc08660c2f0e159c09c1846141f0e0d8205c2826000f 13 8191 5 31 10 1023 17 131071
def cc_10_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc1f826ccc08891009c92024038832003 0x3d380e9a064e0326818f81c7206320318818c2a29a154984a2855040a7b31350696c0496909a1c49502287104087ad0350616a60941e800e300aa03e4902e9c074d9d2683926148a0e41031ecc8d40a9c054d029f054e40a6405310298054a9e24d284d0e24961143882043d601a85074702b104c0e20019000c6015407c9a038c00a600520 11 2047 5 31 10 1023 17 131071
def cur_10 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_10_1 (Nat.sub p 32)) (cc_10_0 p) (Nat.blt p 32)
def f_10 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 43 bds_10 (dagTraceF m_10 s_10 6 f_10) (cur_10 0) s_10 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_0 : treeBlockF 0 32 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 43 (dagTraceF m_10 s_10 6 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_1 : treeBlockF 32 43 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 43 (dagTraceF m_10 s_10 6 f_10) cur_10) = true := by decide +kernel
theorem nj_10_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 43 (dagTraceF m_10 s_10 6 f_10) cur_10) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_10_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_10_1 h1 h2)
theorem nc_10 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 43 (dagTraceF m_10 s_10 6 f_10) cur_10) i = true := nj_10_1
theorem lb_10 : LowerBin m_10 s_10 g_10 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xcc00cc00cc00cc
def s_11 : List Nat := [0x44004400440044, 0xc000c000c000c, 0xcc000000cc, 0xcc00cc]
def g_11 : Nat := 0x4004c004c00cc
def ep_11 : Nat := 0x48008000000048000000800000000000000000000400080008000000000000000000000004004000400000
theorem epk_11 : ep_11 = edgePack 0xcc00cc00cc00cc g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_2, s_2, 4, g_2), (m_4, s_4, 4, g_4), (m_7, s_7, 4, g_7)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_0
  · exact lb_2
  · exact lb_4
  · exact lb_7
theorem sub_11 : ∀ b ∈ bds_11, 0xcc00cc00cc00cc &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_11_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0258025f32e093249823c8ed97603b01d04e047003611a46ca44cca6013009424a025012048844021e8ce486c33220ce4070001 0x320018c01a80f93403a746d2a168c07420725409182c7c0e3d0aa53c5181a7c0d3d0697054a41a440d2106903a0f4387240350e18830b5104a141d180a83d001c601c40401205d002a601c40140a07d380e9ada4d0724a89141c82063d691ab25342a9259450aa0814f5826a044e0226810f8387204320218810c0385478260e0d08059529815400320018c0388080340b1805480386018140718014c00a4006400318035010268074e59a528d180e840e4a4d23078f81c7a913d0a9c904d42a620d2d449287128f08c0c3e061e830b838520c22061083080383410163126039009690074002a0014c038802834069803480386018240b18010c008400540029805100506815200610030401a600d200a18060900c9c6a4a2d23019081c7c523a211b038c82a9439460a9d0c4d83a5c152d0e2508118387410360a17050b4283c1c190a09050442820063f071dd08dc0c66053f0a9dc84dc0a660d2f0a95b849c1a46043f0e1dae0dc08660c2f0e159c09c1846141f0e0d8205c2826000f 13 8191 5 31 10 1023 17 131071
def cc_11_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc1f826ccc08891009c92024038832003 0x3d380e9a064e0326818f81c7206320318818c2a29a154984a2855040a7b31350696c0496909a1c49502287104087ad0350616a60941e800e300aa03e4902e9c074d9d2683926148a0e41031ecc8d40a9c054d029f054e40a6405310298054a9e24d284d0e24961143882043d601a85074702b104c0e20019000c6015407c9a038c00a600520 11 2047 5 31 10 1023 17 131071
def cur_11 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_11_1 (Nat.sub p 32)) (cc_11_0 p) (Nat.blt p 32)
def f_11 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 43 bds_11 (dagTraceF m_11 s_11 6 f_11) (cur_11 0) s_11 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_0 : treeBlockF 0 32 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 43 (dagTraceF m_11 s_11 6 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_1 : treeBlockF 32 43 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 43 (dagTraceF m_11 s_11 6 f_11) cur_11) = true := by decide +kernel
theorem nj_11_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 43 (dagTraceF m_11 s_11 6 f_11) cur_11) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_11_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_11_1 h1 h2)
theorem nc_11 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 43 (dagTraceF m_11 s_11 6 f_11) cur_11) i = true := nj_11_1
theorem lb_11 : LowerBin m_11 s_11 g_11 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0xf000f000f000f0
def s_12 : List Nat := [0x50005000500050, 0x30003000300030, 0xf0000000f0, 0xf000f0]
def g_12 : Nat := 0x100070007000f0
def ep_12 : Nat := 0x60008000000060000000800000000000000000000000000000000000100020002000000010004000400000
theorem epk_12 : ep_12 = edgePack 0xf000f000f000f0 g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1), (m_2, s_2, 4, g_2), (m_5, s_5, 4, g_5), (m_8, s_8, 4, g_8)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_1
  · exact lb_2
  · exact lb_5
  · exact lb_8
theorem sub_12 : ∀ b ∈ bds_12, 0xf000f000f000f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_12_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0258025f32e093249823c8ed97603b01d04e047003611a46ca44cca6013009424a025012048844021e8ce486c33220ce4070001 0x320018c01a80f93403a746d2a168c07420725409182c7c0e3d0aa53c5181a7c0d3d0697054a41a440d2106903a0f4387240350e18830b5104a141d180a83d001c601c40401205d002a601c40140a07d380e9ada4d0724a89141c82063d691ab25342a9259450aa0814f5826a044e0226810f8387204320218810c0385478260e0d08059529815400320018c0388080340b1805480386018140718014c00a4006400318035010268074e59a528d180e840e4a4d23078f81c7a913d0a9c904d42a620d2d449287128f08c0c3e061e830b838520c22061083080383410163126039009690074002a0014c038802834069803480386018240b18010c008400540029805100506815200610030401a600d200a18060900c9c6a4a2d23019081c7c523a211b038c82a9439460a9d0c4d83a5c152d0e2508118387410360a17050b4283c1c190a09050442820063f071dd08dc0c66053f0a9dc84dc0a660d2f0a95b849c1a46043f0e1dae0dc08660c2f0e159c09c1846141f0e0d8205c2826000f 13 8191 5 31 10 1023 17 131071
def cc_12_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc1f826ccc08891009c92024038832003 0x3d380e9a064e0326818f81c7206320318818c2a29a154984a2855040a7b31350696c0496909a1c49502287104087ad0350616a60941e800e300aa03e4902e9c074d9d2683926148a0e41031ecc8d40a9c054d029f054e40a6405310298054a9e24d284d0e24961143882043d601a85074702b104c0e20019000c6015407c9a038c00a600520 11 2047 5 31 10 1023 17 131071
def cur_12 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_12_1 (Nat.sub p 32)) (cc_12_0 p) (Nat.blt p 32)
def f_12 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 43 bds_12 (dagTraceF m_12 s_12 6 f_12) (cur_12 0) s_12 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_0 : treeBlockF 0 32 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 43 (dagTraceF m_12 s_12 6 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_1 : treeBlockF 32 43 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 43 (dagTraceF m_12 s_12 6 f_12) cur_12) = true := by decide +kernel
theorem nj_12_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 43 (dagTraceF m_12 s_12 6 f_12) cur_12) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_12_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_12_1 h1 h2)
theorem nc_12 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 43 (dagTraceF m_12 s_12 6 f_12) cur_12) i = true := nj_12_1
theorem lb_12 : LowerBin m_12 s_12 g_12 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xff000000ff0000
def s_13 : List Nat := [0x55000000550000, 0x33000000330000, 0xf0000000f0000, 0xff0000]
def g_13 : Nat := 0x170000007f0000
def ep_13 : Nat := 0x68000000000000000000000000000000000000000600000008000000120000002000000014000000400000
theorem epk_13 : ep_13 = edgePack 0xff000000ff0000 g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3), (m_4, s_4, 4, g_4), (m_5, s_5, 4, g_5), (m_9, s_9, 4, g_9)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_3
  · exact lb_4
  · exact lb_5
  · exact lb_9
theorem sub_13 : ∀ b ∈ bds_13, 0xff000000ff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_13_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0258025f32e093249823c8ed97603b01d04e047003611a46ca44cca6013009424a025012048844021e8ce486c33220ce4070001 0x320018c01a80f93403a746d2a168c07420725409182c7c0e3d0aa53c5181a7c0d3d0697054a41a440d2106903a0f4387240350e18830b5104a141d180a83d001c601c40401205d002a601c40140a07d380e9ada4d0724a89141c82063d691ab25342a9259450aa0814f5826a044e0226810f8387204320218810c0385478260e0d08059529815400320018c0388080340b1805480386018140718014c00a4006400318035010268074e59a528d180e840e4a4d23078f81c7a913d0a9c904d42a620d2d449287128f08c0c3e061e830b838520c22061083080383410163126039009690074002a0014c038802834069803480386018240b18010c008400540029805100506815200610030401a600d200a18060900c9c6a4a2d23019081c7c523a211b038c82a9439460a9d0c4d83a5c152d0e2508118387410360a17050b4283c1c190a09050442820063f071dd08dc0c66053f0a9dc84dc0a660d2f0a95b849c1a46043f0e1dae0dc08660c2f0e159c09c1846141f0e0d8205c2826000f 13 8191 5 31 10 1023 17 131071
def cc_13_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc1f826ccc08891009c92024038832003 0x3d380e9a064e0326818f81c7206320318818c2a29a154984a2855040a7b31350696c0496909a1c49502287104087ad0350616a60941e800e300aa03e4902e9c074d9d2683926148a0e41031ecc8d40a9c054d029f054e40a6405310298054a9e24d284d0e24961143882043d601a85074702b104c0e20019000c6015407c9a038c00a600520 11 2047 5 31 10 1023 17 131071
def cur_13 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_13_1 (Nat.sub p 32)) (cc_13_0 p) (Nat.blt p 32)
def f_13 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 43 bds_13 (dagTraceF m_13 s_13 6 f_13) (cur_13 0) s_13 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_0 : treeBlockF 0 32 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 43 (dagTraceF m_13 s_13 6 f_13) cur_13) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_1 : treeBlockF 32 43 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 43 (dagTraceF m_13 s_13 6 f_13) cur_13) = true := by decide +kernel
theorem nj_13_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 43 (dagTraceF m_13 s_13 6 f_13) cur_13) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_13_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_13_1 h1 h2)
theorem nc_13 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 43 (dagTraceF m_13 s_13 6 f_13) cur_13) i = true := nj_13_1
theorem lb_13 : LowerBin m_13 s_13 g_13 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0xff00ff00000000
def s_14 : List Nat := [0x55005500000000, 0x33003300000000, 0xf000f00000000, 0xff00000000]
def g_14 : Nat := 0x17007f00000000
def ep_14 : Nat := 0x68000000000000000000000000000600080000000000120020000000000014004000000000
theorem epk_14 : ep_14 = edgePack 0xff00ff00000000 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6), (m_7, s_7, 4, g_7), (m_8, s_8, 4, g_8), (m_9, s_9, 4, g_9)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_6
  · exact lb_7
  · exact lb_8
  · exact lb_9
theorem sub_14 : ∀ b ∈ bds_14, 0xff00ff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_14_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0258025f32e093249823c8ed97603b01d04e047003611a46ca44cca6013009424a025012048844021e8ce486c33220ce4070001 0x320018c01a80f93403a746d2a168c07420725409182c7c0e3d0aa53c5181a7c0d3d0697054a41a440d2106903a0f4387240350e18830b5104a141d180a83d001c601c40401205d002a601c40140a07d380e9ada4d0724a89141c82063d691ab25342a9259450aa0814f5826a044e0226810f8387204320218810c0385478260e0d08059529815400320018c0388080340b1805480386018140718014c00a4006400318035010268074e59a528d180e840e4a4d23078f81c7a913d0a9c904d42a620d2d449287128f08c0c3e061e830b838520c22061083080383410163126039009690074002a0014c038802834069803480386018240b18010c008400540029805100506815200610030401a600d200a18060900c9c6a4a2d23019081c7c523a211b038c82a9439460a9d0c4d83a5c152d0e2508118387410360a17050b4283c1c190a09050442820063f071dd08dc0c66053f0a9dc84dc0a660d2f0a95b849c1a46043f0e1dae0dc08660c2f0e159c09c1846141f0e0d8205c2826000f 13 8191 5 31 10 1023 17 131071
def cc_14_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc1f826ccc08891009c92024038832003 0x3d380e9a064e0326818f81c7206320318818c2a29a154984a2855040a7b31350696c0496909a1c49502287104087ad0350616a60941e800e300aa03e4902e9c074d9d2683926148a0e41031ecc8d40a9c054d029f054e40a6405310298054a9e24d284d0e24961143882043d601a85074702b104c0e20019000c6015407c9a038c00a600520 11 2047 5 31 10 1023 17 131071
def cur_14 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_14_1 (Nat.sub p 32)) (cc_14_0 p) (Nat.blt p 32)
def f_14 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 43 bds_14 (dagTraceF m_14 s_14 6 f_14) (cur_14 0) s_14 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14_0 : treeBlockF 0 32 (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 43 (dagTraceF m_14 s_14 6 f_14) cur_14) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14_1 : treeBlockF 32 43 (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 43 (dagTraceF m_14 s_14 6 f_14) cur_14) = true := by decide +kernel
theorem nj_14_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 43 (dagTraceF m_14 s_14 6 f_14) cur_14) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_14_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_14_1 h1 h2)
theorem nc_14 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 43 (dagTraceF m_14 s_14 6 f_14) cur_14) i = true := nj_14_1
theorem lb_14 : LowerBin m_14 s_14 g_14 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xff00ff00ff00ff
def s_15 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_15 : Nat := 0x17007f007f00ff
def ep_15 : Nat := 0x68008000000068000000800000000000000000000600080008000000120020002000000014004000400000
theorem epk_15 : ep_15 = edgePack 0xff00ff00ff00ff g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 7, g_10), (m_11, s_11, 7, g_11), (m_12, s_12, 7, g_12), (m_13, s_13, 7, g_13), (m_14, s_14, 7, g_14), (m_5, s_5, 4, g_5), (m_8, s_8, 4, g_8), (m_6, s_6, 4, g_6), (m_9, s_9, 4, g_9), (m_7, s_7, 4, g_7), (m_1, s_1, 4, g_1), (m_2, s_2, 4, g_2), (m_0, s_0, 4, g_0), (m_3, s_3, 4, g_3), (m_4, s_4, 4, g_4)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_10
  · exact lb_11
  · exact lb_12
  · exact lb_13
  · exact lb_14
  · exact lb_5
  · exact lb_8
  · exact lb_6
  · exact lb_9
  · exact lb_7
  · exact lb_1
  · exact lb_2
  · exact lb_0
  · exact lb_3
  · exact lb_4
theorem sub_15 : ∀ b ∈ bds_15, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_15_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb789b780b682b680b601b502b500b481b382a994a980a980a980a980a980a38c9f099f009e029d029d009c819b829b809b019a0290146ec33fde14d600a80001 0x7a5c002a5000d95c00295000392000884800084000282000281001a124017024007920007a4001a13400b92000ba40017134008b4e000b4d01d24d00c245000a3d01c23500794e00294900294200294100294001b12a01912600d84e00284900284200284100284001802a01602601424a01324601214a01114600884a01004600183600883500582e00482200681e003812009a4c002a4000e94c002940003920008838001830002820002810002940002840009134006034009920009a4000913400a92000aa4000613400d34a00c346001a4a00b246008a3e001a3d00a14a00814600993e00293900293200293100293000704a00504600e83e002839002832002831002830000b4f001b4b049347000b43000a4f005a4b04724a046247043246000a43001a3f005a3b04123a04023703c236001a3300094f00694b03814a03714703114600094300193f00693b02d13a02c13702513600193300392f00392e00492b00492900292700392300392200392100392000084f00884b01f04a01e04701504600084300183f00883b00f03a00e03700403600183300282f00282e00482b00482900282700282300282200282100282000281f00281e00381b003819002817002813002812002811002810000c5f001c5b0f0457000c53000b5f006b5b0ee35a0ec3570e8356000b53001b4f006b4b0e634a0e43470df346001b43000a5f002a5b002a5a002a570d7256000a53001a4f002a4b002a4a002a470ce246001a43002a3f004a3e002a3d00095f00895b0c715a0c41570b515600095300194f00894b0ae14a0ab14709914600194300293f00293e00393b00393900293700293300293200293100293000292f00292e00292b00892900292700292300292200292100292000085f00385b00385a00385707505600085300184f00384b00384a00384704a04600184300383f00683e00383b00383900283700383300383200383100383000282f00282d00282b00282a00282700282600382500302400282300381f00481e00381d000c5f001c5b450457000c53000b5f002b5b43c357000b53001b4f002b4b424347001b43000a5f000a5e008a5b41a25a4152573f9256000a53000a52001a4f001a4e008a4b3ef24a3e32473b6246001a43001a42002a3f002a3e008a3b3ac23a399237355236002a33002a3200095f00395b00395a00395731115600095300194f00394b00394a0039472c314600194300293f00393b00393a00393726a13600293300392f00492e00392d00085f00485b00485a0048571bd05600085300184f00484b00484a0048470f104600184300283f00483b00483a00483700203600283300382f00382e00382d00381f00381e00381b004819003813003812003811003810000b4f001b4bd5d347000b43000a4f002a4bd2e247000a43001a3f002a3bcc2237001a3300094f00394bc4c14700094300193f00393bb7013700193300292f00392b9fc12700292300084f00484b8ef04700084300183f00483b73003700183300282f00482b46302700282300381f00481b00101700381300001f 16 65535 7 127 11 2047 24 16777215
def cc_15_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8013f09aa8d406a03501798aa955029894c0a415011e50f007803c018309d24e025111888c044120106503001800c0060030000c 0x4a802440cc9a340d3f695f34607257a9185c7c0e3de8a564518ea7c25391299094c44a61184a6423170f8487224321218890c3b475d23602a30d5146a75c93616970948920743836220c850447cb81e501aa4015003a40545c0e28050802821992418120f4807c8199341ba701d37649b5245031eea8d47a9c1d490ea1075043a81a12ac8931513838921c420e208710110542826c1255e9186a957146069b0d4d45a5c2522882530118883214112726079006a700d300e9017130388014200a0807500388139345c1a134809c813934ada554d181c954a461b1f038f682953146269f074e43a641d310e9842129608c5c3e0e1c870c838621c30911d468da2275093602231111488750036161709088683c1c12 13 8191 5 31 10 1023 17 131071
def cc_15_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xab0aa42a70a942a5028c2a2068028e4a3808e02302890e1c2850a101820a0417f09e8550a90104000d0c2b24ac02908554150024c0024000 0x540481104022102681a5a1480d2401a502c09a5a2480d2401a8c074a058134bc69574d1ae1255b246b22955c5187497069291d2441a48434905304a9808c2e0f8441c8b83211062220c2a1a408830aa4688c512989a4d044340482e902781a0b9209a2893c05045180ba409a4694491280924e04432069300939a2d72456036b5c4d581da701b4ddc4b5ac958752706a491d4841a904352001a3d03474068db511ae5234052b58055814a68294abe28c0a515e0a20193d03274064d8149ad61340925c0a4b6902d4b0560909206104441c81831070520a084440c828110168016961f12a442447a4681a56150aa35144522680e480442c0c054380882c0d014100281060474a08d804a3059450b275204d834970392228074280d83c0c828110b490029006cae04950072402a170242802820050209c490481205b4e0169b14935f12280a3d8846a3653824a48494209282125017895261261509c12124242104841090804c0a840133b24a6848c1652a10a3019360b26a1a4b81c912404a3608c22064140885a38034603a53024a0039201709812100141002810 14 16383 6 63 11 2047 19 524287
def cc_15_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a0a1c3850a0c2810a0017f05f4278153aa4d052054218f063b04e813514cc23108ac627109c0250894023083d40d083400c042820418004 0x7f24c0884080244131547e14479044090340aa40780140aa4079144089300a83079234780347c2447b144080547a0447702403c5e00c5d9735d7235500b4d963450da5e06a590da5206a5106a5000a4d00a4a00a4695245922448f23a8c2360295d0295a8b15602955431540094d0094a0094602945851440293a811360492e0292d048590085108849008417d03a760360382902821088190281104920702586724406a305c1447413406a506d244662343e154641445b134682546c2445d154631443d134510445a24403a30704583a24459234069406f13406b40581240ea30331240eb506d344682546c244321345712403b4006a380994c0384003a400384006a40621346934a683466724a6624606a3e03a3903a3203a3103a300294a611460993e0293d5504a500460b83e03839038320383103830069406212406930621344f0343e354643445d25463244611244e04405a4c049400e93c04840 14 16383 6 63 11 2047 20 1048575
def cc_15_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x99025c2970254281517645c055c551193444d013403950e013704c853008b822818904220880220007821c08292080820006080060000000 0x2a40029400a94078034a034a9f3469e24a9d24602a3e08a3902a3202a3102a309c14a9b1460e92e029290292202921029200384a770460982e0382daa45aa945601b5aa835608b4e01b4da725aa52560ea4e02a4902a4202a4102a400295aa2156a114e029490294202941029400193d0193a01936029359a1340492e0292d0385a760560984e0384d0281d0281a028160381504014049309325406a409123889154981448e2548d2348415444144831347c03403c5006a480795c0385006b4e03b4903b4203b4103b409424d8e2459323d6d2350794e0294d0292a821260a84e038490384203841038408002a7b0268824403b409135c2f25487244069509014403b40038400da30271340db508e344662548d244261548614405b5c049500d94c04850088307f02806930881288823c069300da30621348a24d842458923d642350d93e069390d93206931069308712a861260a84e088490a84208841088407e02a7a026088407902458134780143e354843445b254832448214477024 14 16383 6 63 11 2047 20 1048575
def cc_15_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xa80ea00a802a00a60a494900a3828819924630584260056c55a055c33978dc2331098d2210745181458214083c50d082c205180830200002 0x2b5c08b480783c0ba304f01402b4e08b4902b4202b4102b40bd24db8245bc23da42350d93e02939029320293102930bb12aba1260783e0383d0382a4e02608b404d0240ba301a0240bb50b83449d254b7244190344c02408c5e00c5dc335da935500b4dc23450da5e02a5902a5202a5102a50c123abf236be15e029590295202951029500094d0094a0094602945b91440293ab61360492e0292d0785e0385d0383a4b0360281d0281a0281603815150141213480144111247f144b235c131547e14408850b004402b4002950b014410014b435ab335602a5ab125601a4a01a4604a3e02a3d0395a7d1560194d039450292d0292a02926039250f1240885aaf05601846088450683e038320282e088290282202821028200381a01816029380983c02b4002a30089480983c0eb5c02b50ad25c02a50ac24408948019400293008928029200985c038300e024029589e144029300d01402a5002950a41449d1340c014a62449f154a31447c0440b0149c234070240aa30060140ab50a62449b1247b0440501402b40029400aa30090340ab50a43449f254a3244080547a04402a4c08a380982c08a4079034 14 16383 6 63 11 2047 20 1048575
def cc_15_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xdd07605d21b3c3cd0b205c4126aa99065058e1a206850e0c27e15e8450a93c14d093014715181430c95e23087c4123438409141c20508005 0x4830bd15408940b21388a054de044da234a4154a3134640544404463034bb1442f054870446204427034da244ba14426054860446102405b5c04950048500a84c02c5e00c5ddd35dd435500b4ddc34504a5900a5106a4900a41db23ad92360a95e089590a95208951089500094d0094a00946c5145b9144b113aa21360292e029220385d0385ad805603855430540084d0084a0084603845850440383a600360682e038220481e0381d04820cb158a0144089305e044d603408950b81449f1343e054840445d034d12449d154b71445b054830443d0349c1343a044590345804433024d12449b12482044320345702405a4c04940048400b83cd545ad445601b5ad335602b4e01b4dd225ad025604a4901a4106a3901a31ca15ab61560b94e089490b94208941089400193d0193a01936ac1359a1340292e029220385a810560384d0384acf046038453c0440183d0183a0183603835560340682e038220481e0381d22134551342112454144cb458231445313408840c903402a3002940c913420014cd34acc34600a5a00a5602a4aca24604a3e02a3d0095d039550394a521460292d0292a02926039251f12400856088550884ac80460683e038320282e088290282202821028200381a00816029480784c02c5002a40089580784c0db6c02b60c626c02a60c525408958009500293008928029200786c038301e024bc15402940029381d014c0234b8154b7134510341c014bb244180240ba30170140bb50c0244ba1445002416014 14 16383 6 63 11 2047 20 1048575
def cc_15_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xbb12bb00bb00ba02b883b782b682b601b502b481b382b1059c2a6d5e62956103521e51024a8d48844605448332a43103221e21021a8d18841605138512030024 0x831a5414d1a0849503246808a53fc5181325c0592904c910164840b240fb04a7a02302e0f8110720b832044188220c1f8690088307e91a084511f6268f50440b81201e901ee068079207a8a23dc050114600ba407a91a3e4911f0248f60440b01a3d0092368b51a45600dad464d580969c01b4d8b12d44c9581349c05a4904d210169040b48001a3d00d1d0068da2446b0d234014ad4205580529a0294a838a300a5144a2880193d00c9d0064d80526afe13401c9700a4b5f40b4f305601c2480610411072018310241480a08411032028110062f82716f768b5b9457db22b00314c016be01b5b00dad006d5f646ac00b5300da7812d380369a00a5f0152debc95c014a609a4fd612680a92f5448edf245015218068fc0347a01a3b00d1be848d4034660095f044ade6c56b302af8c156004a980653c0329c0394b01ca480651c032860194200ca08065000327e0193e00c9d8224e40326e0193300c990064c4032600292f04495e144ab0424f701260149180217c070b60385a01c2bd40158010a60384f04c2700e12c070920184701c2180e108070820384000c1f8060f4030760183a00c1b8060d80706b1d03400c1980a0bc070560382a01c13bc8098050460381f0240f00e074018a006b68711b23a8d51c268802a686a132370951a648808968548b230855150288029300149000e1a0e40c8960543882200e0c092048038403781a0e4090016ba02b55015a5348d18014ac06a55035253bc9180547400a365a0a529c51811252029210042d002158070946e0460141e80a0e80506c038351c01a01a0b8070520382201c1080e0800903c0381d01d2c01e5700d6b000b5003d3602a5b0072c002930014903b41b0070c0950540341e00e0c06e0489405401c2000e0e06c048d12345309a1b4150d80683502401e2e01ad300f29806c5e0062ebacd75c46aa00b4d751a281e978054ba02a3a6811b02a578072b20395201ca880e54166274a51367482f00e164070a40385101c28002134010940084601c22a48110070746b0360141680a0a80504c03825188120120780703a03850480220b8090056b4db35600da680ad140d4b4e725600d2301a9140547401a36668ad304558112520292101c2d23c15803094018460141e80a0e80506c038351681a01a0b8070520382201c1080e0800903c0381d01d240265300d69001b4004d2e02e570072a00293001490394170070a06a0440341e00e0c058048038583482200e0c0560480395001c28238110d00682a0246d122300510cc0a88d0441481200ed300d4780993c71a2d389158036b4e1356035a7006d34054b4d925604d2700a935982b4bf15605ca700e524072840394101ca000e169180ace004e01c2480e108070820384000c1e8060e80306c038353281a00a0b4050540282601c128940900903c0381d 16 65535 7 127 11 2047 21 2097151
def cc_15_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e28b70d680aa854f0c9219200a381420a8008f811c0634086800c811900300438506810d0019022e0844306840b0412081c10282050006080808002 0x24e695263469292549091a462952214600c9f01a4e4032640193100c980064b80b2520192200c90806480050951f0460440f00a0740169e0eb4ba71a5534d1e9668c00b430052782692e9249548247a312300290c0747e03a3e0251d8128e40346e03a3301d1900e8c4074600094f014a5d0c51c012860e93f9f89e80a4ee7c26f0d135014998264be7425a0292b9c893994494052460084f04425cd412a6808f2f046004218060fc0307c0483b0241c8060dc030660183200c188060c00305e0182e01c1580e0a40304e0182300c11006084030400281f0440dca406a5002f1e0160140980e482304b10f24402d184105123826805a508a9224388d0542a90c1448189a4409522848905154858a20a44d1f20890224402518461160504890123402ca045c4d00b6810012404d1809c490136a1153448812a4509104c268ff124025a00168e01d29804840025200121000b4810a134889a5440d1a1e4950e24602d1f0128e40946404a310251800a52a1228c0e93e0149ebf4129f008c0b83e0241c8120c8090620483002ca04284900b2610a1347b81a0a8d52186890525485922424491ec08806a4c01ca00264f007080fc04804410022101ea0690214802c90016502002690224802c900168c01328100134 15 32767 7 127 11 2047 21 2097151
def cc_15_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe9be0be0be0a6c9499409409407cc6a96a06626606603f43e03e03e03e03e026c1491401021000c20c0082061041002 0x2e4c0264001e300753c0153005c4c0244000c3000c209eb4a9e34604e4a9da4602e3e0263204d26015259b84a9804602c2900c210374c01f4001e3004d2c0152005c4c01c4000c3000c209c13d7e9359b92d2a92500446044450643e0243204c2e01c220441a9b01603f5c00f5006e5c00e5001e30044480044000c3000c207b824278140474e0074d03e4e00e4900e4200e4100e4006d4e00d4900d4200d4100d409984d910450043d990359882d7c0259801d280159734a96b469624a95a460444a9504605c3e0243204c2e01c22014160441501f400364800e4002e3800e3000c4000c300441801410035409083402d409003400e4000d400343002c3090a3490134 12 4095 5 31 10 1023 20 1048575
def cc_15_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xb60ad80b01ac00b002b82ab0ea42a70a942a4068c1a10a70572a9c8066317495d012544900f4c3424d0020507821c083100c003000c0000c 0x8009a54c052206a95f344af1223fc552ba28952014ad0a6022102b66892d254ac922016502a60480c940aa022550512422680883002c185508d2a6269573449312a558912aa0895202401e2f0031741b6bc09b5906da9026d44136a000b4d005a5002d1ade68b6d34400d2e80696ad84ac01a55a592a0029340149400a4600d22da89100947c01a3db30aec4c5540129b65145b009ea304d40325b5c1250242c802144110920084101c1c8060c41105201821ac00d5440580148c0ea4503d1f00e8ca7a27a6713507496d3c4940f052018219700d49c0581d69000b4006d2e012940074600c85c024280060c0030400eb4e005a68369380949204a42025208129029829b101450049ed144d67825a66125064270121240908404841024204b406a4c02c00a4604d228368f8094654213d8789a8264b69424a0882900c10cb006a4a02c07b5c01da80269200148003a300642e00e140030600182004da7002d340f49c03a4901d2100e904074814714d340a28024f68826b4112d87092832138070920384201c2080e1025603524016310924840521424920014075ac440d528a68809a583412a51091007460009408489a184490110b122054990220060c0030411f014a11a5504d181d495402460351f00e8c81d24c029259c0254c41180d05201821 14 16383 6 63 11 2047 21 2097151
def cc_15_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a1260293164038e0a30287161c0850a140830a0c08109b5449911444500c542d10ac21948640170858111142c6090820108001c10214002 0x36b17323400c9848c0d00368001a3000da8006942fa48972124910120064f0112500681c02ca04800901928121044bd1a25d8952f2489550448f812022502a806805940a981a006900032817734abb1a35d492ae848d7314ab90a30064f8112720193200c988064c00325c0592900c91006484032400384aa902301a0780703b8145ac022b006d6afe6ac04b4e00da6df896af84ac01a4e02d248069080348201a4000d1f5ec8e40346401a3100d1800a56af02ac0193d00c9d0064d80526b711340449700a4b4070b55105600c1e8060e80306c038358f01a01a0b80705a03c5004da401e970070a009b4e01da480ed080768203b4003d27006936dc29a8e145b489ec544d40325b5e1250642700e124070840384101c2056c06aae02c0eb5c02528036930090a008840ad00c0368f8134720da3204d188268c2d629b5f145b409ec504d6c825a8d1250642702212419084088410442056406aac02c09a30b1096012902d26a809b40b412a59c912c22788e354af92a5149110c2695d124aa80a0268c2c427803b40b11224f0d52c868809a50b19225845701108154014 14 16383 6 63 11 2047 21 2097151
def cc_15_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0173c1cc0eb9eac0aa049b36603980211484020047b15ec07909dc27509bc64b9128148091c142150413e0c81e1e086840d342c20614006 0x19f4587e8a23ec490110819d02400c980068c33a26936034005ad002d580969c01b4dd0126b309140347b9e235004ae80e5540327a0193a00c9b00e4d66a2680392a7d093002158110aa0984e01c210060f8110720183200c188060c0110559c02601c0d002058032900784c00e28006d00112b00784c06e36007183346d801b60cc9aa022560012a0019400449c0064c00f0d8038409a01a006d70116900783c00da7022d240368401b4100da00368f80347201a3200d188068c32c29b8f145ca09edf44d72225ac012503c1f00e0f407034f9016ca12a0069000325933024c792a2e84d31c249320247b00a644d126006808b407a80a02e8c1ee0480bb50c79a25c85531c288f80347a00a023178018ba0db5e00dac806d48036a201b50cb92f006964034a401a5100d280029340149400a4600d22e549100947c01a3dc98aedf05540129b92145c809eafc4d40325b8d12503c2f00e1740305a0182a00c1300e0965e0480381a7980b4b0512b62892b134ad09a6249725a2a9591440442861c1100368001a50c39224a8093168b58a45600dad620d580969c01b4d00d1e80a8d4072b55815600c9e8064e80326c039359489a00a4b40724a0885ac302b026138070840183e0441c8060c8030620183001413022094070340281600c9401a0b00348001a30044a401a0b00b6b001b50c21a4006d030648801950044a4006500112500292001c284a01100d0797514492822016942f428974134ab8224900d0194a17d244bb0aa5e45124c0a956044 14 16383 6 63 11 2047 21 2097151
def cc_15_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xc62a975e9583869e85827f0d7d047b8369a46901668564844faa4d054a063f953e033c832d9e2c82260d2581230520061e831c051b0218061604012a00810001 0x1317800c5d780d751a355002d35df34501e97805a5901e94805a5101694000a4d00292800a46778915db2447608e9d523600a5740295a750558029550c45500094d0025280094600a515ce14400a4e9ca13600e4b80292d00e16400851022124008417180e9bf0360120a4028210220640281100317c04c5e00317407b5f9a0d7401b5b998d5db6355006d4c00b4f002d3400b4b002d1e62345002d0c07a5f97c97402a5b97495ce825500a94c00a4f00293400a4b00291e5824500290c01a3f00a8ee542370068cc0095f0025780395b00e5640095700254c009520025440095000253c0094e00252c0894900251c00943002508009410025000193f0224ee4e13a92c4de3f1360064cc0292f0224ae3912a8d849e2712600a48c0385f01e1780385b00e1640085700e14c0385200e1440385000213c0084d00212c0084a00211c0084600e1160204400210c0183f00e0ec0383a00e0dde20360060cc0282f00e0ac0382a00e09dbe02600a08c0381f0120780381d5281100383047009000c5d00715400b56026d5401b4a002d1801a4d69891409a3d6f08d4089390064c58b12a6044980085a0021580184d0061280184600e115490440260f80383900e0c80383100e0c00382a46c0980481e00e07403b5801e97009c5800314007b6c0325b003960006500019306e81b0038605bc1500984c00e1014803400e1416e04451c0d00382800f17009b4c01e93009c5e00317407b5e006d75b825d38895400a4d6c491401a3d6948d40c95e00e5640395200e544039506284a9801266dc1780385900e1480385100e1400084d0021280084600e1156d0440060f40183a0060d8038355180d00382a4680980481e00e07404840022541961446244a1b50545ac1100eb5c0129400485003213001c5e00317404b59002d4409b49002d05b425d69c95400a4d6c0915ae23d3848d40c95e0225640c952022544089500025340094a002519991456545100193e0064c98812a5fc4980385d00e169b305600e1554b0540021340084a002118038455a81100983e00e0c80382a4640980481e00e075a42345e8491150445100d10c0243688d17d1445e4491450544501110b0240271a0e24646c515001b6869cd91b0354002940d924468c8d0089685f059192154006500019305e04900386844c1916505400e10143034420091911444f01516404400e141630444ec0d001c5a6b915809b5a6b4d5801b4a006d1801a4a00691809a3600a8d5a015a640558059390064c40385a5801580184d0061280184600e1153a0440260f80383900e0c80383100e0c00282a00a0980481e00e07403b4801a93006b5c02693002a4002e57003950006500019306ac17003850026130038404e40d1070240120819f1580224c1771246a40d1060240225418f1445d84911005457c111050245d44910f044410091a42445d04915e0444380d1030244000d10a02469091172154638510ff054574111090340129000e94c0121000b83c6a1169a7456698d69a5356012d2402b4100a969a325600693801a4d0268f802a326785698d15602e5380894902e508089410225000193e0064c80292d00a4a80292660c4957112400e1695c05600e1340384a688118038454341100983e00e0c80282d00a0a80282600e094fe0240120780381d4dc510fc124 16 65535 7 127 11 2047 22 4194303
def cc_15_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xc24c20c209b49819618c58828427867046c26826806426023d23823803422862802802421e31a21621221010e10a2005 0x4c5002d24036570090a005b4e025a4812d080968204b40ee926f5c917b847b1523506ca700a53405255cb126054270121240908404841024207240ab8804dd1244025a0768d70684a9d024402ca8764510096800484003d180cc4d00f6a1d73448712a758910642a9cf144035ae00e5400f29803850044187200a00b261d1128e891e0164c00f4610a134e9926f34917a447b0c23503c9f0164e40f2640593102c987404ab9e24c0a84e0442482a1081108208840e381570c09811081c20248009a704050546a9cd3448192a73091396289c0024e41260221039248811154e38a27081100c06809a40e080a02a903842880893004c187088d382069c5244e20a201415386089c0024 12 4095 5 31 11 2047 21 2097151
def cc_15_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xfe27d0b5a5ac0d21680718b746b615a06d01641a82d20a8054009434a025012028a1c30a084fc27c0bd05d84d851950b0430a006 0x9b5c00e94007a4c00e140088407b006007a3e03a8e407a3203a8c407a307f4535f11457e84f46c1357d84b5d61250321380884903210808841022101eb01a7a005807a307d04b003a407ecd5007b407e8951f92447cc4f1d73547c49514424473c4d1ef12479c05007a307d04f004b407d0911413547d8d1007a507d4911f315c022101e60141604d1e50141a0d51f13447c0910571547bc511e40147b0530088407b4d112b2547ac910069407940900c940798111e61444804d00883001a0c1e62347944d1e9344490951e824479c111e402401317800c5d01ed780eb5901ed480eb5101ed4000b4d002d2800b46804d15ff34400697401a5a7f895801a5551895000a4d00292800a46006915fc24400e8f801a3d7e05746b155002535f71457c84f5d51350064b5ee12500e16400851022124008410120e4018310220a4018217a8069e301600e4c1dc254016901da238748551e114475c951d6234734550351447304d1c5034 13 8191 6 63 11 2047 22 4194303
def cc_15_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xe119b0276006c00cc198626cc85980b30166029c64f099e013c027804e028829100220044007c18e625cc039807300e209bc12d94188628105000014 0x6b4e00ed0a2024d5a49140da3d87c8d40d93600a4d4068390020c61702a84809805b5c012d4003b400365300294002a1700485000210000830016d3804b42870935fb24501e8f61b23501e4d8029350160e4008318580aa1102601b17003c5000ed000793c00a4c00a85c00e140008400020c003c50036d71d735401ed308e3447c09515e24472c5508214400648000850002100088388140d20f0248100521714d7245161613d2004d40c84e0121080783e00e0c8018260220940881a85405803c50026d6000b5003ad2000b40002140008400220a0018207041107803400293809a4900290800a4100290000a3e03a8e400a320028c400a300224b80192d848135c40458440f47b0358400b6050250060760f015834935ed2458308f55b23502a1380484201e0f8038320220aa0b02600a0580881500f14006a5800294005a48002900008500021000881800a04000a400028c1e514454c4d20824d7a49160723d55c8d40094e01a52400942002504009400024f8059390024c8009310024c20612a8144980282a8100980881e00a07403b4f00ed3804b4b012d2400b4700ed0c03b4200ed0403b4003693e2524d00692e242477fc91401a4301e8fe2223d0068ee212375b48d401a3303653e1e14d00a52e1d14776c5140294301e4fe1a13d00a4ee191372484d4029330064bc0292b86049c0192300213c0084e01212c0484900211c00843002108008410021000083f0020f80383b00e0e4008370020cc008320020c4008300060bc0882b8500aa130278380980182300a07c0881b82806a0901780c058028130131400eb480369700485003ad3804b49012d0804b41012d000da4e0069360014d75c515fb13d1b44d40192d7c04940c84e01212404842012104048407b4069e9016 15 32767 7 127 11 2047 22 4194303
def cc_15_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe06f41b816dc1b40e59e940a40483360427b19e037411c826d15b406d01b406b095d455094c24e14aa42a0078c152454009300090000000 0x20c1547b04923d25c7b4551eb1340221423b03400290000b408ec9120b04401317800c5d8f8d758a355002d363c34500293402a450025340094a002518039458285100393a7a84d80292d00e4940785e00e1480084e02212400842002104008400220ea3a03600a0980882500e068028160024a00682c00294000a400225600682c016da000b608e0d6000b508dc95000960022560009500224a00292000e1820905401a0f22e15481c1500ca508c48d22a1548a44d1e90547a00d00093c0224a00681c002d322d2440025020604400290000a30002d4000b408c49122c14481411000a400028c22f24d8a89162e23d5e88d40094e02252400942002504009400024f8059390024c8009310024c22d12a8b04980382a79c0980681e00e074089407980900c9407941122a3445d095229244810111e402401317800c5d8d4d7580355002d363434500297805a5900294800a5100294000a4e8cc92400a4200290400a408c88ea302360025340094a002518029458ac5100293a8a04d80892e00a4b40084d0021280084600e1160304400e0e9e303601a0b80382d01ed3803b420368d801a35870534931450364f6261350220e40083183406a0801603ad7004b5000ed000da4c0069000c85c012140008400020c00db4e012d0807a360068d62014d7705140793d88c4d4088390020c60c01a81c05809c5c00f14003b4001e8f001a300321700385000210000830 14 16383 6 63 11 2047 22 4194303
def cc_15_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xf70ba8de907905e10f744b3aab46a71a8468c562c18a06145840604363798425d1140d4d0d3403950e403708c463100b442b08a422414024 0x3c5801ad7006c6c01e97002a5002a5b003960002540009409781b00386001e17003850864111d40240120c0089409484e22f124970111d30248b8491dc05474809004b500365700485002a13004c5900b1465b35d95cd565a34d6c4d1400a5e00297407a4e00a90802a3a9548d80a95e0225640a95202254408950002538009429444ea4513600a4b40292a00a49a371258ac4900385d00e16a5905600e155db05401e1380384200e0e9f703600a0b40282a00a098038257380900481e00e074089509084d22a12475c151f1034734090d12448c44d2291247c0151d6034730091a42448b04d24112472c151cf0347bc09007c6c38919000c5c95d151a5364958d50d026495495001a3000258000950022522301449004d22812400e1821805400e121d50447b80d1ca024858551c8124948d71c915471c49008850940090009400029025014485411004c5e00317400b4d006d165325d2cc95400a4d9449140094d0025280094600e516141440064f40393500e4a9c612601e178038520021380884900210800841002100018360220d40882a93c0980381a006058009380260f000b50002d00089580260f00ec680031824d4580031424c35400258008958002540089380064c00386084c1500984c00293008a380260b000a4e02292400a4200290400a400028f80ea390028c800a310028c24914d9085164713d2984d64412d8c44940982e00e0b40381a71405a472548441500ab509089522c134904491c405470c052443440029000094c84011008a407080500a9407041124234426c5524114483c111c001401317800c5d002d780eb59002d4800b51002d4000b4e928d2400b42002d0400b4000293400a4a00291801a4592091008a3e0068f64615d2945540094d9145164313d8c04d40192d9004940084d0021280084600e1160e0440260f80383d00e069bf016 14 16383 6 63 11 2047 22 4194303
def cc_15_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa84a40da2049f859d059c029b0298859782968293869203920091029100900290008f0285147324445e4283339e32822c0d2b8129052704122a10830f03001e 0x2b4000a8c00894803a0f009b5c00ad427f25c00a9427e2440225200194000a4c00892800a4800e85c0120c00e02400a5627014400a4c00d01400a940029509d85126f134030052782449c4552751447141100b0149b88d00a0240268c009014026d42782449b4491c404402005002b4000a5000aa300180d00ab509d8d12712549d49100505470c11002a4c0228e00e82c022901c203400a90002940026501c10349c8d2a713469c092a6f24600a8f808a3900a8c802a3100a8c26e14a9b45180992e00a4a40292200a48402920012129c004603a0b80482d9f116a7b456006d6a7a356022d3801b4d9e496a7725602693802a4900a90802a4100a9000295a9d055a7314e00a5240294200a504029400064f40193a0064d8029359b04d00392e00a4b40485a6fc1580e84e0121340281d00a068028160120540401400317c01c5bb0915c00c53002d7c05b5bb00d6abe357ae8d5800b53006d3c05b4bae0d2ab6347ac4d1801b4300297c02a5b00a96802a57aa495800a5300693c02a4b00a92802a47a8091801a4300a8fc03a3e00a8f40095f02256e9915aa5855e8715600254c0194f02252e8014a9f451e6b14600650c0293f00a4f80493b0124e40293700a4cc0293200a4c40293000a4bc0292e00a4ac0892900a49c0292300a4880292100a4800085f01216c0485a01215dbe05600214c0184f01212c0484a01211cf204600610c0483f0160f80483b0120e4028370120cc048320120c40483000a0bc0282d00a0ac0282a00a09c028260120940302400a08c0381f00e0780381d88c1500384078409000c5a00315800b5a002d5807b46006d1400a5d96895407a4d9a4914089490025063e12a8d44980085d0021680085600e1562205401e1380384900e1080384100e1000183a0060d80382a7800980481e00e07403c58026d7009c6c01ed7001b500325b0039600025400094099c1b00386001e17003850884111fe034012100089509244d23d128994151fd034012d400da5c0121400c84c01316401c51002d7800b5d01ed3801b4299097657255984934ea2450068f65623503257808959032548089510225400094e0025080193d0064e8019369304d6481348f04aa3412600e1740385a98c158038557fc1500784e00e1080183d0060e80183600e0d5fc03400e0a9df0260120780381d91c4d1fb0547e80d00385086c111f903400316800c56002d766135501ed366034500296800a5601e91802a450165240094194c4ea461360021740085a002158038558681500784e00e1240384200e1040384000e0e9f803600a0a8028260120780381d 16 65535 7 127 11 2047 22 4194303
def cc_15_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xc10b001bb16e81b70e65e970a4c486360847d15ec27909d05710dc407101c406f096d459095c25118b642c04a82290490523048030278002 0xfd03408c090fc044a7516008940a6c4d0210443ec0d002a3000a5029b1340800529f34aa78d1800a5a00295802a4aa7091803a3e00a8f4009560225540894aa685180593e0124c80292e0224a40292200a4840292000217404855012128fa04600a0b40282a00a0980482507c0900381d0020540294803613002c5000a9000895803613007b6c00ad829826c00a982972540225600095000a4c00892800a4800d86c0120c01e024a385500294000a4e01d014a488d28a154a244d0f90340700528d24406c09007a3006805007b50a489128c1443e00901901400ad7008b480360f007a303dc05002b4e022d2402b4200ad0402b40a3c9368a245a388f67623501e4f80293900a4c80293100a4c28d12aa304980d83e0120f40482a3d809808b403d40900ba3005c0900bb50a28d126f254a24910160343d009008c5e0031769535d9ecd5400b4da50d1407a5e00a96402a5200a94402a50a4c8ea91236a405780295900a5480295100a5400094d0025280094600a5168b14400a4ea8813600e4b80292d0361780485d0120e8f303600a0740281a00a0580481505405014034724110130247201128435c02254282144044151c704400ad0002950a0851010014a18d6a8535600a96a8325600692801a4600e8f802a3d02256a81156006518089450164f80493200a4b80892900a4880292100a4800485a7181580184d0121140282d00a0a8028260120940f02400e0740181500a4e00e83c 14 16383 6 63 11 2047 22 4194303
def cc_15_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x921b2012362c6037a48f10da6f3442621ac011762ad8559868f911c0a245418c800cfc11e453a884ba894091451f8c39186c18d02178a2b100350001 0x5b58002d400da6c02a5b00496000a4c002920afc1b0048607781500583c0120c046024774150048400120e045024a8c8d2781344541511403411009004c5c016d300d94c01717800c5daf4d76b4355002d36bc34503697802a5d00a8eaa223602a57804959012548049510125428513a9dc4dabb05e01216404852012144048500021340084a0021180484576c1100483a44c0d80282d00a0a8028260120944302400e0780381d012141d904410809002b5aab4d5801b4d00ad1405a5aae495801a4601691402a3a0068da9f15aa4c5580892900a4840485a7601580184a0061180283d00a0e8028360120d4410340160b804829012088048210120800381e00e07404a4803a53005b48006d000ea5c02e5700495000a4c002920adc170048504481100583c0120c040024012161110440120c03f0240125400485075c111100340f8092ac244a485110e0547581103d024012d3005a3c03a4f2b545aad115801b5aaccd5805b4e006d3402a5aaac9580ea4e00a9369e15aa445580b94e0125240494201250404940012169d5056ac813804849012108048410121000183d0060e8018360120d50d03400a0b40282a00a098048250f00900381e00e07403830a3c55008940a104e1d3054ac0112ac2349d8552751344301503504442c0d28d1440d0151d004442811033034ab09128c1440c8151cf04442409006b5c00e5400385002a13002c5e003176af35da98d5400b4dab8d1403a5900294405a49002906ad23aaac8d80a95e0225640a952022544089500025340094a00251a97145a2c5128313a9d04d80292e00a4880485d01216aaa056012154310540021340084a002118048457381100483a4200d80582e0120880381e00e07403820a74562721440224c106044aa00d008950a28512711340a8151cd0444140d2a32449bc5528914440c151cc0440a40d26e1340a01110103440011027024a8c9126d12472c110260343fc09006a4c00e5000384002e0f2a745aa9915801b5aa94d5802b4e006d36a425aa8895803a4900690405a390068c69c15aa205580b94e0225240b942022504089400064f40193a0064da7e1359b04d00292e00a4880485a7281580484d01212aa1046012114250440060f40183a0060d8048353f80d00582e0120880381e00e07424034 15 32767 6 63 11 2047 22 4194303
def cc_15_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x99829901968596019483859e848282847c0d7b02788575867384728270056e836d826c826a056a00690269006802680067025d144b241c5e11951003011e0002 0x1ed0444b40d1ec034b7497008950b6c5112b0547ac11001b40006942db2444a8092df45ab7915801b5ab70d5803b4e006d3401a3d00a8d40895ab685580b94e0125080193e0224e4019320064c40193000a49808925012169ea0560060f40183a0060d8048354a40d00282d0120940381d00a054019280160b001a400068c0089480160b006b58006d42d8348006d02d7244006540089480065000892800a480048504a01100583cb245112704401a942ce144b204d1e90444980d00ca50b44912ca154b34511240547a011001b58b1c8d00193048c0d001b400068c001b50006942d1244b18491220240064f008928016070069404840900c940480112ce344b28952cd24479c1111f024022501e603401a501e503400690001940b2cd2aca346b2492ac8246b1c52ac61460064f8089390064c8019310064c00192e01a4a40192200648401920012129e40460160780481db5516ad4456006d6ad335600ed3801b4db4896ad025600693806a4900690801a4100690001a3eb3c8e401a320068c401a3000a56acc1560064f40193a0064d802935b144d00892e00a4b40485a78c1580183d0060e8018360120d51e0340160b80482d00317c0ec5bc3d16b0d457c2915800c53002d7c01b5b006d6801b57c18d5800b53006d3c03b4e006d3400a5f00a96f0325700294c0ea4fc0093402a4bbf891eb124500a90c01a3f0068f401a3b0068def52350068cc0095f02256eef15abb055ee015600254c0194f0065380494b0125240194700650c01942006504019400064fc0193e0064ec089390064dc019330064c8019310064c00292f0224aed912ab5849ec412600a48c0085f01216c0485a01215de205600214c0484f03a1380484b0121240184701210c04842012104048400060fc0183d0060ec0183a0060dc018360120d51d0340060cc0282f0120ac0482a01209c4a02600a08c0381f00e0780381d00314005b68ad0d92bc354accd1002a68a98992ae254a94910089689ec592941549e85100293000a48004868468191df054464110048301240900484045c0d048024002d7402b5500ad2aa434600295805a5501692ac124600a8e800a36a1852a7914601e4a402921002168008560121291604600a0f40283a00a0d80483511c0d00582e0120a4048220120840482000e0780381d0129600d95c 16 65535 7 127 11 2047 22 4194303
def cc_15_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xd737581d1172c6c80f0c5c10aec6b71236a8c062c18616141820d91e620978451353834e00e943a00d843114c402f08b422b089460190001 0x16d700ea4c00a9000b95c012540019400064c2ff05c0121400e84c0121013e03417c09003820bcc56008930b2c492fd03417809008950b8c512ca1241a0151f1044174092c912419c1105c024be0912c81247c01106603416c09058034188092f8244b18552e214415c151ef0441840d003a400265300384002e0f2fc45abed15afa35abe4d5803b4900ad0402a5abdc95801a4e0069340ea3e00a8caf215ab845580b94e0225240b942022504089400064f80193200a4b40292a00a49ad7125b144900485a7b81580484d01212af60460121146504403a0f80483200a0b40282a00a098048251580900381e00e07538044150092f3458022502f1124154110530240064c001a30bc44d136034002d6800b5600ed3801b4dbd09369e2450068f6f223500255808955032538049420064f8089390064c8019310064c00892abc04980085d0121540183d0060e8018360120d5350340120a85202600e074008150065200d84c00714001b400225600d84c01f1b001c60bb8db001b60bb4d5008958002540019400224e0019300361b0048404d00d001b5c022d200d83c006d3808b49006d0801b41006d0007a3e0068e401a320068c401a30ba8536e3145ba04f6d1135b944b6921250360f80483d01206851016ba095001a400064b133024b8c9528c134b8849132024138052e53444c40d008b401340500ba3013c0900bb50b8cd12c6154b885105003413005008c5e00317407b5e006d6401b52006d4401b50bac97801a5900694801a5100694000a4d00292800a46006916e924400e8f801a3db9c576d0155002536e6145b904f6911350064b6e11250361780485d0060b40182a006098048254bc0900481a12c0592e044 14 16383 6 63 11 2047 22 4194303
def cc_15_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xc083be84bd82bb05bb00bb00bb00ba02b014af02ae02ab8599a46ade69035a1e5902528d50844f033d243c813a053804232a20851d86131511831003011e0002 0x24f00892801607000b4cc609100094081811000a400028c000b50002d031c244c5c5120504400290000a30c6893715245c648f6ce23500253808949002508009410025000093e01a4e4009320024c400930c604ab171260120a9550260160780481d0225015402403250153044c54d12c8254c509120404454809003c5e0031772035db50d5400b4dc7cd1400a5e01a96400a5200294400a5000293b1e24900290800a410029031d23ac6c8d80094d0025280094600a5171614400a4eb131360224b80292d0021340084a0021180484580c1100483a5440d80582e0120b400c5f00f17800c5d036d7f5335d006d6f51357c28d5401b53002d3c00b4d002d2c00b47d34d1400b4303697f4a25d00a96f48257ae895402a5300293c00a4d00292c00a47d0c91400a430068fc02a3bcfc8dc01a3300257c0095e01256c0495900255c00953002548009510025400094f0025380094b0225240094700250c00942002504009400064fc0893bce44eb36137ca84d80193300a4bc0892bc904ab21127c484980292301217c0d85e01216c0485900215c04853012148048510121400084f0021340084b0021280084700211804845808110008430060fc0483b0120e8048375400d80183300a0bc0482b0120a8048271d40980282300e07c0381e00e0754f0440120c07402400317401c55002d580eb55006d2800b46006936fa24503a8f71023501e4e401931b7c4aad5126002168008560061340184a006118048455381100e83e0120e4048320120c4048300120a87302600e0780381d012d600da5c03b16000c50036db00c96c012580019400064c30e06c0121820105403a130048405340d0048508001114c0340120a004c5c03ad300da4c03b17800c5d036d7801b5dc30976b4255002937052450068f6f92350325780495901254804951012542de12ab5049b0b05e01216404852012144048500021340084a002118048457fc1100183d0060e8018360120d54b0340120a87202600e0780381d00e10008950ba8512dd128c24151fd044026d7003a5000e1400c84c00717800c5d00ed6400b5103ad2400b41c20976fb25500293704245c088f6b323503257808959032548089510225400094d00252800946bb4516e91440064f801932b704aad31260121740485ac1c158048555181500084d00212800846012115fc04403a0f8048320120a87102600e0780381dbe08d2ce1241b411145034190092ac234b44512cd1245101506c04418c0900ec68ad119305454006da2fb364c10d5000a50aac912f72340225a2d0164b98550019400064c2cc1240121a06b0647dc1500484050c0d060024b94511410547d8110048507d41114003400716b0245603ad6b01356006d2801b4600692801a4603a8d802a35bd056ae415601a4e401931012169f20560061340184a006118048454fc1100e83e0120e4048320120c40483000a0a80282600e0780381d012d2005a4c 16 65535 7 127 11 2047 22 4194303
def cc_15_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xcf07381c917201c50e9dea50a84494364439101f547d01ec27519d407111bc26d09a0544910c14204f453c04e431b78642151020d0608006 0x85c1507f024cf4d7008950cec490800541f8090009400029033b14485411003c5e00317400b4d006d173e25da1495400a4dcf09140c95e0125480094e02252400942002504009400064d8089350224ab3a1260021340084a002118048458501100183d0120d40482a1f40980381d0060540093803a0f000b50002d000895803a0f009c68003183384580031433735400258008958002540089380064c00486084c1500e84c00293008a3803a0b000a4e02292400a4200290400a400028f809a390028c800a310028c33414dcb45173213d9e04d72f12dc704940e82e0120b40481a1f005b322548481500ab50cb495317134cb04907b0541e80532f3440029000094c84011008a401e40500a9401e01132d3449b45532c14483c1107701400f17800c5d002d7809b59002d4800b51002d4000b4ecd4d2400b42002d0400b4000293400a4a00291801a45ccc91008a3e0068f73115d9dc5540094dcc05172e13dc6c4d40192dcac4940084d002128008460121160e04403a0f80483d012068760168341515a024ca097008950c984d15b0545640d000a40002d032624482c11003c5e0031772935db78d5400b4dc9cd1400a4d00a9140a95e0125480094e02252400942002504009400224eb2513600a498089250021340084a002118048458281100483a5600d80282d0120940381d00a054009280160b000a50002900089580160b006b68002d8323358002d4322254002580089580025400892800a480048608241500583cc64552080540329431c234c545531413455c15156034 14 16383 6 63 11 2047 22 4194303
def cc_15_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0a4bf82bd05ba06b804b702b485b303a1247acd79036a1e6902628d62015f855d8448aa47034583369e35822f0d2e812c052a83288413aa10860d860a860015 0x2c5e0031776435dd70d5400b4dd8cd1400a5e02296400a5200294400a5000293b6224900290800a410029036123ad7c8d80094d0025280094600e5171614400e4eacc13601a4b80392d0021340084a002118048458ac1100483a5e00d80582e0120b6cb1445dc11008a50c54512ca1348a81117603403294359244b20553141445d015229044006d6001a30b1c4d173034006d0001a30006d4001a50d64912c61245c809001a3c01a4b00582cd7516b5c456006d6b5b35600ad3801b4dd6896b5825600693808a4900690801a4100690001a3ed5c8e401a320068c401a3000e56b131560064f40193a0064d803935b144d00692e00e4b40485a8a01580183d0060e8018360120d5710340160b80482d00317c01c5be6115c00c53002d7c00b5ee5cd6f9535ae40d5f82356002d4c00b52006d3c01b4ee04d2f7e34ade4d1f65346006d0c01b4200297c02a5b00a96802a57d7895800a5300693c02a4b00a92802a47d5891801a4300a8fc08a3e00a8f40095f00e56c0395a00e55f1215600254c0194f00e52c0394a00e51ec414600650c0393f01a4f80393d00a4bc0292b00a49c0292300217c0485b0121680485789c1580085300613c0484b012128048475c0118018430120fc0583e0120f40282f00a0ac0282700a08c0381f00e06c0281700e04e260540121009802400316800c56002d6800b56036d1801b45002977452550369375424502252400941ca44ab201260021740085a002158048558941500d84e01212404842012104048400060e8018360120a89702600e0780381d0131600eb5c03b1b00db5c006d400c96c012580009500025035206c0121800d85c012142240445b00d00384002254334134ca04a3500545ac0d003b5001e9700385003213003c5900714400b5e002d740db4e006d0b4f25dd089574c24daf091401a3dd048d40c95e0225640c95202254408950002538009420064f40193a0064db37135ccc4d32712ac7c4980485d01216b4e0560121556d054036138048420060f40183a0060d8048355a80d00482a2580980381e00e077321345a4151680340121421f04459c0d000c5a00315800b5dd30d540db4dd2cd1400a5a0029580da4600a914069490025073e13acc44d80085d002168008560121561e05403613804849012108048410121000483a5980d80282a00a0980381e00e07404c58016d7005c6c03697002a5002a5b00496000254000940d241b004860036170048508741108b02400e0c008940cf44e31a124d1c1108a024c644909305422409003b5001e5700385002a13003c5900b1474635dd08d574534dc14d1400a5e0029740da4e00a90802a3ad008d80a95e0225640a9520225440895000253800942cf04eb3013600a4b40292a00a49b22125c584900485d01216b4405601215492054036138048420120e96503600a0b40282a00a098048252140900381e00e07408950cb44d3151242381515f034210092a3244c704d3141245781508d03420c092f8244c5c4d32c124208150860345740900dc6cad119000c5cd09152f9364d04d52a2264d0095001a30002580009500225231b144cac4d313124012182180540121208c0445700d081024 16 65535 7 127 11 2047 22 4194303
def cc_15_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xa3051028033c19c0c6223011418a045022811408a04016000ec56c2b601a04d006413201804c005c11660a043861618710284005 0xc5e00314802b5ad84d5801b4d00ad1400a5ee0096b7f25600294801a46db091401a3e00a8e801a360068c80395ac745580194d00e5140392d0064a4019250064840485a8c81580184d0121140482d0060a40182500608400a3800292000a48df55a000d60006d736c348006d037c25cdec5737a05c002d737045cdd4d737425cdcc5737205cdb51737035cdac9736915cd9c17000b50002d0360244c7051231044db514000a4cdad14000a4cda514000b4cd9d14000b4c00317b7845addd16776458dc515800c52dbd14400c50006d6b6e356db0d3801b4d00a96b5f256da893802a4d00e56b1b156da05380394d01216a30056d981380484dc685522f05403294360234b38552cd1345e8151790340028f00692c0160b000b4c002903181448b411000a400028c000b50002d0360244c5c5122c044 13 8191 6 63 11 2047 22 4194303
def cc_15_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xda1340acf072c4c12a1bb715594c640512044010c142050413920dc23604d803600d803114b052c00a822a00a0228009820e6008c0104001 0xb14000a5000290003810002db002b68002d9000b60e7cd6000b50e4c9b002a60e789500381000293002b4000690001a3000e04001b5c00ad6001b54006d439c348006d037c25c00a9439b24400e04000c6eead1aba746600318801c5ee9916ba245600714802b6ae84d9802b5ae80d5808b4e00ad3400a6e0229ab9d26600298801a5e02296b9a25600694802a4e00a93402a4c00a8f802a3a0228e408a3800a8c802a3100a8c00396ac845980395ab585580694e00e5340694c00a4e8029360124b80392d0121aa36066012169820560161380484d0161300283a00a0d80382e00e0b40381e0120640381200e044038100031400cb6ce00da371364032d8000b5ce24d5001b4cdb8d1002a68d7099363254d6c91003968b505931f154b4c51004868600192340545fc11000c6ce3d1936236400293008a380028c31e16401a4b0009208cc1900582c00208001c5800716400c51002d7402b5500ad2b5a34600295b8f25500693b8024ae5891801a420028f802a3a0028d800a320025740395500e52ad214600e4b40092900249400921002174048550121297e0460120b4008290020940082100292000a580029639446c00718000b6ce3cd6000b50e4c9b39216ce441b38b45000297001b5ce2d1737535ce209738615ce1017001c50006d0359234b444d17d034002d73882500031738625000317384250e3d17800c5de38d7b8d35de30d7001b59dc4d578a352006d4401b50002d3789345e1c97802a5d00a8eb58236e145780395d00e4ead0136e0c1780485d0120e97c0360071736c454d5cd5001a4c0228e001a30b3c5500692c0064817b0540160b00182000314000b5c 14 16383 6 63 11 2047 22 4194303
def cc_15_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xc382c105bf04bc85bb82b886b703a5247ecd7c05729372807084619e618061015f04501e24d71e0d1d811c821b821886120d118110820f820c86068c008c0001 0x27212428009008b50cb4512711249081109f02400a96002a309c04909e02400ad4002a50ee89126f12427409002b4000a9000aa50ee89126d154cb05109b05490411002a3c0264b00e82cef916bbd456ef0d6bbb35600ad3808b4900ad0802b4100ad0002a5aee495801a4e006937b823e00a8e402a3200a8c402a3000e56b2b1560264f80393d00a4b40292a00a498039259b04900485a9001580e83e0120f40282d00a0a8028260120949a02400317c00c5ef8916fe045af6d15fce45600314c00c52002d7c01b5b006d6801b57f2cd5800b53006d3c08b4e006d3400a5f00a96fc825700294fc724ff0c93402a4b00a927bf247d9491402a4300a90401a3f0068f401a3b0068dfb72350068cc0095f00e56c0395a00e55f2a15600254c0394f0265380394d0064fc0193b0064dc0193300a4bc0392b00e4a8039279ac4980292300217c0485b012168048578fc1580085301213c0e84e0121340183f0060ec018370060cc0282f0120ac0482a01209c9902600a08c0381f00e06c0181700e04f28244b748d3741548f411189034003143b536c00ad8003a68b7899327254b709100c96c0225a3af1640225800095cec85500194ceb8510048686281923c05462011001c50006d02db13461c0d008c5e003177b335d006d67af355006d4400b4dec8d1400a5d00296402a5500294400a4d00a9140395d00a5640295500a5440393ab684d80292d00e4940485d00a1640285500a1440483a6180d80282d0120977425c002d4000b40c985123b04400317bb045aebd15800c52006d6bae356022d3801b4d00693401a4900a91401a410068f402a3500e56b2515600e5340294900a5140294100a4b40392501216a3a0560121340284900a1140284100a0b40482500317c01c5bed115c00c53002d7c02b5b00ad5c00b53006d3c02b4b00ad1c01b4300297c03a5b00e96803a57c9095800a5300693c03a4b00e92803a47b6491801a4300a8fc02a3d00a8ec02a3700e8d402a3300257c0095e02256c0895a02255fb115600254c0095200653c0194e02252c0894a02251fad14600650c0194200a4dc029360224d40292f00a4b80392b00e4a80292700a4980292300a4880085f01216c0485a01215e3905600214c0184f01212c0484a01211d8504600610c0283f00a0f40283b00a0dc0483500a0cc0382f00e0ac0282700e08c0381f00e0740281b00a0640281700a0540281300a04400a6ce7c99002a3c0028e000a340028c32316401a4f0009308e01900583c0020c00381000e0400095800e1600095800e163aa46c0071800aa6cea45b3a806c00e04001a5ce7095002a3c0068e001a340068c2d815401a4f0019306101500583c0060c00381000e0400094800e1200094800e123a55680035800ba5ce90573a305c00e04000b60002d4008a6802298000a5ce7895002a3cc885500693c8dc1500583c00e04001b50006d0008a5802294001a4ce6c91002a3cb5c5100693c60c1100583c00e04000a5c 16 65535 7 127 11 2047 22 4194303
def cc_15_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xb502d01b306ac8a90a9c2a606980a602980a602845a1027c29f027428562083800972457154463c54c0c2c10ac12a042a00a002410804008 0xb58002d6000c6cf6916000c50f7cdb3de26c00a983dd16cf701b000b5cf5494000b5cf5094002c5cf55173d435cdd0973d215cf4017000c5cf4854000c5cf40543da45e003177d935e006d77d825ef5c977d625c00a96771255f4c94802a5100a94000a4df2891401a3deec8d7d115e00e5740392a9ec49bcf05e0121740482a2a409800b4c0264f00e83ccd05124904400717800c5d002d7808b59002d4800b51002d4000b4ef34d2400b42002d0400b40f30977bd255002937c9245f188f76e2350025340094a00251803945ccc5100993e00e4f40392a9e84980084d002128008460121164804403a0f80483d0120a8a802600b14002a50ee88d2761242900900ab40d808d2781449d4490a604428c0900ac6cf151a37146402b18000c5cf2915001b68ef4d93c935400294002a48d7c913b923400e5a277164cc0552741240121a0a5064914150a202400ad7008b48006d0002a58da8953b82440264f0029309cc4900e83c00a0c0a1024002d0000a4ccbc5124404400294000a5c00716bc6456002d7bc535af10d5800b52006d3801b4a006d1801b4200297800a5200692801a46da88d802a3500e56b2e15600e4f40293900a4d40293100a4b40392501216a430560120f40283900a0d40283100a0b404825002d2000b48f095a000d6000b1739c35cda893002a40f04573c005c 14 16383 6 63 11 2047 22 4194303
def cc_15_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xee01eb85e886e586db15b4cdb205a893a880a684979e978097019504861e5ad7540d5381528251824e86488c420d3c0c3b813984348a173b110c108100a00001 0x1a300118a0b8c4d14509218f03417004802ed01ac9222921345122483000d05b81200bb40774488a304d1710920ba03431c048ff91b005e343714640178c0003171fea2a001b687766c8ff0d50015343582647f64a80068c001ca42911445c2268a20490024240bf04431a0682d80900062f808c5e0018bb050d7e091ae801b5b0036b3038d5de71aa801b530036a2002d3c005a6800b4b00168f02cd14005a1c0a25f80e4ba00a96c0152cc032577044aa00a94c01528800a4f00149a00292c00523bff2450014860068fc0151dbfa23700346600e57c03caf00395d00129e00252c004a380094300327e00e4ec01c9d0039375c026c0064cc0149780392b00725400e49d438930029230090be0361780242e80084f00109600211c0042180183f0090760120e80241b98c03600306600a0bc0241580482a00904e2d40980141180381f00703600205c01c09b3d254508468dd45112902a0b20347f08d8007180005a8003a6850a4c8cf09514191a00a96c0112d0fc8590044b000095c7ea2a800a4f1f889a0048681660c89441505881a002c50005480a0849058012008c5e0018ba002d74005ac801b550016a2002d3400da2bf625d0054b2fc895401528800a4d7ea48a00e57400cac8019550032a20064f401c9a80392a50224c01217400c2c8018550030a20060f40241a80482a15e04cdd4d7000528000a40676288940110005af3f335a7e46ac002d4800da7001b4a00368c006d080152d3f12560034940069180451f002a3d0072b4ce855800ca680394500727a0064e400c9a8019310090b493c15800c2680484500907a0060e400c1a8018310018be00716c00e2b800c530016be00ad6dfb9ab800b5300369e006d2c00da3801b430014be00e96c01d2d003a576724ac00294c00d27801a4d00349600691c01d22801a4300547e00e8ec01d1d003a3750046c00a8cc004af80095e0112b6022568044abbf41560012a600254800ca380194601128a00a4fc0149f00893b0112740224ddf809b0029330052640064bc00c9700392b00725400649c00c9300192300324400217c0242d80485a0090ae9381580042980184f00309a00612c00c2380484500308600a0fc0241d80483a00906e2b80d80141980382f00705600609c01c1180381f00703a00606c00c0c80181700302a00604c00c08800a6c7cc4c800693000524000a44001480ce059004ca600094049a0c803a1300042000381000702000256001c2c0009580070b0fb4db0015b000ca6c7d82d8fac1b001c08000c600018a00229a004530000a5c7ca4a80069319b8aa00994c4980a803a13001c08001a4c00549000691000d20002a3c6f8468026530014a027f13401d09800a1005681a0038100058a000ad000452c008a5000349800a8f1cd91a00994c4fc26803a1305601a0038100016b8007140005a8000b400070200031b000e34000c640018c0f99160006283df36c0036c0f94d5001c08000d6e7dcad4fa9598006b1001c6a7d28cc02317800e2ebe835d0056b2e88d54015a8801b4d7ce68a0029b8045353e42660014c400697800d2e801a5c00349c00692804524808a4800348400690400d20002a3e011474e688d80151900396a66c2cc02657801cae80995c00329400651801c9d27d13600925c00e4b40243524b06601d0bc0121740742e00184a00308c0120e85581b00382e00705a00e0780240c80381200702200e040006b63da56479a8c8002d70045a4000b4066a2c80264f00049824a06401d0780020c0015ac000c5d0038aa002d59ed1aa800b4e003694002d18005a1002a590014a2006935de122bc523d005472f848d40151880095d0072aa00e4f40049c80093500126200e4a93e09300085d0090aa0120f40041c8008350010620120a855013000b48 16 65535 7 127 11 2047 23 8388607
def cc_15_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xd780d701d504c61e9ad7940d8e0c878d818c643b5e0c5d814da04d804d014c8148884703460234242e0c2c042b811ba01b801b011a8116881582138412030024 0xdc116000d20001a305e22686740d0005af000b5a0016ac002d4800da741e34a83a68c006d080052d000a560054950709180451f002a3d0012ba00e55401ca52f014600727a0024e40049a8009310010ba0121540242519c04600907a0020e40041a8008310018be00316c0062b800c530016be002d6c005ab800b5300369e00ad2e111a3801b430014be0029740052d800a570074aa00294c00d27803a4b00749400e91d77923001a4300547e00e8ec01d1d003a3753246c00a8cc004ab8009560112aa00653c00ca700894b01129402251e0f8a300194300328400a4fc0149f00893b0112740224de0d89b0029330052640024bc0049700392b00725400249c0049300092300124400217c0042e80085b0010ae0121540042980184f0090960121280242399b04600308600a0fc0241d80483a00906e31c0d80141980382f00705600209c01c1180381f00703a00206c0040c80081700102a00204c00408800a5c0034b000295000528001a4c7be48801e57000ca82ee14401b0b8006140cd022003810003ac000714004534008a600014b8006931f292200795c5da288036170cc8220038100014b800a9600052a000a50005478e4c8d003cae002950530268036170014280c603400702000b580015a8008a680114c00029700151e39e23400f2b8a5c4d006c2e0c50340070200235b8006b6c1946d0038d2fa919400e30800c5d8308ab05cdb4015b4ba73650056c2002d760b1aa800a6e0014da0029b00052f000a5a0114b202296000529000a510014a0006938045253e424600348400a8f80451d39d23600546401e5b801cb680796c0012b400255801ca52ec146007274a584d80249700392d01b0dc0121b406c3600085a0010ac012128cc02300483a18806c00e0b801c1680381e00903200e04801c088038100038d802316000628001b687b26c9034d5003ca60019405d626803613000c201970340056980031780062d000c560018a4002d68005ab3d934600368a0029760092abfe24d00549304c91401520802a3900346200e53400ca48019450032820064f401c9a80392a52a24c01213400c248018450030820060f40241a80482a18604c0031600062c001d6c7cc8d8f64d7000da841126c0054c10405b207836001b4c00f2780360f17509a1960340038bc02316400e29001c510038a0002d78005aec0d34e003692006d0800da0801b408184baff495604926b8924500347aff08d403ca700394d00327a0064e800c9b0039355d226800e4a94a09300d84e00909a0060f400c1d00183600906a6540d0024150c20260058d802316000628002a6870e4c900095003ca6002940520248036130014200be0240036800068f17409a1940340034b80031780062d000c560018a4002d76049aabfe34d003693020d1400da0800a5a0014ace1c91801522801a3e00346400e534014a480294500528200e4e97389b00292d00724a012134014248028450050820120e8c981b00282d00904a0031600062c002d6c73e8d9018db000db038725c0054a10145b20203628f12417a04800a9000151c28e12417804800ad3003c9e00d83c0058bc02316401629002c510058a1008d75fe9aac0134d79468a0029780052ec0024e00549200a90801520802a40005474fec8d803ca700394d007274b984d80149680292a00524c00e4954589200d84e00909a0120e8c901b00282d00505400a098024128b9024 16 65535 7 127 11 2047 23 8388607
def cc_15_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xd784d18ca0e2a0019e049c049293920187957d1575106a956982688266846582648263826184610160025f025c06560c54044e0c1d621a85111311000f04001e 0xf140004980048500070800135b003636007a6c00148000e580054ae00a9500070c000e1621f02a34404455404800b5b8006b6c4c46d0038d30d919400e30800c5d8968aa002db8005b6800b5e0056b2002d48005a8800b500056950ccd180553744826d0154d91109a804534808a688804cce9c995c113200aa620114c20229800052f000a5d0014b80029680052b4162557fe4a800294800d273f724a79048c0069080151f002a3d00547800a8e80151b3a12356bc46800a8c801cb680396a0072d200e5a21f8b30039655742c800e584004ae80095a0012ac00e555a18aa00394a60628c00a4f40149d00293600726aaa44d00249700392d0090da0121a80243480486887a0cc012194740320048610010ba0021680042b0048554b00a8012128d782300283d00507400a0d80241a8d703400705c00e0b401c0f00481900702400e04401c083703580092606a4110024180d6024007260bf411001c182a80248464d000298000d2e3be2540174980229221d922008a40005478d748d17e0aa003948874288a9c4d0d402a0048488720883540d001c0800381086e4d80229a1b8932008a600014b8ff495000d263bd244005478d708d001cb42b41646842a8bec5115309a0048681c40c895c150d38220d403400702000318000628002b608686a80329b1dd932000a5c7f84a802e931b7122002a3c6b6468be4591a08aa2b314454a2686941912b02a0e10441a606800e04000e28000b50001680032971dd12a00aa4c6b248802e8f1b011a2f8154546288ab04d0d202a0d10441b406800e04000630000c500036c10d0d50055363582640014b8fec95005d2635f244003478ee48d1510b2340154556288bdc4d0680322550541b208868c0d001c0800094000708000250001c2042f2548642a90c415001c083704580018a0002d0000d18000a40003460006d02178aa42e14485a26800690000526001a3c0014980068f215ab4000d600118b90a8d721492e001a300078b8016d700752e001a300092a002e53005ca0004850009091098110d101a0cf024007680006480024200038300098b801ad7004d2e001a300072a002e53005ca00038500070910981117b01a2a1024001add0e15aa1b2b3000d620038d50d51980162f001c5d0056d50ccd9800daf001b5d00369c00ad2400da1001b410036800029ba111353fa2660014c402e97a1812e80ba5c8584b40229640452c4282567444aad9495005d29008a510114a000693800d26801a4c003494006919f3922bb724400348400a8f80151e802a3c00547400a8d9d011ab5623400546400e5a99f8b300395d0072b400e56401cac4271560072aaac455001ca880194d00329400651801ca2af514400527a00a4e80149b0039355402680124b801c9680486a4a80cc0121740242d0048590090b10941580242a8df0540090a200613400c2500184600908a6841100141e80283a00506c0120d46701a00382e00705a00e0780240c80381200702200e0417992a29d2346e028867c1506581a423568001ac0006d0001d2c29e2545e4488a708d005cae00895883a2a802254000ca64201440052790704d00242c0cc05433c0883280d0015a0002a305362483240900062f000c5a0018ac003148005ad000b5601169c006d3610926802a4983a48a00a90400d1ec202350012ba00e55401ca680094900128a00250401c9529a1260010ba0121540242680084900108a002104024150c8026 16 65535 7 127 11 2047 23 8388607
def cc_15_34 : Nat → List (Nat × Nat) := unpackCursorV4 0xf305e20bb427582e905ce0b8c27082df05bc07603660cc80978316b12c815508a210f89949527044a088420f821d0436085c20a8214022408303000c 0x9500070a000254001c2845b2648bc2c917419001c0837425c0054a0003140005a0000b500016800031422d8b245a1548b2288002d70005a6000b5c0016980028c0046b645746c8ac6d8002d022a936002a60007ad803b1b006db6000b400092c0032570064a80048600090b1148151318221b30340078a00028c002428003840009ad80271b003db6000b400072c0032570064a80038600070b1148151a7022307034003adc0035b400637000c6d0018bc00716400629000c510018a117cdb4015b4c363650056c2002d76259aa801b4d86a68a0329ba2e13680ca6c8b04d40229a4045344542667d44caf3899006531008a610114c00029780052e800a5c0014b400295a0c12ac0b2540014a400693800d26801a4c003494006919f4922bcb24400348400a8f9da11d39823600546400e5b401cb50039690072d114c59801cb2b0a1640072c2002574004ad0009560072aad3455000ca680194a00328c00e515830a200393a58426c0124b801c9680486d0090d40121a4024344510660090ca6d81900243080085d0010b40021580242aa6205400309a00612800c230048453640880120e87801b00382e00705a00e0780240c80381200702200e041ba9a60049404b80a80121006f01200394068e0a800e10158012000a6c8044c802a9700452c44f2540114a0fe092000d20002a3c6c8468d1859001cac44e15455e26896c1900242c44d0541ba06800e04000eb0001c500056c10d0d10065363ca2640154b8e2495000d263c9244005478d8c8d1828b22bc154608288ab84d0d88320ea0543600883700d001c080009500070a000254001c284472648942c912419001c0837535c0036a000314000520000a50001480002d42238b244615488a2680029700051e000a400016b8002d30046b644346c8846d8006d8220936000a40007ad80171b006d36000a400092c002a570054a80048600090b10f81512c8220d8024 15 32767 7 127 11 2047 23 8388607
def cc_15_35 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c839b829a82980597029700968195829501940291068f048e028d028c028b028b008a028981888288808782870186027d12682a395e0e560d810b8409840013 0x8fe46801c1123481a46804400c04801e9023b01a47d2448f82491d41100281a46702400b2811e049002c984781348ec06801e4c23409a4760140186a91e8d123892a4792448ee2491d41100452600294001327800a1023502400682000d0811a00d2370a400592000b2811b04d23712400582000b4600265023609a46a34800d06001a8c0075204682348e46951c4d1a3812546f2468da2951ac51804c9700592901324401648402c9046904a8ce08c03a0f80341c80e83200d06201a0c24722d48d4560036b5230d58025a7001b4d9124b521895804d27005a4901348401690402d20001a3d0034740068da4291ac802348fc2b51ec558014a480194100d2720064c4024948039210070b51d015801c2680384a8e608c00e1140202200183d0030740060d801c1ac6603400505c00a0b40340f0038120018be02716e85a2d509457a0c8ac00314c005af801b5b0036b4006d5e811ab000b5300369e012d3800da6800a5f00d4b740096a7e92bcf72560014a600693c00d27002a4b00549200691c00d21801a4200348200690000d1f801a3e00347601a8e400d1b801a330034640068c400d1800095f0052b600a568014abcec1560012a600a53c04ca700294b00529200651c014a180294200528200a50000c9f80193d0032760064e800c9b80193600526b3544d000c9980292f00925c00a4b40042f80385b9980ae00214c04c27cbb04d0070972e011c4c82280384300307e0060f400c1d80183794a06a0060cc03417c9402d00705724009cb801280382300503e00a0740140d8028178ca02a00a04c0062f801c5be3a8ae00314c005af800b5e00d6b7c60d6b8a1abf013560016a6002d4800da7801b4e00d697bf0d2b789a3ed0346003686006d080052f802a5b0054b400a95f5a12b000a5300349e00a92c01525002a47d2a48c00690c0151f804a3e00547a00257c01cade671570012a600653c01ca5e2714700328601a4ff0809e80393b0072737dc4ddaa89a80393300726200a4bc0149680292b00524f6784940149180085f0090b60121680242bd0d0560010a600613c0242580484a00908f19011800c2180283f00507c00a0f40141780282e0050560120a40141180282200504200a08001c0f80481b00903401205c0100b0038136e84b80125400242826504436a06800e54001c283500446120680329b0045344622640114c00029720612a001a4c798488ed48e0015180039688c22c8d3c551840a20048688c00c8990150da022003810 16 65535 7 127 11 2047 23 8388607
def cc_15_36 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c1448e2411208904481f58f817c03c8d6fcb22504a610fda7c13929998b4c5812b093149044421c30c106002c21600a08028000 0x34a049f04c94068926c9524f12249c34a93668d26892a4c92300694a92c28c02e4f80249900992e00524401a05801c0a801b400034a125c9124b0924a445a9468ac006d6a509ab004b4e00369a00a96a4e92b001a3d0034740068d80151ac9823400d2b525455804ca700294200327c01a4e400c9900193100326000a4a80149300183d00706a00a0a80141300681600702a0064f004494002b4001149000690002d1c001a300032800064c00340e0038100034800068c0034a400882c00b6b0006d42499a4001b400034a001a92000d200029509242880224f24882200682c00704000a4824592c48224400b4611c01124781a005a509104892048d00602a47a0448de06920c9524392247d1448e20a91e41100581a46e04400946122d16002ca048a1340140891b40d002da046c02401346002409004da84883449064a921c9100401a46b0240096800168e0024a000b84c00948001250002d2047803490869520cd1a4112548124600b47c0128e402519004a310094611fc52a3e0a300e93e0092720124c8024988049300070951dc11805c1f00383d 13 8191 5 31 11 2047 23 8388607
def cc_15_37 : Nat → List (Nat × Nat) := unpackCursorV4 0xb002c00a43219e8409ec96e35b4168158865f0d685590560153154424b1924247090463d10ec23908e40331826a080418205040050000000 0x982695300d1804d254bf24600b47c0128ca5f0a54bd14600b25200648404c130038250038b532d15804dad4ca356003694006d1a6492d4c725600b4720068c4014ad4c215600329a00652800ca30029459782880264f80149c80293200526200a4c00249700292d00309400611804c1b00383500503a00e05401526008a3801169000ad000152000194001d27800a4c000c9000982c007040022d700752e002a500034800068c25d0ae00295001329800a5025c89a00984c0070811cc050024904b225800d4612dc4d09381247201400d4a12bc912418aa4ad14424c0491c4052410a21250248e00292b05124089a4a90442480491bc052350120018309648b11fc910034a046902496202801ad023400a00eb5095e6891f04d09102a4a80448ce02801a5009080a46c03424002920cd52569a24ac2448d60a929c1108f80a004a4000928003a4f005c2646c0348f004803a9023b0124a92442442a92a05123582a4a70448ee0692d916a5aa2b4b435a9666ac012d2401da0cb025a95c4ac03a9380352480ea4200d48201a90000d1f001a320052b52ac558014a680294a95428c00a516400a200993e0052640124b80149680385a94c0ac00613800c2680983e00706400e0b401c1549102600704a4780900140e80281a00502c00e0563300a49a2449404892648d24f89a49b25493c48801a5424b8a24a205c 14 16383 6 63 11 2047 23 8388607
def cc_15_38 : Nat → List (Nat × Nat) := unpackCursorV4 0xbf015652ac05580ab015602ac04f8c9612a70d382a406430a7a18ec11c8237044e4048a87830c0616042c0048207040c041800281000a00000000000 0x1ad38005a6807a4e00349200690800d20801a4001529c00652400ca1001941003281378134b902280083d99c06b3600b63e012cbd01d13602a02ed2a6e1a34db24a9b448c0228e401518cd914a9b028c01a4e400c9880b83600706a01693002520002a3001d29801250000c9800192001707800e0c0005a780bb4b9d46953a4d1e739a3000b4300149e02692e729254e42479c448c00290c0151f802a3e0094760128e400d1b802a3300546400a8c40151800094f00d29738052a6f8a3cdd1460012860064fc00c9f00493b0092720064dc00c998019320032620064c000c9780192e00525600a4a400c9380192300324400648400c9000084f00709733411c0042180b83f9ae07a00e0ee6b01bc800350070660260be5e01680382b97204e26809401c1180681f93003a00e06e4900b9710150070272205126789a4a90342ae0491e8050be9224d015490e2881f00d0ab01247901495e4893384903d81a4a80248ea028290d126812a4ad2440f406929c090aa80a0790242a80291e0090a980a4760240f002802ed62419aa4d03440134b027495267922002a3000d2b05c8552670a20019300032400021023b81a0770242a40280271a054a324d44540036d12d4d92699aa006a682f84c934895000d20001a300052d1218592688aa00294099a2680021403b0224a60342a20491d0052641224c015498c28800a542628a24bf13497c489320d125e89a009a3098807800ad026211a4c035498c688026942629224c305c 15 32767 7 127 11 2047 23 8388607
def cc_15_39 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a8908360a1c14078a8f101da232646288c50162a2b445584994932026014b049114cf519c02d985224a400f941f0032305248a400aa815001260009 0x1c5000368001a96003ca600ac6c0038c13fcdb000db04fe35400d4b000294000d20006a3800346001e5b0014a04df1340036b801ad2003c9e001b4e00d692006d0800da0801b4001547c0068e400d19001a3100346001e4f80149ecfb04d95e08b3e40f4be81acc802d14c04a00a0763e80a801a509f248937849000c16006c5e0018ba02ad7800dac801b520036a2006d427e12f001a590034a400694400d28000a4d00149400291800d22cfa24400947c0068f403caf00295d00325a0064a800c930029259ba2493e0174be02a80084d9a408b31c0f45281a80182d95c04a00a0763d80a802c5001369001e970014a8009b4e00569200ad08015a0802b4000f49c006934064a700294900528400a504014a04f504d14808b3c00f64401a80182d95804b280074bd00a80bb5c0094a002a930024a800694093e03802a8f804d1c80aa320134620268c0064a700694901928401a504034a04f204d95a08b3b80f64381acc602d14604b278074bc80a804a400134613100b004da84f03449de4a93b89126181e002c5e0018ba02ad7804dac80ab520136a2026d40005a6800b4a00168d3d8d167a1a2001a5d0034b53cc95800d2ace725400149a00292800523001a459e24880128f800d1e8049590012a201a524004a080293900326201a4a400c90ced05d90c0aa00213668822cc203d14406a0060b655812c9d01d2f002a00291805d22807a3e00546401a4a400c90cc103d14006a02e0b675812c9c01d2ee02a02ed20005a000aa5c0094a000a8c0064ae00495000326000648005da7000b4d01549c01292402521004a41009480032538024a480494200928201250274026c8304500107b3400d66001689f02593603a5d805400523009a4501547c0128c8034948019219b607b2080d404c16ce602593403a5d405403dae002b500134900029000151800c95c0052a00064c000c90009b4e00169a01e93801524802a4200548200a900064a700294900528400a504014a04e304d13a08a0020f66781acda02d90204b264074ba00a80094600d28a02e4f80249900992e0052453640f63f81acbe02d13804a01a0767080a807b5c0036a002a97000d28002a3000d29000250000c98001920 15 32767 6 63 11 2047 23 8388607
def cc_15_40 : Nat → List (Nat × Nat) := unpackCursorV4 0xb202b102b100b002af02af00ae02ad02a412a302a300a202a181a101a0029d06882a595e5783489e4782410d3f833d842ba429842901268511aa1003011e0002 0x341851902800b2614704a28e11e00583000f4611e04d28c92600684001b4814485128f126d15245a3a47b1e88d403c9f00593900f2640164c402c9851b12aa3424c0361380342480d84200d08201a1028c01551702600d0814480923609a51101400d2600264c28909a5110340186a9454d123792a514244a262894400900262f000c5da606bb234d54005a6d2f34500f4bc01696403d29005a5100b4a000293400525000a46a5c48b4ac9129411d5252360052b2002544034a4800941a462754804d8024948039210070ba00e16a8f82b00385502a0a80021340042500084600708b45811001c1d50f03600505c00a0b40340f0038120018be0131780062e807b5fb386ba006d6ecd1abd063550036a6002d3c005a6800b4b00168f658d14005a1800a5f0014bc00a96c0152c800a570014a600294800528800a5000149e00293800525806a4900148e00290c00521000a410014800068fc0351dd9423ab2246f62c8d800d1980295f00f2bc00a56c014ac8009570052a600a548014a880295000129e002534004a580094a00128e002518014a2d791440012860064fc0149d80293a00526f5bc4d800c9980292f00925c00a4b403c2fd5e05d0070b756c15c5a82a80385300109e00213400425800847aa208a00210c00c1f80383ba8806e0060cc03417d3602d0070574c809d1381280382300503e00a0740140d802817a1c02a00a04e730a200293091e02800317400e2a800b560136aa006d28005a3006a39003462002568004ab00194d003294006518014a2ce514401327c00a4e4014990029310052600124b80149680184d96808a0260f68601aca402d30204a00a0764700a802b5800f4b802716000628007b6c0194d800a98000d20001a30a142d800a5827b0aa00994c0052813904d00162e009b4c00f49800a5427a8a24e31340050380271780062e807b5e0036ba0329780152c802a520054a200a942840af0029590052a400a544014a800094d001294002518014a2cf414400327a0064e800c9b0029359c42680124b801496d0705d1520aa0021366a02280183d96606b28c0b4c001280281d91a02a02ed7002528004950019298012500035284fb244a082a93c851251016001c5e0018ba012d64005a8809b490016820329780352c80ca5200d4a201a94000526800a4a00148d3f89167d122001a3e00346400a574014ad5051560052ab39c550004a680094a00128c00a516788a200993e0052640124b801496d0305d96a0aa00213669822ccb03d15006b2840b4bf81280281d91802b3848d000c984b10340016b4002d58025a7001b4d0014ba00a95400d1e801a3a00346c00a8d67011a00095600d2aa026538014a100193e00d2720064c800c9880193000525400249a648268a704500307b2c00d401416c7e02500d03b40405400d2400794c 16 65535 7 127 11 2047 23 8388607
def cc_15_41 : Nat → List (Nat × Nat) := unpackCursorV4 0x88644022010c2831c106080fe361f2f89592a44456a204fca7263521a80d404342008f8468a30216108184001a30b1048810a004 0xa8049b4f49169f91eca023501529c01250803c9f00293200d2554e04980340b00381500d2814f01329e9a2499254a76488002900005a0539244a702880131780062ed4335d9466aa002d36a09a2800a4d00149400291801522d3e2440054754e88d803caf00295200129c01a524004a100094100128001a4ea9b89b00292a00524c00213401c2280282a00504c01a05801c0a80093c01125000b1400452c000a5000b490002900004a800094000d03800e04000528000a4000d2b00220b002db4000b60a6a6b0002d4000530006a580014a000a5829a0aa00893ca660a801a0b001c10002930a584a80169029511c51d054a6208949c9529311a522134a2a0a80701128a01a004c5000b4900125400542e005b4e009692012d08025a0804b40a5a49b49c9169611ec8823501b29c012524024a10049410092814904aa9089300a84e00709a00e0aa8981351c0440096814a8d7002ca85291440360a946c110025a000494000f4600680d003da85273449024a94989100c82a51a044a484880601528c02251204402e0680269028880a522244a422880581528b8225100240116b800a54003ca6002850 13 8191 5 31 11 2047 23 8388607
def cc_15_42 : Nat → List (Nat × Nat) := unpackCursorV4 0xb57acc2aa2674d9c065c5940e4c19206345871a0c47d194ea4d191c645090053e08b902c08a8224188822200706075418105040050000000 0x31680062b000b5dadc6aa01ed36b69a2805a490014835b08eab511b00095d0012b4002558014aad6515400f29c00a524014a100294100528000a4eaaf89b00492e00525a0021680042b00784600708a00a07401c0a802b5c01169002316001628002b500012a0036530014a000093000f07800e0c00463600da6c0054c00029400052055d16c0052c001e570014a855c14400f0b800e1428f80a00493000d48155c8e2ad0a2208024a3c0294b05510381251d014a32048002102ab9ae52425400d2a1460092ab00a00db50a9c4a94845510281a547024a2e028012d40024a800d94c0150b949cd52a492a4cf244a340695180910200a004c590078a3564d76a81aad5834d9a868a0369780352c80da5200d4a201a94000527000a42aaa4755508d8014ae80295aaa62ac00a556958aa00794e00528400a4eaa909b00492e00525a0021780042e80784e00708400e0eaa281b00382d0070554cc09801c12a0302400503a00a0680140b003815a2c02801a942a711a527154a922687a40928a80a231234a942a94984d0288221e8024a2802801a9028900a54e244a98288140152a3822510014a2208813c0d00162800ab5ca4e6a801ed30521a254a254958488002540004a00069384582695304928982a04e04400304079c0502681a1e601400d280794052a51a209d254a92488130152a30221e401401b48144411254922205134a8e24944c1528d01a54602400f8d82a51900062e5504549666c953cd5000530000a5000d4908c0912a691a002960a962a800a522928a25481340960c951415000c181e3024a1e0294fc9529e09253d254a7646801a5429c89a54205c 14 16383 6 63 11 2047 23 8388607
def cc_15_43 : Nat → List (Nat × Nat) := unpackCursorV4 0xd801b003600660cc313010df023e006828c81188128124f029a092028f2a1b06300c5c08b8015042a005400a8015001230240038206020c001408005 0xf69200ad0405526d7f245afc47b3c08d4034a4800941afa2555f04980542300384500b6b8012d40015a000d95c0092a00025000049800a84c00708000ad3c015a7004b4b009692002d1c015a1802b4200568200ad0005527d8924d00349762091ebb122801a4300f47f6188f400d1dd852379e846a0068cc004a780094e009296012524004a3800943001284002504004a000093f00127c00a4ec0149c8009370012660024c80049880093000325e01a4aec1895582127b0024c00648c05427d7b04d0070975e811e9582280384300f07f5940f401c1dd5c03717206a00e0cc00c1780382ba9604e00608c0340fd3e01d0070374d005d1580a8038130098a002ed200552e00495001769c012d24025a1004b4100968002a93800d2680c94e009292012508024a0804940aee09b49c116b201e8b803500305b5280969e80ea2a0150136b800a94003d2600295000d2814f007003d1f00ba3900f46402e8c403d1800c94e00d292032508034a0806940ae809b524116b181e8b7035ae205b4980969d80ea2901500968001e8c2b081e007b50ae4689368952b892256005c0098bc00317403daf00bb5900f6a402ed4403da8000b4d001694002d1abc1a2d763440034ba00696aba92b001a559c44a800293400525000a4600348b5cc9100151f001a3d0052b2002544034a48009410092720064c403494801921abe0ba2d815400426d52045ae007b4940d400c16d48025a7403a8a0056b591a564154ac626800a542b40a2562134ace4a95ac952b30aa005b4e0096855a4936b2122807a3dad046a0164e400498d6712aacc24c01e0d801c1a807a30ac205800a902b08a256435400f68158c952b112256003c 15 32767 7 127 11 2047 23 8388607
def cc_15_44 : Nat → List (Nat × Nat) := unpackCursorV4 0x955e9383849e83827d0d7b047a817805632a6183529e51824f84490d478347803d943d803b8429a42980238c1f091f00190c148914800e8c0a090a0000140000 0x18be00716efb22b800c530016be016d6efa1ad5f2357bdc6ac002d4c00da7805b4bbd86957a8d1ef29a3001b430014be01a96ef092d5df257bb04ac00294c00d27806a4bba849574891ee5123001a4300747e00e8f80251d804a3900746e00e8cc01d19003a3100746000257c01cad80395a0072af6d8558004a980194f00729600e52801ca3d9f14600328600a4fc0149f00293d00725e01a4b801c9580392900724e00e48c01c9100392100724000217c0242d80485a0090af4381580042980184f00909601212802423c650460030860120fc02c1f00483b00907200e0dc024198048320090620120c00141780282e00505a00e07c01c0e80381b00703400e05c01c0b00481500602800e04ec38aa002940a620280031680062b000b5a0016ac01ed1800da2806a49001482002574004ad0009560052ab61855003ca700294900528400a504014a000193a00326c0124b80149680085dab00aa01e136ce822d4302d46a04a00a0769800a802c580136b80271b003dae001b500194d800a98000528000a40b362d800a58003cae002950b0a2895d44d0025a800aa5c0092a0032530024a0006a50b1e469660552ba09a54202c0098b2007144005af000b5d00f69c006d080652f006a590194a401a94403528000a4e0014840068f400d1d001a36b2446b6388d0014ae80295ab322ac00a556bb0aa00794e0052840064f400c9d00193600526b5cc4d00249700292db2e0bb540156b70268c204500307b53c0d6a0816a3402500503b4bc056c2122000940aac0880131780062e800b4d00368a00293400525000a4600548b60c91000d1e802a3500f2bc00a548004a7006949001284002504004a000193600d26a00a4a800c9356c05d1820aa002136aa82280282da4604a01a076ca80a800a38013278002d40005a0006a5801327802f1a0006305934580018a1648d5000530006a580014a001a8e000d18002960b042a802653000526006a3801325800293803524800a420014820029000051f00ba390014640028c40051800992e00525b63c136a7022d6b03d18006b6340b51881280281da4402a002d02c69225811440010980131780062e800b5e0176b2002d48005a8800b5000169d640d24005a1000b4100168000293400525000a4600348b6389100351f001a3d00129a002528004a3002945b002880264f80149ed6a05d17e0aa002136aa022d8c03d46006a0060b6a681280281da4002a01ed38015a100aa3600346a01a4e400498d6904d17a08a02a0f6c501ad4001d45e02a02ed70025a8002b40015498006900064ae0049500012800024c0055a7004b4200f46c0068d40349c800931afc09b4b011403c1ed87035a7e03a8b805404e2e002c5000568001e8f000d1800c95c0052a00025000049800a94e00928401e4f80149900192600d24b5f413692022d6703d17606a01a076c200a802c500136b0002d4005da4000b400012a00025000349400192000149c02692400521000a410014800028f805d1c800a320014620028c00349700192daf809b484116b301e8ba035b0205a8b009400c0ed4c015 16 65535 7 127 11 2047 23 8388607
def cc_15_45 : Nat → List (Nat × Nat) := unpackCursorV4 0xb852dc1b606c45af0ab42a71a8c479a9e017315b46671990362097455c056c1561550252093064811200460918044091004208b942a1002a 0xd69c00ed2401da1003b41007681708936dd122dc123db5646a01e53801ca480394200728200e502e00955bf12601509c01213402415475026a3208800ed02de9ae006950b782880601528c022003b400072800368c00b81a00db50b74689690952dc922016054a2e088022d70014a800285001b09800f1780062edc835db666aa002d36e39a2802a590014a201692400520dc623ab8846c036578034ac80d95200d2a201a540004a680094a00128d70c516df0a25bb13ab7026c00e4b801c9100485d0090b56dc1580242a81505400109a00212800423004845a2c0880120ea3a01b00582e00904400a0780140e802820b5c2b169451003498472044b6a06801a542d58a25a41340180a94541123881a5b0244b4c2a96a85123782a51404401606968c8d00502246d0348d8088024092d81225a2124a260880200d23581246a0440074616b9160034a05ad13400e0891a40d0035a046802401d460018090075a85ab344b4c4a96a89100281a46702400768000e9000349c00b84c00748000e500035205120340134814440d2d39a55a6346b4a4956909180351f003a3900746400e8c401d185a314ab4428c0264f801c9c80393200726200e4c00242551004601707c0120f40452600294000508003a0f2da22d5b34560036b56c8d5801da7001b4db624b56bc95801524801a4100b4720068c6d60ad5a915601d29c01a524074a100694100d2800064f400c9d001936b5026b6844d001c970039220090b543c1580242680484ab4008c0121140202200183d0030740060d80241ac6603400b05c0120880140f00281d 14 16383 6 63 11 2047 23 8388607
def cc_15_46 : Nat → List (Nat × Nat) := unpackCursorV4 0xc212f45bb0ae42b416c438d923018a0a1c369799c25a3558451153054a0920243150031c906c116144060d0c2c2061408402000800200002 0x2e10aa0039400072700d8052ed91a5ab154b542691f40d01a80a5c014406802801e8c01980a007b50bb64896fc5123e0120320140078b801ad3005426006c5e0018bb778d76e81aa800b4dbba68a01e97801d2c803a520074a200e942ee11d5da236bb22bc00e56401ca90039510072a0002534004a500094600728b6f851001c9d5a913600525c00a4b40542f00485d0090751ec0d801c0e80381a00702c0120541880a030014a480880bc05001ca85bc14405c02975cd6aeb1ab006a5abaa4ac00691803522805a3e00946400e56add8ab00194a00328c00a4f80149e80692e00725200e48801c908039200090b548c15800c2680484500505a00609401c0e80381a00702c0120541680a003948017098026d7001da8006a4800348000e8c2e98ae003950b5028801a4b001c9000b85c0090600b005001cac5a71440072600ac05001d28003950b742896984d01500a5cd244b482a96e451291022029014b462680a005004d180270140136a1734912d109252104404c02800ed300351e00b83cba28b574115800dad5cf35600d69c006d36e712d5cc25601349c00e92401d21003a4100748000e56adc0ab5cb14e00729200e50801ca080394000327a0064e800c9b003935b4226800a4b80149680485aa400ac02e1380242680381d00703400e0580240a825014005061704550034a05bd138a3c0a9724112e291a5ba154b722691e81500e022479034b8048806c1528d822478044034069714912df8a2019054a340891dc09001e28003a5000d29002a17003d20476014 14 16383 6 63 11 2047 23 8388607
def cc_15_47 : Nat → List (Nat × Nat) := unpackCursorV4 0xb81b6c12d02570cac095412906437b7c2af50daef3542641ac4117e2af034c48950ceef1d42341a6410be296852b8633906408c0216860f781a1000d 0x8b580036a17fcd2000da0001a5000d490006902fc8a200692c0072400121424902200583c0078a0002940005200028100014a0002900034a400582c0016c0002d4003534006a600014b97f495001d1e5fc1540112794cc15002c1e00281000768000690000d180028100034800068c00349c00582c0036a0006d000352c006a500034997e891001d1e5f914401127924411002c1e0028100018dd83d1ab05a33000c620038bd82916b0322b001c520016dc01adab021b3000b620036bc01ad6b011ab001b5200769c00ed3401da6002a6ac004cc00a96aff12b008a4e00549a0229300251f002a3d0072d57ec59801cad5f815600d29c00e5340349f00393d00d27800e4e401c9900393100726000a4b401c9280486aa640cc01216a4802b00584e00909a0161300141f00283d00505c0120a40141100282100504000e0680140b000c5000b6d17a0d92f81aa5e734400d4d1740992ee92a5cf24400746000e5a2d98b25c7154b6428800e4800243448d064a5e0a9230110024180490140090812280d02400a5d734ab9c68c00295802d2a805a4abea48c01a8f801d1900095d0072aa00e52ad88a300292d00124a0021680042b00484a91208c00a0f80141e80582e0090520120880241080482000703a00e06801c0b00481508e0280129600542e005b580016a00369b002530003a300152d800e482f9836004860a5c0a80160f002418046014a5a0a80121000241c045014b9a4696c04d24402a48703408802801317002da600a84c00b8bc003176f89aede835500169b7c0d1406d2f004a590094a4012944025285d623ab9846c02a57801cae80393ab5e26d7bc1780242c8048520090a20121400042680084a00108c0121169582200483a90c06c00a0b80141680381d00703400e0580240a8430140090a14a41102100a5e435abb86ac01696af692b001a4600b48a01a8f801d1900395ab8c2ac00653401ca280292d00324a01216a9402b00184a00308c00a0f80141e80582e0090520120880241080482000703a00e06801c0b00481508202801292005c26005b4800368003a97002528003a300172b800e482f582e00485090a0880160f0024180400140090b12101100241803f0140094a00121429382248303407c02976c912e28a2481054a4c0880f4050025a6005a3c0170797a516af422b001b5abce6ac016d3800da6de325abb44ac03a93802524804a4200948201290001cad5c415601729c00e5340242d525056bcc09c012124024210048410090800060f400c1d00183600906b2000d00141700282d00703a00e06801c0b0048150780280ec0523f81a03a0140072816b44d01c80a5e434abc668c0029580352a806a4abc448c0168f80251900095a0012ac00e52ad60a300293e00527a01a4b801c9480392200724200e4800042e8048550090951f81180141680082500703a00e06801c0b00481507002800e5600542e007b6c0076c001a96000528003a30bc02d800e582e18aa00692c00724002a1b002418037014 15 32767 6 63 11 2047 23 8388607
def cc_15_48 : Nat → List (Nat × Nat) := unpackCursorV4 0x8f018c857d9e7d807b847b0179836a9e6a806a01680467816603571e2bd7250d2481238222821f86190d188117821682138613010e0a0d81088a0782010d0002 0x14f00d003528619244c3c2b92641529d82262045ac3e8ac006d6b0e9ab002b4e00369a01a96b0c12b00ba4e0094840068f80351c801a320034620068c000c9e80393500d24c00e4940242d53a05600307a0060e800c1b00483593006800a0b40141280381d00902a00714000da061923492e068006d0000d2861924492c04801b1780062ee1b35d0036b3854d5400da8800b4dc3468a00a9740152c802a550054a200a8eb0c11b00095d0012b200e554004a880094d00728a00a4a80149300485d0070b200e15401c2880483a92a06c00e0740240ab7315c0016a0002d0309922539044001480002d03099225380440018bd85916b0aa2b000c520036b5850d58035a7001b4d0054b584895801526802a4900548a00a90400ca680194900728a00650400c9e80393500525400a4980242d53705600909a00e12401c2280384100703a0120540062f801c5bc4a8ae00314c005af802b5b0056b400ad5f109ab000b5300369e00ad2c015a5002b47c3868c006d0c0052f800a5e00d4b601a9680352be172560014a600294800d27801a4e00d49601a92803523e112460034860069080151f802a3e00547600a8e80151b802a3600546600a8c8004af80395b0072ae00254c00ca780394b00728e00650c0149f80293b00527400a4dc0149b00293300724e01a49801c9280085f0090b60121680242bd360560010a600613c0242580484a00908f25011800c2180283f00507600a0dc0141980282f00505a00e0ac01c1480282700504a00a08c0141080381f00703a00a06c01c0b8048150070260031b302a3260136400149800e92000522000a400114700028c29a83200283000b05800208001410000a48005090002960014ac60e46c0038c0036db30693660c06c00504000717301a2a5ff35400349800e92000d22001a400114700068c24982a00283000b05800608001410000a38005070002920014a4609568001ac003ad730412e60705c005040002970005b6003b680016c8002d83029ac000b507242d800e582fe8aa002820001498006d7001dac001b540036a180cd2000da037b15c0072a17e851001410000a3c00b058022da0005b06013580016a00029800352c000a50bf82a801a4b001c90004860a680a80160f000d1e00582c 16 65535 7 127 11 2047 23 8388607
def cc_15_49 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0059f819d059a06998199019685958292867daa7590728671826e866d826a866982688265865b1559045704510c20621d851413138113011085019e01010002 0x62e1445942495281104f81a05d0140052418e8960035182c9124c7a06817005003528637244590248274152a482205b0140b40280064831d1ac006a30c722482700d02c80a006b400b002803a9431b9222c6154c5a28826c0902b80a63f45ac7c8ad8f0d6b1d9ab002b4e0056858e096b1b12b001a4e00348403a8f80351c80ea3200d46201a8c001cad62c15601729c00e50800c9f00193d00725a00e4aafc89300392558a24801216aa402b00b84e0090840120f40241d62903600906a2680d00141700282d00703a00e06801c0b0048150ac028007140005a8000b400194b98c895006d262d124401d478c708d3170aa5b0144b8a2692a41502882207c03400502003ad431912a5bf134c5a2481ec0d254012003b40007480036d43191a25a2154c60288140152a382200da3009e0698b89518b89a63012409c0881e80d25381204d0340f204803a5003c00a62e34458c2a98b45102602a5460440ee04800318000628001b60c686a80369b168132000a5cc664a803a9318d922001a3cc624696bc593178aa5c4144c5826812c192a282a07604494c06800a040015a0004940005260006080015a000293001d2580260f00262e008b5c0054a003a930075200029500052918a85131489a00985c003061680050006b766356acc2acc00358800e356604660078bc007174005b765b36acae6cc002d88075af65435d01d6b9944d68035ac806b58c9a6ad818d55b29aa00eb5200d6a201ad4000da7001b4d003698006d2800da364c345c8c688006d08015356412660054ba00a9680152c802a58c804ac00a956f292a002a5100349a00692800d23002a45c6a4880128f80151e80396ac562cc00657800cae80194e00729200650800ca080194000727a00e4e801c9c803938bf026c00e4d56209a00393100525a00a4a801493003925b3e2480121aaa203300485d0090b40121640242c6280560090aa2641500242880184d00309400611802422ca504400507c00a0f40141700482900504400a0840141000381d00703400e0580240a84a014c464898788d1b98aa542044944068003140015b461f364c446a9874d1006536006a68c2a4c801a9800052e61a254003499850913130b60039600090d128c192a082a4a1044a800a927c09003528613234c462b92801524f01a002c5e0018bb890d770f9aa800b4dc4468a02a97802529000a4e00d49200290800520800a4000d4758488d8004a680394500d24c00e4940042680084a00108c0121169f02200483a93a06c00a0b40141280381d00902b2701129e82249b034 16 65535 7 127 11 2047 23 8388607
def cc_15_50 : Nat → List (Nat × Nat) := unpackCursorV4 0xd107344c912d93b506c05aa1a555930a4428d122c2890a14484060828009e866e31a8465158c25e156c33790c462b18a4224143d50330003 0x1b822c003b400072816b44903780a6392340032800064c25881a65f568001ac000ad62f19aa63834401d4b801a9632f12a006a5000349997491000ca05ac1340072519704900242c0a70549600881b805000c98006c50c6e4696ac4925781a06d01401d68176c8d1688a25aa12414c0681b00532d23600ec686e28c803b1800062e6594540036d1928d932c1aa002a48bb44898d88d001cb42d0164c662a80064c2d489200484814a0892b80d03580a000a400050800028c00149842f344cac48995411001410000b4000328000250000c9842f254ca6488006503290920019400014980064a0005a4001a48ca0ad00035800362e64f35cc9c2b80064c001e28001b5c00d69001ad0004d2e0039500072717e84d2d409200b85c0050401a805001cac003930b4e2481a405001da8003950c642896984903400a5a51240ce02801ad43219225a4124a9c08819805001da600993c01707992d16b2522b64935ac906ac01ad3801da4803b4200768200ed000152d64225601349c00a93401cad631156c8e29c00e52401ca10039410072800064f800c9e80292d00525400a49801c92da11240090b553415805c2700484d00703a00e06801c0b0048150ca02801a9432191a2ce1241480a92b40d03200a360234b60288b344925602a0a30340c602801a9003100a643244b442a98c0512a60220610140158d97a11900062e645454c7c6c9910d5000530000a5000d490d7c9132111a5af164c5e2a80064c166092004860a960a8012120510224ab0340c002800b17002dae004a5001d49803a90005cae0019300090a0012123150224aa0340be028b2c4905002205e014 14 16383 6 63 11 2047 23 8388607
def cc_15_51 : Nat → List (Nat × Nat) := unpackCursorV4 0xb584b384aa13a981a705a4069995938c920391818f058e818e018b85888673aa71056e066b8561155f045d04570c2662258123842184181317810d1502950005 0xf14001ca85bc1241200299c8910004a8000940aac089a011b000e30002b68bac6c99c4d5006d36006a68cfe4c801a9800052e67e2540012a16ec4d001c9467d1240090d0304192aa82a08f0140012a000f14001ca8632134b7424823805006da05cd2446382696e44906002208d01401b8d99ed1a1b8a3200dc600018b99e915000db4648364cf26a800a9a2e61326702540012a000e5218d8a2631134b702480121a05f83255405411802800b5b002e36004a6001b4b8036940054b60009400090c00121633502a553044116028c684905e82a08a01400526001a9033991c319124cea0882240504400a000930ce669801a903390920bb04410e028036d0321922317134c602482e81104300a002c5e0058a59d8d77371aae7434dc8a68a0029780052900da4e00d49203690803520806a40ce24759c08d8054af00395200129c00253401c9d62f13600725a00e4aafe09300392562c24802a1780242900484d0090959a4118024228b90440090753440d80141700282d00703a00e06801c0b00481510a0298b84d18a8920b80449a0068210051ac9225c513462824933c1505b822083014c6e4896fc4d3168924ce02410402802f1a2f423266e4540036d18ecd93369aa006a686b04c99b095000d20001a300012a17105131609a3131240090d02d8192a902a00484099a068204050016280049500052800020c00162800294001b27801e130026b6008c6c0054c003697006d280029600052b19a8553348a200786c0010816dc05001eb7000d6dd228da0071a730a32801c610018bba4115406db768d36d01b6d9a28da8035b4806b68d0c6cd82cd95c11b200db6200d6c201ad80005af000b5d0016b8002d68005ab685355d026a8002d4800da767c34acf068c006d0801536802a6a0054d200a9a33b933002a65bdc4c800a9840052e800a5a0014ac00a9573792a002a4acd648c0128f80151e80096e0012da00257801cac8009520012a200254001ca562b14600727a00e4e801c9c803938bf626c00e4d58909a00393100525a00a4a801493003925b6c2480121b4024350048690090d19a0198024328b50640090c20021740042d0008560090ab544150024254cc04600507c00a0f40141700482900504400a0840141000381d00703400e0580240a8750146e06b00128c25b8220048300e802800a8c31e8a2002930b6a02997cda0005b0001b5cc926a803ad30035a466634400d6818f095001524665244007270b544d2da0924b605400909199011001410073014005041988db0035b437136400d6c0002d732c9aa001b4cc9068800a9a2f4132645254c7648800e4e16a09a5b31240090d02a4192a802a4b50440050401c805000630000c500196d9928d90005ae65835401d698db8d131f132644254bce48800e5831a0aa0039385a62696c84925983254f05415008800a0803880a63a3546e04896b84d25902a070014 16 65535 7 127 11 2047 23 8388607
def cc_15_52 : Nat → List (Nat × Nat) := unpackCursorV4 0x8fa48e038c838c018c008b027c1e7b02748d45de45014304410437932d152c022b0229042802270225042402238122821f86198c178416821503032400850001 0x1b1780062e807b5e0036b2006d4800da8801b50d464bc00696400d29001a510034a000293400525000a4600348ba849100151f001a3dd3e2bad60554004a6e6c145d3227b7684d400c96e361250150bc01217400c1680182a00304c0120966e81200481a1a002c012142b90224dc034d34489368152b88224d9034d3448936009005e2d69d4560036b5a70d5800da6801b45d364b5a6495803524801a4101728c00e51400c9d0019360090b55c015805c270048490090840121040242000183d0030740060d80241acd703400505c00a0b401c0d00381600969001693002dae00ea5c0094a000690000d1800b94c007281a5c1700242800b84c0090813580d06780a000c5f0178b7ac916b5822bead4560018a6002d7c00dad801b5a0036afaa4d58005a9801b4f00569c006d340052f806a5bd4e4b5a9095f4f12b000a5300349e00693802525804a4900348e00690c00d21001a410034800068fc00d1f001a3b00d4720068dc00d19801a320034620068c0004af80395bcd62ae00254c05ca7e9814d007297a5851ef28a280394300327e0064f400c9d801937c6a26a0064cc03497e1c12d0072577f849dab0928039230010be01216c0242d004857ade0ac00214c0242780b84e00909601212400c238048430090840121040242000183f00307a0060ec00c1d00183700306c0120d66a81a00183300505e00a0b80141680381f0090360120680240b8ce016007026dd4d300252055a05400908026005001520675154005281724050005b668336401b6b801ad634a1aa006b50d00690006d033a132002a58d264a800e4e19009a5c8124ab20c80121634902a00282012e02800758000e2800cb6ccf46c8036d71c49aa001b4ccf26899b8992f812a66d2440072c18d051001c9c31f134b8e2493501906102a4d30440050402580500052800285000148000a502239aa68f254d1c0a800a080006280009500012a00025022393268c2540012a1a2c4900052e000928001280003160005ac006d6cd128d9a20db000db068716c00128000f580005b6006b5800d6a001e9b001cb0003938bfa26970c4900543600282012a02800e50001c9c5c21241280297044904980a003c5c00f29802a1300362f003c590078a400f14401e2868435dcf46aba0cd372c9a2807a5e0054ba00a8eb3611b68215e0072b200e54801ca880395000129c00253401c9d63313600525a00a4a801493003925b7c24802a1780242e80483a9a406c00e07401c0d00381600902a248053399aa375244b7a26955c1504880a37535c 16 65535 7 127 11 2047 23 8388607
def cc_15_53 : Nat → List (Nat × Nat) := unpackCursorV4 0xcb04b924b783b603b581b580b482a59ea4829e0d6f5e6d835e9e5d82570d5504538341a441013e853c8427aa2603171e160214040d8d0c030c00021402000004 0x5a06bf2440012996041100162f000c5d0016bc026d64005a9000b510016a0002d3b611a4800b42001682002d0000526800a4a00148c00691760122006a3e00347bae0576e60aa80094dce028baf84f5af89a80192dc8424a0021340042500084600908b60011005c1f00483d0090343640580242857f0449de069ae48d27802a4ee034afa089ae4912be022000c5d0018aa02ad775e1aa800b4dd7668a01a96400528eba23ad7046c02a55801caa80094a00128c02a1780242c8048520090a20121400042680084a00108c012116bd82200483a9da06c00a0b80141680381a00702c01316002dae005c6c01b4d801298000528000a400152b800e5435b0360048600150b8012142bd0220d80140018be00b1780062e80ab5fd9c6ba006d6f661abead3550036a6002d3c005a6800b4b00168fb20d14005a1800a5f0014bc01296c0252c800a570014a600294800528800a5000149e00293800525806a4900148e00290c00521000a410014800068fc0351dec623ad8646faf48d800d1980a95fd6e2ba00e56f5a8abdee1550072a600253c004a680094b00128f9bc514004a180193f0072779044dc00c9980692fc4225a00e4af00093b5e12500724601217c0542f00485b0090b200215c024298048520090a20121400042780084d0010960021280042380084600908b5e41100042180183f0090760120e80241bcec03600306600a0bc0141700282d00703e01206c0240d0048171ae02c00e04e758220048301ac02800317400e2a800b560176aa006d28005a3006a390034620065371f8a280b93dd6626b8804b5ae89280085a0010ac00613400c2500184600908b3a811005c1f0048390090640120c40241800282e00505a0120686a80b004b580154b802f1600062800ab6c0194d801298000d20001a30d620d8012182bc02a00b84c0090813a40d0024285770449d00680120600262e00bb4c01549802f1780062e80ab5e0036ba0329780252c804a520094a2012943578aede815500129b9b851400c9ee3e135c3e25ad704975702f0048590090a40121440242800084d00109400211802422d7604400307a0060e800c1b0048359ce06800a0b80141680481a1a802c00a500035286a2244c3c259ab0152ba022009b5c0054a000a540064a6001c5e0018ba00ad64005a880bb490016820329780352c80ca5200d4a201a94000526800a4a00148da9491750922001a3e003465aac5771d8aa80094dcda28ba704f6f389ae1d12d6b624a0121740242d6aa0560090ab3881500042680084a00108c012116b982200b83e00906400a0b80141680481a1a602c0068c31c89a4e10340016b4002d58015a7001b4d0014ac01a95405d27004a4200347c01a8e400d19001a31003461a6c536f18a280193dc7026a01a4b75409280085d0090aa0060f400c1d00183600906b3800d00141680082500903434805800d2400a84c0038a0006d000352c00a84c00f8d8007183531b6001b60d4a6a801a96000528001a4000d4700068c0054360048409be068006d70035a400a83c00369c01ad2400da1001b4100368001e8f800d1c801a320034620068c3510a6e37145d4027ad644d74d096ddb12501507c0120f40240d0d10160034a1a8091000c964de024 16 65535 7 127 11 2047 23 8388607
def cc_15_54 : Nat → List (Nat × Nat) := unpackCursorV4 0xbd00bc02b018ae83ad829ba4958c9501930483208300828182017e0857cd5603471e46023f8d3f013c853a8425aa2403151e140212040b8d0a030a0000140000 0x62e6de050dd08bc003177739af001b5ddcc4bc00a977728af6e415ddc62b800e565b88aaedf1520072a200e540004a6e7a14500327b9284d401496dd0125dba0bc0121740240d0e20160016980268f005c1e6c1244b1e0880071780062e800b5e00d6b2002d48005a8800b5000169db6cd24005a1000b4100168000293400525000a4600548bb0091004d1f002a3ddb42bb920554004a6e79145dac27adb84d401496dcf12500109a00212800423004845b1c08802e0f80241e80481a1c202c00f170035a6001b4001349800a90001cac368154c8e26972c49005c260038401c0028002570005a06bf2440012996341100062f67b45adae8ac00314800dad6d635600369a006d2400da2801b410054b5af895801526802a4900548a00a904004af0009526d028c00e51400c9d00193600525400a4980242d58c05600909a00e12401c2280384100703a01205400526000b48da8ad000358001e2e60335cda64b8da053001ca06d205c0018be00317b7822deee45add28afb7115800629800c520016be006d6c00dad001b57db26ac002d4c00da7806b4e00369a00297c0152d802a5a0054afaf495800529802a4f01349c00a93400d1f801a3b00346e0068cc004af80395bcf02ae00254f6c0a7ed514d00729600e527688a3b6514500728600e50400c9f80193d0032760064df2309a80193300525e00a4b401495802927b9424a00a48c0042f80485b0090b401215ec582b00085300909e02e1380242680183f0030760060dc00c1980282f00505600609c0141180381f0090360120680240b8df016007027628150024200de0140018b4003158005ad000b5601568c006d1403524800a410012bb9d8554054a6ecf145c4825ad904940042e80085a0010ac012156c482a00a84e009092012108024208048400030740060d80141700282d0090343740580262c00bb5c0178d802ad7000da800ca6c0094c0002940005206cd06c0090c002a170024285880449e606800a500035286c1234c46259b2c1527901a002b5000f4b800a540064a6002c590038a2002d78005ae80ab4e0036840329780352c80ca5200d4a201a94000527000a4200347a0068e800d1b6c4235d80469b28577228aaebb14dbe028a0064f72209ae2212d6c624a0121740242d6c90560090ab3d01500542700484200307a0060e800c1b0048359e206800a0b80141680481a1b802c002903390a25840440058bc003174005a6801b450154bc01294800527006a4900148400290400520001a3600d46bae8576eb0aa80094dce228a01a4b76389280084d00109400211802422d8304400307a0120d40141680182500903436c0580051c00b83c0016a0002d000352c00b83c0138d000318362a2c000c50d886a80029800352c000a5000d4700068c0024305820540170980029300351c00b82c00149c01a92400521000a410014800028f804d1c800a320014620028c3608a6e43145d7227b7344d75f896b6012501705c0120b40240d0da016 16 65535 7 127 11 2047 23 8388607
def cc_15_55 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a008b1e5fd7590d58025781568253864d8c4d014b04460a3f8d223b1c0c1b810ba00b010a810a800a0106080502040203020281028002800280028002800005 0x56b5b1cd5800da6802b450014bdbf896b3f92b000a5200349c00692800d23001a4200347c00a8e800d1b001a320072b59f455800ca500194600d25c00e4b40242d59505600309a0121140241680182900304a0060840062f801c5b0038ae00314c005af802b5b0056b400ad5f631ab000b5300369e006d3400da5801b4700568a006d0c0052f800a5e00d4b601a9680352beff2560014a600294800d23801a4600d48a0068fc00d1f002a3b0054740068dc00d1b001a3300346400257c01cade7c1570012a600653c00ca580194700328600a4fc0149e80293b00526f7504d40149980692f00d25a00e4ac01c94806927dfa24a00e48c01c9080085f0090b60121680242bd940560010a600613c00c2680184b00308e01211400c2180283f0050760060dc0141980282f00505a0060ac00c1480182700304a00608c00c1080381f0090360120680240b8e6016007026002db37a9b2001b4c001690002d10005a06c5264013498002902c983200b84c00108000a0800052c002858005020002960014ac00cb6cdf44d9be45b001cb06f806c00504000318000628006b6800d6c0002d737a1aa001b4cd884a8026932c902a00b84c005040002d7000e28000b5000168000a08000636001c680018c80031837aa2c000c50dda6d8006d837a1aa0028200036b800ed6000daa001b500134b800a94001c9c37b134ba624802e17001c280028201ca0280035bb7dab56f7566001ac40071ab7b233006c5e0038ba002db8035b56f33660016c4006d7800dae801b5c00369c006d28035a4806b48003684006d0400da0002a6ad864cc0269780152e809a5c0034940069180251f002a3dde42ba00e567030aa80395100329b9305140349e803939c0426a00e4c401496dd21250090d564419805c2f00485d0170b800612800c2300283e00507a00a0b80241480282200504200a0800240d0e4016001ad9ba15936da32000b5c00d690002d0361132009a3c00146164019005c1e0008300076b000317400e2a800b56dd06aa002d3800da5000b460016840029740152a802a3d0014720028d4005188039590012a2006537258a2e7b13d007273bbc4d401c9880292dba224a0021740242a80483d0010720020d40041880481a1c602c002d20005ac000b580018d9ba1160006286ed36cdd84d9bac5b001cb06ea06c0016b9b88540005ae6e11500018b9b8054001e2e6e245cdc26b9b80971b98ae6de05c 16 65535 7 127 11 2047 23 8388607
def cc_15_56 : Nat → List (Nat × Nat) := unpackCursorV4 0x97063f589fa00ee1e770037c7967aead0d53862823506767d0c3e409b280d8026c0035c099e20cc06650229921343099024a841d500ea00740239811ac403d341e00001e 0x9ad80271b003db6000b400054c0032970065280029600052b1c7c553648a26aa134003adc0035b400637000c6d0018bc00716400629000c510018a0032dbb969b680cb6ce526d401ada4035b4725366dee6cbb70d90065b1006b6100d6c0002d78005ae800b5c0016b4002d5b8b1aaf0a3540016a4006d3800da6801b4c003694006d1b7b1a2ed934400368400a9b401535002a690054d1c9099801532ead2640054c20029740052d000a560054abb2095000d26801a4a00348c00a91754922004a3e00547bc805b401cb4e611650072c2002577480aa80194dcc028b8944f401c9cb9813500726200a4b6fb09280486d0090d40121a40243471e0660090cb4181900243080085d0010b40021580242ad9605400309a00612800c23004845a0408800a0f80141e80282e00905200a088014108028200090343c00580062f000c5a0018ac003148005ad000b5600d69c006d340052e802a5500549a00292400522800a41e3829a00e5272f0a280394100327b9744d401496de21250010ba0121540242680084900108a0021040240d0ef0160016ba00ad54015a56a83460014bc0029680052b000a5200349dc6892b2f123001a4200147c00a8e80051b000a320012b400255801ca565c14600d25c00e4b40042e8048550090954041180241680082900104a0020840062f800c5b0018ae00314c005af800b5d0016b6002d5c015aa800b5300369e00ad2c015a5002b47d4e68c006d0c0052b800a5600d4aa00693c00d27006a4b00d49401a91f8d923001a430034840028fc0051f002a3b0054740028dc0051b000a3300146400257c004ad8009570012a600653c01ca5e5b14700328600a4fc0149e80293b00526f7844d40149980692f00d25a00e4ac01c94806927e3224a00e48c01c9080085f0010ba00216c0042b8048550010a600613c0242580484a00908f40011800c2180283f0050760020dc0141980282f00505a0020ac0041480082700104a00208c0041080381f0090360120680240b8ee016007026002d7000dac000b540016a0006d33769a2007a5c0034a1a989100542e0018509fe08800a08000eb0001c5000d6d001ad80005ae001b4cde868801e9735292200a85c9fc08800a080005b6003b680016c8002d8003d36002a60007270e484d2f009200a86c0070c000a0807680a006d6e001adbc5d1b400e34ef74650038c20031778b22a800b6e0016da002db0005af000b5a00d6b201ad60005a9000b510016a0006d38035a56f334600368401e9b801536807a6c0014b4002958015256a424600947c00a8f78a8b6803969c162ca00e584004aee8515500d27a00e4e70209a80393100525b77c4940543700486d0150d80021680042b00484a9fa08c00a0f80141e80282e00905200a088014108028200090343b005800e36006c580018a0006da3739b270c35400f4980069035191a00a84c0030813f00d001da6000c5e0018b400315800629000b5a0016adb9cd1800da2802a4d00349200691400d20801a3d00546a002577420aae5a14d007293c4851401ca080393900326200a4b6ef09280484d00309200611400c2080183d00906a0120687580b000c580018b00075b37aa366e735c0036a1c409b3878b6003960e1c0d8006d3003d1e00a83cd444693ec0d000e2f006c590038a400714400e28000b5e0016bbc30d3800da4801b42003682006d0003d27002a4d00347a0068e800d1b002a35d42469c2c5772c8aaf0714d71228a0064f72c09a80292dbba24a02a1380242680183d0030740060d80241acfa0340090343a805801eb6006c5c0018a001e9700152800396870a2c9a08512ec89200a85c0070a03a405000cae001b40d404680064f27c81a000c5d0018b200315400628e5a35d0036b3c20d5400da8800b4de0e68a00a9740152c802a550054a200a8eb4f91b3851560072aa002528004a300193e00326400a4a80149300485d0070b200e15401c2880483a9f006c00e0740240a800b5c0018b000f5b302a3670536c0036c1c109b1c28ae003950e060d800317c0362f000c5de266bfc44d7400dad801b59e1a6afb70d5400da9801b5100169e002d34005a5800b47e1468a002d0c0152f807a5e0054ba00293c00525800a470014860068fc0151d802a3a00546fa788d800d19f0915fe0c2ba00e56c01cacf021577042aa00e54c01ca880094f00129a00252c004a3e811450012860064fc01c9de5713700326600a4bc0149680292b00524f7604940149180485f0150bc0121740042780084b00108e00210c00c1f80483b0090740120de7b81b00183300505e00a0ac0041380282300703e01206c0240d0048171d002c00e04c0362f000c5d0016ba002d6400daa800b5100169a006d140152e801a590034aa00694400d1e802a35e002ba00e5673f8aa80395100129b9f851401496dd51250090ba00616400c2a80185100307a0120d40240d0e7016 17 131071 7 127 11 2047 23 8388607
def cc_15_57 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a029706960295029206910291008e068d028c028c0089067e954fde24d62382228220841f821e821d821b841a82198219011606100c0f810d840b8402130004 0x7a300f703473c25422c13473e1240f60441c30347340240f50341c20240099401c101473c34417215473b1440f40547380441c0024007a30476034736254205134739124475044517034738024468034512024009940511014736344122154735144467054734044510024000c60000c50001b60742354007a6c17c264000a5c741254009a4c230244001a3c73f23447b16473d15452014473a1340f30647370541bf044733034002810000c5f004c5e000c5d000b5f000b5e001b5b001b59000b57000b53000b52000b51000b50000b4f000b4e000b4b009b49000b47000b43000b42000b41000b40001a5f007a5e001a5b001a59000a57001a53001a52001a51001a50000a4f000a4d000a4b000a4a000a47000a46001a457a3244000a43001a3f004a3e001a3d00795f79e15d00295b79b1574f715500295300094f00094d00094b00094779714500094300993f79213d00293b78e13758b13500293300192f00192d00192b00192778412500192300785f77605d00385b77305718c05500385300084f00084d00084b00084776a04500084300983f75c03d00383b75803723f03500383300182f00182d00182b00182774302500182300281f00381b732017002813000c5f000c5e009c5b8ea45a8e74578d8456000c53000c52000b5f001b5b001b5a001b578cf356000b53001b4f004b4e001b4d000a5f002a5b8b3257000a53009a4f8ab24d002a4b002a4989d2476d0245002a43002a41001a3f001a3d001a3b001a3787e235001a3300095f00395b85515700095300994f83e14d00394b00394982d1473b614500394300394100193f00193d00193b00193780113500193300292f00392b7aa12700292300085f00485b00485a00485773105600085300184f00184e00184d00183f00183e00183b00483900183300183200183100183000282f00482b00482a00482746402600282300381f00481b00481a0048170f1016003813000a50002850000a5000295072c36472f26472e06400282037315c003950000c50000b40000b50000b40000c5072c26472b25472a244000b5c000b4c000b5c000b4c000a30006d6c72846c72736c000b4072616c003960002d6c00bc6c00ab6c000b40004a6000ca5c00ca5000486000485871f05459904450503437315c004a50004850598044504034002a500029506cb1446ac13400cb6c006b68723364006b60000b5c70b354001b4c6da344002a687222646ca2546ab24462613c003930004868721064597054503044002820002c50000a30004950002940 16 65535 7 127 11 2047 24 16777215
def cc_15_58 : Nat → List (Nat × Nat) := unpackCursorV4 0xd107383b07ab82a52684494364049001f147c01ec17615c066f05b816915a40660d88460097825e017025c0168248487aa0e402060608006 0x520000b40ebe489d785100262f000c5d00169a002d28005a3001b45ed068801e97800d29000a4e01349200290800520800a400034740068dbb30aecc715500129bd9051400c9ef6013501325bd74494004268038450030740060d804c130038250014980228e000e28008b580016a003ad20005a0000a500014800260b001c10000b500016800269600449e00ec680018c1d6d16000628000b600136b0002d4000d3075a254011499d6415004c1e0038300098a003ad200252800c85c01d69c012d24025a1004b4100968003693802524804a42009482012903ab0a6f40145ea827b2bc4d7a6896d4e12501909c00e13401c0d736016003461d50d5003da074f13ce920a9d4c113a01aa73e134a98249cd415099022734014009681d2011003d28750244e9e2b84c4153a382274d3442600a9d14110045ae001a5000f49800654004c9874601c00f461d200b003c9874803c013281d1813003d1f00ea3900f46403a8c403d1800d94e01329203650804ca0809940e9409bcd4117a481eca8035e8e05bce4097a280ed470150098bc00317403daf00eb5900f6a403ad4403da8000b4d001694002d1bab9a2f553440034b200294404d24800a4100947200e8c7a90aecae15500129bd44517a709ef3f135e9825b53449401c2e80385ae960ac00e1549782a00084d00109400211801c22f4404400307c0060f404c17003822007035ccc05800e28000b50001680032973a012a007a4c2fa4880268f11891a73c1548fa2894884d39b02a0f904438a06800a04004da8740254a42269cec490e201a73502400968001290003da87403448f82a9cf85107c02a739044 14 16383 6 63 11 2047 23 8388607
def cc_15_59 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c026c19b02642980660097064857479c82692570d58115c152153c34e05341481508618a86000c303000b04281051414005000c2000c000 0xefc6a801e8c3bc816001a40ef2089df0d5003da077b154ef4289de00f00062d000c56013692002d040052e800a5a0014ac006957c112a007a4e00349200690800d20801a4000947c0068f4004aef8115500f29bdfc517be89ed6a13500325bddc4940042d00085600f08c00e11400c168038250036b8022d200462c001c500036a000294006d26001a4000146001e0f001c18008c6c01b6d8006d80005a8000b40eea4d800698003d2e001a50ee848801e17001c2874b0240096a001294006d2600c85c009480026d03b892276e13c424069d28093aa12a211034e92049d18090004a074d3540134a1db8573a281a76d024e806a9cec552670a273903441e049ce00500262c803c5101b6bc026d6406da9009b510136a0002d38005a1001a5d0034b5dc895800d2af5525400f49c0069080251f001a3dee02bbd04557b78a6cd2145ed827b5504d400c96f6b1250010bc00217403c2700384200707a00e0ebac81b00383541c0680060b400c1500182600704bd1009001c0d73701601949c01290803d1f001a32ed229bd8c517b389ecc813501325bd7c49404c13003825ece6a9d88093b19aa009a50ec2269d78493b282e009940ec4099d8cd125e8aa761144 14 16383 6 63 11 2047 23 8388607
def cc_15_60 : Nat → List (Nat × Nat) := unpackCursorV4 0x84bd0709fc4bc4d7688ec05ce2af6a5e80b1316202b83483c8e090a4a0443a1a7010e0017142c08560888910c120843c1425504800318030c0600003 0x31680062b009b490016820029740052d000a560034abe8495003d27001a4900348400690400d20004a3e00347a002568004ab00794600528a0064b40149280085dede0aa01e137cf822f6603d48c06a0060b7a9012801b5c00d69001b16000e28001b500014a002a93000d20000a3000f27800a4c00363600ab6c0036c0002d40005a079d26c0034c001e97000d2879c24400f2b800a543c5092004b500094a002a930064ae004a400136a1e64952be09a789124eca0780131640162880ab5e0136b202ad4804da8809b5000169c002d0800d2e801a5af344ac006957c592a007a4e0034840128f800d1e80095e0012ba01e538014a100293d005275e3c4d80149ad8013400325a0064a800c93002925f10249e60177a082af8104d32408bd900f52281a80182dea204a00a0779e80a80aa4e00948401e8f800d1900992600524be58137a6822f7e03d32206a0260b7ca012f94344001481db41100262f000c5d00169a002d28005a3001b45f2a68801e97800d29000a4e01349200290800520800a400034740068d8004a68029450032740064d804c93002925efa0ba64015400426f6c04500307bd300d404c16f9302500149801a8e000e28006b580016a002ed20005a0000a500014800264b001490000b500016800269600349e00bc680018c1e4516000628000b600136b0002d4000d3079025400d499e3c55004c9e0029300098a002ed200252800c95c01769c012d24025a1004b4100968002a93802524804a42009482012900064a700294df1809bd00117be01e98f035ec605a9080940140ef3c01500d6b800694003d26001950013281d8807003d1f00ba3900f46402e8c403d1800a94e01329202a50804ca0809940f1209bcec117bd81e98e035f0c05bcf8097b080ea4101500968001e8c3bc81e007b50f0e689360553c30a277805c0098bc00317403daf00bb5900f6a402ed4403da8000b4d001694002d1bc69a2f8b3440034b200294404d24800a4100947200a8c4014ae80295af142ac00a5566e8aa00094d001294002518014a2f8814400327c0064f404c97002922eee0ba63415400426f6b045f0a07bcfc0d7b0016a4002500503bce8054065a7004b420134720028c7c18a6f7c14500f27be004d7bf096d6b12500f06c00e0d7be12a566134ef6248006943c012277a124 15 32767 6 63 11 2047 23 8388607
def cc_15_61 : Nat → List (Nat × Nat) := unpackCursorV4 0xa88ca703a485a401a1859e869e019d819b059a02970696029502920690047b2a7904770475046f0c3e623e00380c338933802d8c290907c30780018c01800003 0x3c5c0116b800a94004d26009a400052a000a523e00a27bf13401d0b80060c23980a5a514424e0491c8053d98a25a4134e6c0884980923880a003920f704b00168c3dd89a1250248e0028016943da9225a6154f642884900923780a46e024003041ee0d62d191a0059308da049edc05002da046c0140134a1ed4912d1092122054e6a0891ac0523401a12101400b280480053d99a25a6254f6448919c1539a02211f01400768000e50004c9600b84cf7a8b5ef115bdd1ad7b935600769c00ed0bdb12d7b425600349c00690804d1f005a390134640168c402d1800295af622ac03a538014a100293d005275ec04d80149ada113400725c00a4b40242d73305601d09c01210800c1f00183d00905a0120abd601300482523c04800a0740140d00281600902b198050025a0001a4000346000a04000d20001a3000b27001a0b000d20001a3000b2700220b000da8001b4000b4b001694000d267ae244009479eb45100449e7ac04400d07800a040006b77fd56aff6acc00358800e357fa4660098bc007174005b77f536afe26cc002d8804daf7ee35d0136b9facd6802dac805b58fce6adf8cd55b29aa009b5200b6a2016d4000da7001b4d003698006d2800da37e2345fb8688006d08015357d72660054ba00a9680152c802a58fac4ac00a956e512a002a5100349a00692800d23002a45f9648800e8f80151e80396af822cc00e57401cad0039590072b1ef855801caaa6b1540072a200653400ca500194600728bebc5100149f00293d00525c00e4a4014910029210052400121ab9903300185e0030ba006138024248018420030820061000241e80483a0090720120e3d581b0048352e00680120c40141680282a00504c0120963281200381d00703400e0580240a8f201400d692006d0403524800a4101928c00a51406426fa9045f0607a6580d7b4816a490250176b8012d4000da000aa5c0094a00029000051800c94c00528001ed2400da0808a49001482032537d30a2fa213d9f626be584b6c789280c84600708a03ad70025a8001b4001b4b801294000520000a3001909800e10000da7801b4e009696012d24005a3801b43003684006d0400da0000a4f00149c01292c02524800a4700148600290800520800a4000147e0028f800d1d801a3900146e0028cc00519000a3100146003253fd40a680294bf4e28fe2c514014a180793ff4227a00a4efce09bcfa1350052660264bfca89680292bf2024f6384940149180c84ff4a09a00e12fd2023f5504500708601e0ffc101e80383bee806e6540d401c1980982fed005a00e0afad013a4802500704600a07c01c0df4201700502602ed38025a1009a3900146201e4d80149afa204dea808a01e0f7d001af6702d48e04be8095000d20753024 16 65535 7 127 11 2047 23 8388607
def cc_15_62 : Nat → List (Nat × Nat) := unpackCursorV4 0xf417c43cd931c6c11afc2ba16955993258391164018b1614684060c17e15f02761932a46190063e08e4537089d025088c21d182150410004 0x5b50fb2489f205124081210e01400969803a4f005c1e7e145afc08adf7cd6bef1ab005b4e009692012d08025a0804b400054b5f6095807527002a4d0072b5f1c55805ca700394d0090b5cfc15bee8270048490090840121040242000183e00307a00a0b40141500282600904b20009001c0e80381a00702c0120548680a005a50fb24689d8553d909a17a024218028d808d3d98aa2751348fa0885e40908580a005a40214029f64913e30a247c054e7c088424050056365d04640018b9f6d153ea1b27da3540014c000294002d2435f244fb046800e583e28aa0039484e8289ec44d23d83273d0540030605e00908400a002c5c00d6b800e94004d26009a400072a000e523e00a27b01340170b80060c08380a2721442ee048418053e20a2271134e780885d80908280a002920fa04b00168c3e989a175024208028016943e692226f154f862885d00908180a102014003241f40d6002d1826e134f9e04840405002da01000140134a1f3491136892172054e760883fc053eaa2d7d4456fa46b5f44d58015a7002b42f9c4b5f3095800d27001a4201347c0168e404d19005a3100b46000e56be10ab00b94e00728400e4f401c9d7bf13600726a9b04d00149700292d0090b5ce815805c2700484200307c0060f40241680482af5a04c012094b881200381d00703400e0580240a8fe01400b4a1f208d2dd0aa7c31342ae0491e80518e11a7c4154b722683e4110ab01247901400b4811e0053e41227c61441f00a9ce41123b80a4760441ee06800b140055ae5ba35401b6989d8d13e212a7b32440012a000250002c9c317134f8c2491d41507b0220018202aa0283d40d0aa00a0059402a6029f10d113792a7c32441e80a9ce0110a900a00dc6c4f68c8003173e522a7bc364f926a800298000528005a48636489f1c8d0014b07c51540052916e0513e109a0f3064e6e0a80060c0a881247401400568000e5000149800182000568000a4c004c9600e83c 14 16383 6 63 11 2047 23 8388607
def cc_15_63 : Nat → List (Nat × Nat) := unpackCursorV4 0xbd2554ea432957fabd15e42ea47122f4d742b055231ed4ec47223521988c445a42c09508a044462108f887442e60b6039008a002 0x2a307d314400293048f0147f9368000b60001b5c7df354009b4c005b48800344005b407d2254002a487ff2447ba1540039487fe14400292000483818103448e02411b0140029207fc36c005b68371364005b60000b5c7f3354001b4c7de344002a685d02647db2547d124400396827b1647ca1547b914400292000483818003448d02411a014000c60000c5000cb6c7e0364000b5c7f2354009b4c36e3447d42647da2545cf2447bc1647c915427a14400292000486074205400483817f03448c0241190147d03543702447b815448b034118014370458004b4000484048a0241170147cf2340019400019307b70347f9568000d60002b585ce3547ce344009a5c005a587f8254005a50001a4c7f72440039582791547b61440018404890340048287f6024116014001830005c507cd2347b5134488024115014009b405cd23427813417d0444870241140147f446c009c68371464009c60000c5c7f3454001b687e03647f2354002a485cc2447cc2340039482771447b413400486817c064741054001830486024113014000a40002940000a3000293042f3447f02447ef144002920000b4000184000094000193042f2547ed2440018407ec024001840000a4c001828000b48001a487ea568000d60005c5c7e935c7e805c001830002920000a38002938000a480029487e6568000d60009b5c7e525c7e415c002920004c50001b5c005b48005b4000ea5c00b95c0029200048500048387ae034485024112014004858004830484024111014004b5000485074004448302411001448202410f014 13 8191 5 31 11 2047 24 16777215
def cc_15_64 : Nat → List (Nat × Nat) := unpackCursorV4 0x9f859d059295920191028f83809e7f82790d788177827603671e66025f8d5d845d8053945380530150854d864d804c034b814b014885468431aa02de02010004 0x6432347b31244af0444ad0241450147d92347b51447b21244ac02414401400ec687e046481e454009b6864a36481d354003b40000a507d82446422340039687b41648091540039307b11240048684ae0647510540048404ab02414301414201480814414101400485075004414001481b45a81a45600eb5a819356006b4e003b4200ea36002a3500395a80715600193d00193500292d00392500485a74e05600184e00184d00e83e00483900483200483100483000282a00282600381d00381a00381600481513f014004b4800b84c005b5c004b50003b4000ea4c002a4000b95c00393081705c00485000e84c0048404aa02413e01413d01474d04413c01400395080614413b01481545a814456009b5a813356005b4e004b42009a36002a3500395a80415600194e00194d00993e00393900393200393100393000292a00292600485a74c05600183d00183500282d00482500381d00381a00381600481513a014003a4800b84c006c5c003c50003b40009a3c002a3081115c00395000993c0039307b012400b85c004840139014003c50003b50009a4800c85c009b4e003b49003b42003b41003b40007a4e003a49003a42003a41003a4080e14d63214580c13d7b513580812d7c812500c84e00484d00481a4a901600193080c254009a4080512c74a05480b0446322547c61346301244a80541320444a7014808344131054747044003b40746044009a5080624480515c130054745044008b5c001a5000195000d94c003c5e000c5d001b59000b5100eb49000b4100da5e009a5900da52009a51009a50000a4d000a4a000a4680f24580d244003a3e003a3280a15d7b415500094d80914580713d7c713580412d63112500485d00485a80305600485512f05400084d00084a00084600484574404400e83e00483200182e00182d00481a4a6016000c5f00ec5b82b45a829457826456000c53000b5f009b5b82435a82235781f356000b53003b4f003b4e004b4b004b49003b47003b43003b42003b41003b40000a5f002a5b81c257000a5300ea4f81824d002a4b8162477dc245002a43009a3f81223d002a3b810237646235002a3300095f00395b00395a00395780215600095300194f00194e00194d00393f00993e00393b00393900393700393300393200393100393000292f00392b00392a0039277af12600292300085f00485b00485a00485774305600085300484f00e84e00484b00484900384700484300484200484100484000183f00183e00183d00282f00482b00482a0048274a502600282300381f00381d00381b00381a00381700381600481511d014003813370358003a307bb14400393011c014 16 65535 7 127 11 2047 24 16777215
def cc_15_65 : Nat → List (Nat × Nat) := unpackCursorV4 0xaed7a80da702a681a582a286a2019d0a9c02958d8f0d8a0a8902828d80847e84788c5b3b59834a9e4982430d41043f832da42c031d1e1c02158d138412030024 0xc5f001c5b001c5a001c57853456000c53000b5f000b5e009b5b009b5a009b57851356000b53000b52001b4f001b4e001b4b001b4a001b47001b46001b43001b42000a5f002a5b84c257000a53001a4f001a4d001a4b001a47845245001a43009a3f009a3d002a3b002a39009a3783f235002a33002a3100095f00395b00395700095300194f00194b00194a00194700194600194300393700993600393500292f00392b00392700292300085f00485b00485a00485775c05600085300184f00184b00184700184300183f00183d00383b00383900183700183500183300183100282f00482b00482a0048274bb02600282300381f00381d00181b003817004815003813000d6c838564836464000b5c003b58000b54000b50008b48000b4075b06400184000e83c000830000b48001848001820000b58001a5800dc6c83c36c83b26c002a6083a06c001830000b5c000c6c003c68000c64000c60838458000c503dd16c003960830154001830000b4c00e83c008c68000c60836458000c50000b60009b58000b5082f15400993c00393000486075a05400e84c002b5c003b58002b54002b50008b48001b40002a586d325483224400184000e83c0028304ba024002c5c003c58002c54002c506d324c002a403c115c0039507c0124001830002a3c00e82c008c58002c50002b5083224c002a40009a3c002a3000993c0039307bf12400485000e84c4b9024003c50000b50000b40001820000b50000b40009a4800e83c000c60000c50009b68009b60000b5c830354003b4c82f254008a4c75905400e84c001820000d6e83d56a839566000d62000c6e009c6a837466000c62003c5e003c5d003c5c001b6a835366008b5e001b5d008b5c004b4e001b4d83425d002a597e7255002a51009a4d002a49833245002a41001a3d83123500396a82e16600995e00395d00994e00394d00994c00394900394200394100394000193d00393500392a7be12600486a75806600e85e00485d00e85c00184e00184d00183e00483900183200183100183000482a4b802600381a0018160048304b702414f014000b5600eb55007b4e003b4281524d64924500ea3d82c23500095d00395500193d00093500392a7bd12600085a00085600184e00184d00e83e00483900483200483100483000482a4b602600381d00381a00381600481514e014004b5800c85c00ec58000c5000db6c004b60003b4000c96c00393082a06c00486075705400e84c00484014d01400485075604400482814c014004c5c00eb4c00c84c00ec5e000c5d00db5e004b59004b52004b51004b5082825d7e0255000a4d81e24581423d64823500c95e00395d00392a7bc12682705e00485900485200485100485000084d00084a00084600484575504400183e00183d00482a4b502600381d00381a00381600481514b0140039307bb12414a014000b56009b5500db4e004b4281b24d7df245009a3d82523500095a00095600194e00194d00993e00393900393200393100393000392a7ba12600085d00485500183d00083500482a4b402600381d00381a003816004815149014003a5800c85c007c6c003c60009b58000b50003b4082316c00396080f15400993c00393000c86c00484014801400395080e144003928147014003c5c009b4c00c84c009c5e000c5d007b5e003b59003b52003b51003b5082125d64a255000a4d81d24581a23d7de23582015e00395900395200395100395000094d00094a00094600394580d14400193e00193d00392a7b912600c85e00485d00482a4b302600381d00381a003816004815146014 16 65535 7 127 11 2047 24 16777215
def cc_15_66 : Nat → List (Nat × Nat) := unpackCursorV4 0xaf84a613a385a1059e06939591848f84898c58e25801491e49003a1e37853584350132852913288127822603258125012285139e13801301118311010f04001e 0x85f344000a50000a4076d044001c6881446486445400db6c009b68863364009b60000b5c86235486026c002a6000095080414400393885e13400486819006476c05416001432d1347c412418f0444d002415f0147cd2447c81347c31244cf02415e0143ba2447c613432c1244ce05418e04415d01400bc687e046485c454009b683bb36485b354002b40002a687cc26485a254002a300009507c714432b1347c212400486818d06476b0540048404cd02415c014001c50004a50001a40000830001c50001a4000da3c00784c004d6c008c6c001b6000db5c00db50001a60001a5885825485724400786c000840803024003d6e000d6d00dc6e87b46d00dc6c87846a009c69009c688744668394653ce46400dc62009c61009c60000c5e000c5d000c5c000c5a000c56873455870454000c52001b6d001b6a001b69001b6886f366001b65826364001b61000b5d000b5a000b56001b5586d354004b4e001b4d86626d002a697f1265002a61000a5d86525585d24d002a49678245002a41001a3d85923500096e00096d00095e00395900095200095100095000394d00394a00394900394882e14600394532a14400394100193d00193a00193600393580213400392a7c112600486d00486a00486900486885606600486518c06400486100085d00085a00085600485576a05400184e00184d00183e00483900183200183100183000482a4cc02600381d00381a003816004815150014769044001c5e000c5d00cb5e004b52000b4e009b49000b42000b41000b4085425d84a255000a4d850245009a3d84223500094d00394500993600393500084d00084a00084600484576804400183d00183500482a4cb02600381d004815009c5e000c5d001b5d001b59001b55001b5185225d002a59843255002a51000a4d84f245001a3d84923500095d00095900395500095100094d00394500193a00193600485d00385900385500385100482a4ca02600381d004815009b4084123484e14c4c80444c6024002c50002a508482344c50244c401484e3443732548471347650444c3014001c6884a46485045400ab6c009b68843364009b60000b5c84f354000a50846244002a3884023484d16c0039600048684c70647640544c20244c10247630444c0024002a508482444bf024002b40762034009a5084824484715c4bd05476104484b45a84a456009b5a849356005b4e004b42002a5a846256001a4e001a4d009a3e002a39002a32002a31002a3000993600393500292d00392500485a76005600183d00183500282d00282a0028260048254bc02400381d00481537315c000b4084124475f044000a30000b50000b4084124475e044000c5e84445a843456000c52001b5a842356001b4d001b49001b45001b41002a5a840256009a4e002a4d00294d00294900394500294100193a00193600292d00392500485a75d05600484d00384900384500384100381d004815 16 65535 7 127 11 2047 24 16777215
def cc_15_67 : Nat → List (Nat × Nat) := unpackCursorV4 0xd5bda60b4416684cb05920b1426182c203800ae83570caa094e0e0d23b8c740694a92012381420a7c10f409c8426262254302858107080c040428001 0xc5f00bc5b89b45a899457896456000c53000b5f009b5b89435a89235788f356000b53002b4f002b4e004b4b004b49002b47002b43002b42002b41002b40000a5f002a5b002a5a002a57887256000a53001a4f001a4e001a4d002a3f009a3e002a3b002a39002a37002a33002a32002a31002a3000095f00395b85915700095300b94f88114d00394b87f1477dc14500394300993f84513d00393b8311373b713500393300292f00292d00292b0029277cb12500292300085f00485b00485a00485778405600085300484f00b84e00484b00484900284700484300484200484100484000183f00183e00183d00282f00282d00282b00282a0028270028260048254d502400282300381f00481b00481a0048171a1016003813000b50001850000b40001a4045b45487d35487c054001830000c50000950000a50000a4045b36487a354000950879134000b5c000938000930000c58000b58009d6c87746c87626c002a6087516c000940003d60000c6c009c58009c50007b6c00396000394883014480f13400c86c00183016f01400395080e13400392816e014003c5c007a4c00c84c009c5e003c59003c52003c51003c50007b5e001b5d87225d67a25586c24d7f3245001a3d85b23587115e00395900395200395100395000094e00094d00193d00193a00193600393580d13400392a7ca12600c85e00485d00482a4d402600381d00381a00381600481516d014001d6c00ec6c004b6000db5c00db5000c96c00094000486000485885805477204416c01433413419604416b014001c5e001c52000b5e000b5200db4e009b4900db42009b41009b4086e25d85c25586a24d7f224586423d67923500c95e00395200094e00094d00393d00393a82f13600393533313400392a7c912600c85e00485200484d00484a85704600484519504400183e00183d00482a4d302600381d00381a00381600481516a01480c13416901437425c009b4086123c332134868044168014004b50004850771044167014001a30001b40868254001a4080b024000c6c86c46400dc5c009c5886b454009c5086a364001b5886935486024c002a4000394833114480a134770064004858867054001830166014002d6000ac6c67a46400dc5c3ca45485c36481e354002a50002a4867024485a2340039600039483301448091347c51244d20641920540018304d1024165014009b4086124c85f13419104416401437425c003c5000395080613416301416201486135437424480513476e054161014000a30 15 32767 7 127 11 2047 24 16777215
def cc_15_68 : Nat → List (Nat × Nat) := unpackCursorV4 0xb99b38ee6a1c5de8a85083608240436ec8da0d78f2e82569aaa0d4c220a43f087e00d4a1a8034826414c020daa198632046010c0016860f781a1000d 0x2c5c003c58002c54002c50006b5c001b500039483c114481113400b85c0038500018301ab014000d6e8aa56a8a6566000d62000c6e009c6a8a4466000c62002c5e002c5d002c5c001b6a8a2366006b5e001b5d006b5c004b4e001b4d002a6a89f266009a5e002a5d009a4e002a4d009a4c002a49002a42002a41002a40001a3d002a3589e15d0039597e715500395100994d00394983314500394100193d81013500292d7d612500486a78e06600b85e00485d00b85c00184e00184d00183e00483900183200183100183000282a00182600481a1aa0160048304eb0241a9014000b5600bb55007b4e002b42000a5d002a55001a3d000a3584b14d3be14500b93d89c13500292d7d512500085a00085600184e00184d00b83e00483900483200483100483000282d00282a0028260048254ea02400481a1a8016004b5800c95c00bc58000c5000ab6c004b60002b4000ca6c002a3089a06c00486078d05400b84c0048404e902400485078c0444e8024004818004c5c00bb4c00c94c00bc5e000c5d00ab5e004b59004b52004b51004b5000ca5e002a5d89815d7e015500094d85c14584a13d3bd13500292d7d412589705e00485900485200485100485000084d00084a00084600484578b04400183e00183d00282d00282a0028260048254e702400481a1a7016002a307d31244e6024000b56009b5500ab4e004b42000a5a000a56001a4e001a4d009a3e002a39002a32002a31002a3088514d7df14500993d89513500292d7d212500085d00485500183d00083500282d00282a0028260048254e502400481a1a6016002a5800c85c007c6c002c60009b58000b50002b4089326c002a6088e254009a3c002a3000c86c0048404e4024002c5c009b4c00c84c002a5088d24400292c4e3024009c5e000c5d007b5e002b59002b52002b51002b5089125e002a59002a52002a51002a50000a4d000a4a000a46002a4588c244001a3e001a3d89015d3bb15500094d85b14588413d7de13500292d7d112500c85e00485d00282d00282a0028260048254e202400481a1a5016002c50002b50009a4800c85c009b4e002b49002b42002b41002b40007a4e002a49002a42002a41002a4088d14d3ba14588b13d7cd13588312d7d912500c84e00484d00481a1a4016001940009a5088b24484712c88a054789044006b5c001a5000195000a94c002c5e000c5d001b59000b5100bb49000b4100aa5e009a5900aa52009a51009a50000a4d000a4a000a4688e24588c244002a3e002a3288915d7cc15500094d85a14588213d7d813584612d3b912500485d00485a8880560048554dd05400084d00084a00084600484578804400b83e00483200182e00182d00481a1a30160048507870444dc0244db0248832444da0248832444d805478604400bc5a88645688535a884356008b49002b41002a5a882256001a4d001a4500b94600394500292a00292600485a78505600b84e00484900484200484100484000183e00183d00282d00282a0028260048254d702400381a003816004b4800e94c005b5c004b50002b4000ea5c002a3000b94c00394088005c00485000b84c0048404d60241a2014 15 32767 6 63 11 2047 24 16777215
def cc_15_69 : Nat → List (Nat × Nat) := unpackCursorV4 0xcaaaca01c902c704c485c401c204b893b684b484ae8c7de27d016e1e6e005f1e5d835d804e9e23571c8d1b821b011a0217061681118a10820a0d08040604000c 0x1c5e001c52000b5e000b5200ab4e009b4900ab42009b41009b4000ca5e002a52000a4e000a4d002a3d002a3a8a0236002a356c02348bf15d81e1558ba14d7f214585013d3c913500292d7da12500c85e00485200484d00484a8b50460048454fa04400183e00183d00282d00282a0028260048254f102400481a1b001637315c88b2344f0024004b500048507990444ef024009b406b923484e13c8b90444ee024001a30001b50001a508b924488a12400ac6c009c688bd464009c60000c5c8bc454001b688bb3648ba354002a486b824488923484d14c0039400048688b80647980540018304ed024001c50004a50001a40000930001c50001a4000aa3c00794c004d6c006c6c001b6000ab5c00ab50001a60001a588b62548b524400796c000940888124002d6e000d6d00ac6e8cc46d00ac6c8c946a009c69009c688c54668a64656dc46400ac62009c61009c60000c5e000c5d000c5c000c5a000c568c44558c1454000c52001b6d001b6a001b69001b688c0366001b65896364001b61000b5d000b5a000b56001b558be354004b4e001b4d000a6e000a6d000a5e002a59000a52000a51000a50002a4d002a4a002a49002a4889f246002a456bd244002a41001a3d001a3a001a36002a358872348b716d0039697f116500396100095d86515584c14d0039493c814500394100193d81c13500292d7d712500486d00486a0048690048688b40660048654f706400486100085d00085a00085600485579705400184e00184d00183e00483900183200183100183000282d00282a0028260048254ec02400481a1af016796044001c5e000c5d00ab5e004b52000b4e009b49000b42000b41000b40000a4d002a45009a36002a358b215d81415500094d86414500993d8ae13500084d00084a00084600484579504400183d00183500282d00482500481a1ae016009c5e000c5d001b5d001b59001b55001b51000a5d000a59002a55000a51000a4d002a45001a3a001a368b015d00395986315500395100094d86214500193d81313500485d00285900285500285100282d00482500481a1ad016000b4085f144794044001c5a8ae456000b5e8ad35a863356000b52001b4e001b4a001b46001b42001a4a001a46002a3d002a39002a35002a3100395a85e15600993e00393d00292a00292600485a79305600483d00283900283500283100282d004825000c5f001c5b001c5a001c578b1456000c53000b5f000b5e009b5b009b5a009b578af356000b53000b52001b4f001b4e001b4b001b4a001b47001b46001b43001b42000a5f002a5b002a57000a53001a4f001a4b001a4a001a47001a46001a43002a37009a36002a3500095f00395b85d15700095300194f00194d00194b00194781214500194300993f00993d00393b0039390099378ac13500393300393100292f00292b00292700292300085f00485b00485a00485779205600085300184f00184b00184700184300183f00183d00283b00283900183700183500183300183100282f00282d00182b00282700482500282300381f00481b00481a0048171ac016003813000d6c8a55648a3464000b5c002b58000b54000b50006b48000b4079106400184000b83c000830000b48001848001820000b58001a5800ac6c8a936c8a816c0039608a706c001830000b5c000c6c002c68000c64000c608a5458000c506ec26c002a608a1254001830000b4c00b83c006c68000c608a3458000c50000b60009b58000b508a0254009a3c002a3000486079005400b84c002c50000b50000b40001820000b50000b40009a4800b83c000c60000c50009b68009b60000b5c8a1354002b4c8a0254006a4c78f05400b84c001820 16 65535 7 127 11 2047 24 16777215
def cc_15_70 : Nat → List (Nat × Nat) := unpackCursorV4 0xcb01bb20ba81ba80ba01b6088fcd8e037f1e7e02778d7603671e66025f8d30de2f822e822c842b822a82288427822682260123061d0c1b83198407a4018c0003 0x295c000c5d000c59000c55000c51001b5d001b59001b55001b517fc25d002a598de255002a51000a4d8c2245001a3d8902353d115600395500094a00094600193a00193600292e00292200485d00385900385500385100482a50702600381d004815000b5c000c58003d6c83846c8dc36c8db26c002a603d115c0039508da06c000c5f009c5e000c5d001b5f007b5e001b5d000b4f000b4b000b47000b438e625f8e425d002a5b002a598e02576dc255002a53002a51000a4f000a4d000a4b000a478c1245000a43001a3f001a3d001a3b001a3788f235001a338df15f8dd15d00395b0039598d91573ce15500395300395100094f00094d00094b00094787014500094300193f00193d00193b00193781f13500193300292f00392b7fb12700292300485f00c85e00485d00084f00084b00084700084300183f00183b00083700183300282f00482b00482a00482750602600282300381f00481b00481a0048171b60160038130048507a90441b5014000c5d000c55006b59000b5100ca56002a55000a4a000a4600c95d8d715500094d86e14585413d3cc13500c85e00485900485200485100485000084d00084a0008460048457a804400183e00183d00282a00282600481a1b4016004c5800bb5c00bc6c00ab6c004b60000b50000b4000ca5c002a508d506c00486000c85c0048507a70445050240048507a6044504024000c5d000c55008b59000b5100ca5d8d3255000a4d8bf2458b223d6da23500c95600395500094a00094600c85e00485900485200485100485000084d00084a0008460048457a504400183e00183d00482a50302600381a003816004c5800eb5c00ec6c00db6c004b60000b50000b4000c95c0039508d106c00486000c85c0048507a40441b3014000c5f001c5e000c5d000b5f000b5e004b5b004b59000b57000b53000b52000b51000b50000b4f000b4e000b4b009b49000b47000b43000b42000b41000b4000ca5f8d625d002a5b8d4257896255002a53000a4f000a4d000a4b000a478be245000a43009a3f8b123d002a3b8a22376d9235002a3300c95f8d215d00395b8d015782615500395300094f00094d00094b00094786d14500094300993f85313d00393b8351373cb13500393300292f00392b7fa12700292300485f00c85e00485b00485900085700485300485200485100485000084f00084d00084b00084a0008470008460048457a304400084300183f00183e00183d00282f00482b00482a00482750202600282300381f00481b00481a0048171b2016003813000b50001850000b40001a4072c4548ce3548cd054001830000c50000a50000a50000a4072c3648cb354000a508ca234000b5c000a38000c58000b58000930009d6c8c846c8c726c000a408c616c003960002d60000c6c009c58009c50007b6c002a60002a488a124488e23400c86c0018304f6024002c5c007a4c00c84c002a5088d23400292c4f5024009c5e002c59002c52002c51002c50007b5e001b5d8c325e002a59002a52002a51002a50000a4e000a4d001a3d001a3a001a36002a3588c2348c215d3ca1558bc14d7f314500193d81d13500292d7db12500c85e00485d00282d00282a0028260048254f402400481a1b1016001d6c00bc6c004b6000ab5c00ab5000ca6c000a400048600048588b605479a0444f30246c12344fb0444f2024 16 65535 7 127 11 2047 24 16777215
def cc_15_71 : Nat → List (Nat × Nat) := unpackCursorV4 0x8f1546e16310d160589834480a2205100284083f655f708f9847bc23c63181c495d64ac021a790d00779e262b916347e1a21bb0dc606c0416400a810540028040c10000c 0x3c5e003c5290735d8fd35590534d7ca345000a5e000a52007a4e005a49007a42005a41005a4090223a90123600d95e00295200294d00294a9001460029455be14400293a8ff13600392e00292d00d85e00485200084e00084d00483a73703600482d00482a8f202600482520302400281d00281a0028160048155160145ab1448f81347360341e90245150142d12448f91545aa1441c50341e80245140147b52448f71241c40347350245130142763448f92547b22441c30347340241e70141c20241e60145120241e50145110241c101400bb585a63548f934400ea5826f2548f8244002a300059582c61548f71440019300019200008405100341c00241e401400ec6827b4648fd454001b687b93648fc354005a682d02648fb254001a40001a300029685a91648fa1540029408f61340008501bf0447330341e302450f014004c50000a50000a40002810000a50000a4000594800682c000a50000a4000594800882c000b60000b50005a68005a60000a5c8f4254004a3c8f315400893c8f205400683c002810004d6e000d6d93546d001c697fb465001c61000c5d934455007b6e93136d007b6c92e36a005b69005b6892a366926365382364007b62005b61005b60000b5e000b5d000b5c000b5a000b56925355921354000b52001b4e91c34a918346001b42002a6d002a6a002a69002a68917266002a655d8264002a61000a5d000a5a000a56002a5590f254002a4a90b246003a3e002a3d00396d00396a00396900396890816600396528716400396100095d00095a0009560039558fe15400394a8f514600293e00293d00292e00392900292200292100292000086e00086d00085e00485900085200085100085000484a73204600483d00483a0048390048388f103600483522703400483100282d00282a00282600482550e02400381d00381a0038160048151be014000c5f004c5e000c5d007b5f9f735d001b5b001b599f43578d8355001b53001b51000b4f000b4d000b4b000b479eb345000b43007a5f9e325d002a5b002a599dd257701255002a53002a51000a4f000a4d000a4b000a479cf245000a43001a3f002a3b9a7237001a3300795f99015d00395b0039599871573f915500395300395100094f00094d00094b00094797314500094300193f00393b93913700193300292f00392b8f012700292300085f00085e00085d00084f00084e00084b00484900084300084200084100084000183f00483b00483a00483773103600183300282f00482b00482a00482750d02600282300381f00481b00481a0048171bd016003813000c5d001c55000b5e000b5a000b56000b52000b4e001b4a000b46000b42000a5a000a56009a3e002a3d00194d8251458ee13d00393980013500393100292d7ff12500085d00485500483d00083900083500083100481a1bc016000c5d001c55000b5e000b5a000b56000b52000b4e001b4a000b46000b42001a4d8952458ec23d002a39800235002a3100095a00095600993e00393d00392a7fe12600085d00485500483d00083900083500083100482a50c026000c5f000c5d000c5b000c57001c55000c53000b57000b56009b55000b4f000b4e001b4b001b4a000b47000b46000b43000b42000a5f000a5b000a57000a53001a4f001a4d001a4b001a47894245001a43009a3f009a3d002a3b002a39009a378ed235002a33002a3100095f00095b00095700095300194f00194d00194b00194782414500194300993f00993d00393b0039390099378eb13500393300393100292f00392b7fd12700292300085f00085d00085b00085700485500085300184f00184b00084700184300183f00183d00083b00083900083700083500083300083100282f00482b00482a00482750b02600282300381f00481b00481a0048171bb016003813000c6c002c68000c64000c60007b6c001b60002a486ec24489323400c86c00286000183050a024000c6c003c68000c64000c60007b6c001b600039483dd14482313400c86c0038600018301ba014009d6e000d6d000c6e000c6d000c6c000c5e000c5a009c59009c58000c52000c51000c50007b6e001b6d007b6c000b5a000b56004b4e001b4d8e926d002a698a6265002a61000a5d8c4255009a4d002a498a4245002a41001a3d8922358e816d00396983916500396100095d87315500994d00394983714500394100193d82213500c86e00486d00c86c00085a00085600184e00184d00183e00483900183200183100183000482a50902600481a1b9016002d6c009c5c000c50007b5c001b50002a686e62648c324489123400c85c002850508024003a5c000c5d000c59000c55000c51001b5d001b59001b55001b516e6256002a55000a4a000a46001a3a001a367fc15d0039598e515500395100094d87214500193d82113500392900292100485d00285900285500285100282d00482500481a1b8016000b5c000c58002d6c8a546c8e336c6e625c002a508e216c0039608e106c003d6c009c5c000c50007b5c001b500039683d116487114482013400c85c0038501b7014 17 131071 7 127 11 2047 24 16777215
def cc_15_72 : Nat → List (Nat × Nat) := unpackCursorV4 0xdd13644c64f141c016e86a55664c960e54190163c18e06245831966a54153864914d153010b0420307431c045c5160454110142860610006 0x4c500048505290241d901491224400095000094090304492046c001c60002b685dc364911354007a6c005a6891f264005a60000a5c91e25400396829316490215400085052803400482891d0241d8014000850004c500048507400345270241d7014007b405db2442921442310345260241d6014007c6c91b468371464007c60000c5c91a454001b687de364919354002a685da26491025400396829116490115400085000484823004473f0345250241d5014002d6c006c6c003a60007a5c007a5000396000395890a15490014400a86c0008401d401428f15422f0241d3014002930005a4091323891514422e0241d20141d101400093091334c005a4028d1449120241d0014007b407d924428c14422c03473e0241cf014002c5e002c5291635d90e35591434d7db345000a5e000a52007a4e005a49007a42005a41005a4091123a91023600a95e00395200394d00394a90914600394528b14400393a8fa13600292e00292d00a85e00485200084e00084d00483a73d03600482d00482a8f302600482522b02400381d00381a0038160048151ce01428a1448f913473c03422a0241cd0143592448f81542891445220342290241cc0147cd2448f712452103473b0241cb01400bc685d046490e454001b687d136490d354005a6835826490c254001a40001a300039682881648ff1540039408f613400085052004473a0342280241ca014002c50003950002940000830002c5000294000793c00d84c003d6c008c6c002a60007a5c007a5000296000295890a15490914400d86c00084051f0145c115420802451e014003930005a4090423890614420702451d01451c02400083090434c5c024400594051b024903014007b407c82445bf14420503473902451a014003c5000395000793c00a85c5ba3448f82547c3244517034738024204014 14 16383 6 63 11 2047 24 16777215
def cc_15_73 : Nat → List (Nat × Nat) := unpackCursorV4 0x882a8604840482047c0c4b624a81488446843d133295318230822e842d822c822a8429822901280225062481238222821f86198c178416821503032400850001 0x3c5e003c52000b5e000b52007b4e00eb49007b4200eb41007b4000da5e001a52001a4d001a4a946246001a4580d244003a3e001a3d94515d8fb15594314d63314594013d90113500192d93f12500d85e00485200084e00084d00483d00483a93b03600483520e03400182d00182a00182600482574402400481a545016004c50000b50000b40001820000b50000b4000ea4800983c000b50000b4000ea4800893c000c60000c5000eb6800eb60000b5c93d354004b4c93c254008a4c93b05400984c001820004d6e000d6d007c6e97046d007c6c96d46a00ec6900ec689694669654653ce464007c6200ec61007c60000c5e000c5d000c5c000c5a000c56964455961454000c52001b6d001b6a001b69001b68960366001b6581f364001b61000b5d000b5a000b56001b5595e354003b4e001b4d95726d002a69657265002a61000a5d95625594e24d002a49918245002a41001a3d94a23500396d00396a0039690039689471660039652e016400396100095d00095a00095600395593e15400194e00194d00193e00393900193200193100193000392a8f512600086e00086d00085e00485900085200085100085000484d00484a00484900484893a04600484523f04400484100183d00183a00183600483574303400482a54402600381d00381a0038160048151e201437534c003a409061540039401e1014002a40915154002940531014000b6c923364007b5c005b58938354005b50920348001b40914264002a589372549051640039589361540029200048382350345300241e0014001d60001c5000cb6c91a364007b5c389354001b4c91934490e2645dd25490d2448fd1642941548fc14400292000486074204400483823403452f0241df014000a50002950000a40002940447354933254932154002920000c5000085000095000094044726493025400085092f024000a5c000828000840000c58000b58005d6c92d46c92c36c001b6092b06c000840002920000a48002948000a5800295892946c001c60007b6c92826c92716c002920004d60000b6c005b58005b5000da6c00a96c0029200048600048388f403452e0241de01400484000483852d0241dd01452c0241dc014004c5c00d94c00a84c005c5e004c59004c52004c51004c5092435d91a35592334d7f334500da5e002a5d002a3a90c23600a95e00395d00393a8fb13692205e00485900485200485100485000084e00084d00483a74103600282d00282a00282600482552b02400381d00381a0038160048151db01491335437524490415452a0341da01437535c 16 65535 7 127 11 2047 24 16777215
def cc_15_74 : Nat → List (Nat × Nat) := unpackCursorV4 0xb4aac82b106b05a8129c1a3124137b55d857505c447005ac56a05984534d38549150c62e54a84261068c16104c312043450c042c10614006 0x1c5e001c52000b5e000b52007b4e00eb49007b4200eb41007b4095f25d94d25595b24d65824595523d91923500c95e00395200394d00394a9481460039452e914400193e00193d00392a8fc12600c85e00485200084e00084d00483d00483a93c03600483524803400482a54f02600381d00381a0038160048151fc0147540341fb01437425c007b4095223c9591442470341fa014003b500039509441441f9014001a30001b40959254001a40753024000c6c95d464007c5c00ec5895c454007c5095b364001b5895a35495124c002a409431640039589581540019300048482460447520341f8014002d6000ac6c91a464007c5c3ca45494d36481d354002a50002a4891024494b2348fb1642e61540019308fa12400486000484824504475103454b0241f7014007b4095224c2e51449500341f601437425c004c500048507500341f50141f401495235437424494215474f0341f3014000a30950344000a50000a40941044001c6881a464955454007b6c00eb68954364007b60000b5c95335495126c002a600039682e416494015400085074e04400483894f0341f20142e31448f912424203454a0241f10146372448f812454e0345490241f00143ba2448f71542e214454c0342410241ef01400bc6864a46494d45400eb683bb36494c354002b40002a6863626494b254002a300039682e116493f1540039408f612400085054d0442400345480241ee014001c50003a50001a40000830001c50001a40007a3c00d84c003d6c008c6c001b60007b5c007b50001a60001a5894925494824400d86c00084074b024003c50003a50007a3c00c85c80c25421203474a024003a40007b4094424494213c211034749024748024000930808344007a4094214c7470349410246323448f715462d14454703420f024546014 14 16383 6 63 11 2047 24 16777215
def cc_15_75 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0019e838f9e8e82880d87818603771e76026f8d6515365e350234023204310230022e042d022c812b82288627822701260223061d0c1b04198307a4018c0003 0x22001400485077103421f014006c5e003c5297e35d86c35500db4d97d34500da46002a4500094d00094500393a94513600292d00392500085e00085d00d84e00484900484200484100484000483a77003600282a00282600381d00381a00381600481521e014004c5800a85c005c6c004c60003c5000da5c002a5000a96c00394097b06c00486000d85c00485055302421d01421c01400395094413421b014005c5e004c5297935d95d355007b4d978345007a46002a4500095e00095d00794e00394900394200394100394000393a94313600292a00292600084d00084500483a76f03600282d00482500381d00381a00381600481521a014003b5800a85c006d6c003d60003c50007a4c002a4097616c00396000794c00394090012400a86c004850219014003d6000dc6c91a464007c5c67a45494c36485b35490c26466c254001a3000395000394890114493f1348ff12400486000484855404476b034552024218014003c5f003c5e004c5b004c59003c57003c53003c52003c51003c5000db5f98535d001b5b983357961355001b53007b4f98134d001b4b97f347870345001b4300da5f97c25d002a5b97a257921255002a53007a4f97724d002a4b975247681245002a43001a3f002a3b974237001a3300095f00095e00095d00394f00794e00394b00394900394700394300394200394100394000193f00393b00393a00393793e13600193300292f00392b00392a0039278fe12600292300485f00d85e00485b00485900385700485300485200485100485000084f00084e00084d00183f00483b00483a00483776a03600183300282f00482b00482a00482755102600282300381f00381d00381b00381a003817003816004815202014003813000b50001950000b40001a4045b454972354971154001930000c50000850000a50000a4045b36496f35400085096e034000b5c000838000830000c58000b5800ed6c96c46c96b26c002a6096a06c000840000b48001948001920000b58001a58007c6c96836c96726c002a6096616c001930004d60000c6c00ec5800ec5000db6c00c96c00193000486000484893d044757034201014004850756034004828200014004c5c00da4c00c84c00ec5e004c59004c52004c51004c5000db5e001b5d96325d91a25595d24d659245001a3d94c23500c95e00395d00392a8fd12696205e00485900485200485100485000084e00084d00183d00183a00183600483575503400482a55002600381d00381a0038160048151ff014001d6c009c6c003b60007b5c007b5000396000395894915494614400c86c0008401fe0142ea1442490341fd014 16 65535 7 127 11 2047 24 16777215
def cc_15_76 : Nat → List (Nat × Nat) := unpackCursorV4 0xc683b79eb682b601b385b184b101ae85ae01ac04ab81ab01a8859f1373d76d0d680a6702608d5a0d550a54024d8d303b2e831f9e1e82180d1683079e0682000d 0x1b40996234780034000c5d000c59000c55000c5199f35d001b5999b355001b51000b4d99e345007a5e002a5d002a3a99523600295d00295900395500295100094a00094600292d00392500485d00385900385500385100483a77f03600381d00481577c03456402437315c007b4099624499413c56b034563024002b50002a50998244562024002a40007b4099824499313c56603477b024001a30001b50001a5099624477a024561014779014373344994254993154778024560014000c6c99c464007c5c00bc5899b454007c5099a364001b58999354997264002a58995254001a3099214c00394000484856a04477703455f024000c5f000c5e000c5b000c5a000c57000c56000c53000c52000b5f000b5d000b5b000b579a5355000b53007b4f007b4d001b4b001b49007b479a3345001b43001b41000a5f000a5d000a5b000a579a0255000a53007a4f007a4d002a4b002a49007a4799d245002a43002a41001a3f002a3b991237001a3300095f00095b00095a00095700095600095300394700794600394500193f00393b00393700193300292f00392b00392700292300085f00085b00085700085300084f00084d00384b00384900084700084500084300084100183f00483b00483a00483777603600183300282f00482b00482a00482755e02600282300381f00381d00081b003817004815003813001c6c003c68001c64001c60008c58000c50001b688dc36498d35400085000d84c001840775034001d6c003d68001d64001d608dc35c001b5041016c003960949134000840001b4c00d83c008d68001d60001c6098d35c001b50007b4c001b4000794c00394094813400486000d85c774034002c6c003c68002c64002c60008c58000c50002a6870426498925400085000d84c00284055d024002d6c003d68002d64002d6070425c002a5040516c00396090a124000840002b4c00d83c008d68002d60002c6098925c002a50007a4c002a4000794c00394090912400486000d85c55c024003d6e003d6d003d6c008c6e000c6d008c6c004c5e000c5d98f36d001b69969365001b61007b5d001b5998e355001b51000b4d98c34598b26d002a6992a265002a61007a5d002a5998a255002a51000a4d98824500796e00396d00795e00395d00795c00395900395200395100395000094d00394500393a94713600392a90812600d86e00486d00d86c00085e00085d00084e00484900084200084100084000483a77303600482a55b02600381a00081600484055a024226014007c5e003c5200db46001b4597925d68325500da4d98624500094d00094500193d00393500392a90712600085e00085d00d84e00484900484200484100484000183a00183600482a55902600381d00381a003816004815225014004c5800c85c00ec6c004c60003c5000db5c001b5000c96c00394098406c00486000d85c00485077203422401400394090612422301400dc5e004c52007b46001b4597e25d923255007a4d98224500095e00095d00794e00394900394200394100394000193a00193600392a90512600084d00084500183d00483500482a55802600381d00381a003816004815222014003b5800c85c009d6c003d60003c50007b4c001b4098016c00396000794c00394094613400c86c004850221014 16 65535 7 127 11 2047 24 16777215
def cc_15_77 : Nat → List (Nat × Nat) := unpackCursorV4 0xd183bfa4b98cb803a32aa1049f04990c9704958380aa80017e047b8579057881780176046c936a8468846684608c2fe22f01201e2000111e10810f03001e0000 0x4c5c00aa4c00c94c00bc5e004c59004c52004c51004c5000ab5e001b5d00ca5e002a5d9bf15d91a15599c14d3fd14500193d94d13500292d90e1259be05e00485900485200485100485000084e00084d00183d00183a00183600483578b03400282d00282a00282600482557602400481a257016001d6c009c6c002b60007b5c007b50002a60002a589b92549b624400c86c0008405750246a224458f034574024001c5e001c52000b5e000b52007b4e00bb49007b4200bb41007b4000ca5e002a52002a4d002a4a9b8246002a456a1244001a3e001a3d9bb15d94c15599a14d3fc1459b113d91913500292d90d12500c85e00485200084e00084d00483d00483a9aa03600483558e03400282d00282a00282600482557302400481a256016001c50002a50001a40000830001c50001a40007a3c00a84c002d6c006c6c001b60007b5c007b50001a60001a589b92549b824400a86c00084078a024002c50002a50007a3c00c85c88b24457c034789024002c5e002c52000b5e000b52007b4e00bb49007b4200bb41007b4000aa5e001a52001a4d001a4a9b6246001a4588c244002a3e001a3d9b515d90c15599714d3fb1459b013d91013500192d94b12500a85e00485200084e00084d00483d00483a9a903600483558003400182d00182a00182600482578802400481a25501637315c004c50004850787034572024007b4069a24499414c9af034571024007b4088324499314c9ae034786024000a30000a30000b50000b409af2449ae144007c6c00bc689b3464007c60000c5c9b2454001b688843649b1354002a686992649b025499216c0039600008500048489ad044785034570024004c50000b50000b40001920000b50000b4000ba4800993c000b50000b4000ba4800693c000c60000c5000bb6800bb60000b5c9ab354004b4c9aa254006a4c9a915400994c001920004d6e000d6d007c6e9cc46d007c6c9c946a00bc6900bc689c54669c14656dc464007c6200bc61007c60000c5e000c5d000c5c000c5a000c569c04559bd454000c52001b6d001b6a001b69001b689bc366001b6588f364001b61000b5d000b5a000b56001b559ba354002b4e001b4d002a6d002a6a002a69002a689b7266002a6569e264002a61000a5d000a5a000a56002a559b4254001a4e001a4d001a3e002a39001a32001a31001a3099116d0039693fa16500396100095d9741559ac14d00394991814500394100193d94a13500292d90b12500086e00086d00085e00485900085200085100085000484d00484a0048490048489a804600484558b04400484100183d00183a00183600483578403400282d00282a00282600482556f02400481a25401678303400cc5e004c52000b5e000b5d007b4e001b49001b42001b41001b409a625d99c255007a4d99e245001a3d99a23500794600394500193d00393500084d00084500183d00183a00183600483578203400482a56e02600381d004815000c5d000c59000c55000c51007b5e001b5d9a425d002a5999b255002a51000a4d9a1245001a3d99923500195d00195900395500195100094a00094600193d00393500485d00385900385500385100482a56d02600381d004815569024002a50998234568024005c5e004c529a235d99c355007b4d9a1345000a5e000a5d007a4e002a49002a42002a41002a40002a3a99723600794600394500292d00392500084d00084500483a78103600282d00282a00282600482556502400381d004815 16 65535 7 127 11 2047 24 16777215
def cc_15_78 : Nat → List (Nat × Nat) := unpackCursorV4 0xb00d92bb9103821e81027a8d79036a1e6902628d61036081519e50824a0d1b5e1a02190217041602150213041202118110820d860c820b820b010806020c0004 0x2d6c003d68002d64002d60006c6c000c6000395840515497614400a86c00386000084025e014002d6e002d6d002d6c006c6e000c6d006c6c004c5e000c5d9e236d001b699c5365001b61007b5d001b599e1355001b51000b4d9df345007a6e002a6d007a5e002a5d007a5c002a59002a52002a51002a50000a4d002a45002a3a9b72369de16d00396992a16500396100795d00395998a15500395100094d97514500292d91712500a86e00486d00a86c00085e00085d00084e00484900084200084100084000483a79b03600282a00082600481a25d01600484058a02425c014007c5e002c5200ab46001b45000a4d000a45001a3d002a359a215d40215500a94d9dc14500292d91612500085e00085d00a84e00484900484200484100484000183a00183600282d00282a00282600482558902400481a25b016004c5800c95c00bc6c004c60002c5000ab5c001b5000ca6c002a409da06c00486000a85c00485079a034588024002a4091512458702400ac5e004c52007b46001b45000a5e000a5d007a4e002a49002a42002a41002a40001a3a001a369d315d92315500794d9d814500292d91412500084d00084500183d00483500282d00282a00282600482558602400481a25a016002b5800c85c009d6c002d60002c50007b4c001b409d626c002a60007a4c002a409b623400c86c00485058502400485079903457f02457e024007c59002c5100ab5d9d43559d334d8bc345000a5d000a55002a3a9b523600a95600395500292a00292600a85e00485900485200485100485000084e00084d00483a79803600282d00282a00282600482557b02400381a003816004c5800d95c005c6c004c60002c5000da6c002a4000a95c0039509d106c00486000a85c00485057a024259014002c5f002c5e004c5b004c59002c57002c53002c52002c51002c5000ab5f9db35d001b5b9d93579bd355001b53007b4f9d734d001b4b9d53478c1345001b43000a5f000a5e000a5d002a4f007a4e002a4b002a49002a47002a43002a42002a41002a40001a3f002a3b002a3a002a379b4236001a3300a95f9d215d00395b9d015792115500395300794f9a014d00394b9881473ff14500394300193f00393b95613700193300292f00292d00292b00292790f12500292300485f00a85e00485b00485900285700485300485200485100485000084f00084e00084d00183f00483b00483a00483779703600183300282f00282d00282b00282a00282700282600482557902400282300381f00481b00481a004817258016003813000b50001a50000b40001a4072c4549ce3549cd254001a30000c50000850000a50000a4072c3649cb3540008509ca034000b5c000838000830000c58000b5800bd6c9c846c9c716c0039609c606c000840000b48001a48000b58001a58001920007c6c9c436c9c326c001a309c216c003960004d60000c6c00bc5800bc5000ab6c00ca6c001a300048600048489ab04478d03457802400485078c034577024004818 16 65535 7 127 11 2047 24 16777215
def cc_15_79 : Nat → List (Nat × Nat) := unpackCursorV4 0xc486daeee81ad408098cf4c602453cf7577846ba8359976cb035e0f2ec09691ab303520f28c09391a6dde368097878bc004f1e26c1936007d3c1357064681e280d04000d 0x6b58001b50a00348001b40001a50005a48001a400029509ff14400893c7ac04400582c004820000c6ea0d46a926466000c62001c5ea0c45a7e3456001c52000b6e005b6aa0a366000b62001b5e005b5aa08356001b52004b4e004b4d004b4c002a6aa06266002a5aa04256008a4e002a4d008a4c003a3e002a3d00396aa0116600395a9fe15600694e00394d00694c00293e00293d00292e00392900292200292100292000486a8f106600485a7ab05600584e00484d00583e00483d00583c00483900483200483100483000282d00382500381d002815000c5f001c5bb5d457000c53000b5f000b5e005b5bb5835ab54357b41356000b53000b52001b4f001b4e005b4bb3c34ab31347b10346001b43001b42000a5f002a5b002a5a002a57af4256000a53001a4f002a4b002a4a002a47ad5246001a43002a3f003a3e002a3d00095f00395b00395a003957a9115600095300194f00394b00394a003947a4414600194300293f00293e00293d00292f00292e00292b00392900292300292200292100292000085f00485b8f005700085300184f00484b7aa04700184300583fa0e03d00483b0048399fd03735503500483300483100282f00282d00282b00282759e02500282300381f00381d00381b00381726a015003813000c5e000c5a000c56000c52000b5a000b56001b4d001b49001b45001b41007a4e002a4d001a3a001a3600095d9821559fb14d00394993814500394100292d93712500484d00184900184500184100183d00483500481a269016000c5e000c5a000c56000c52000b5a000b56001b4d001b49001b45001b41000a5d9d82559f924d002a49938245002a4100794e00394d00193a00193600392a93612600484d00184900184500184100183d00483500482a59d026000c5f000c5e000c5b000c5a000c57000c56000c53000c52000b5f000b5b000b5a000b57000b56000b53001b47007b46001b45000a5f000a5d000a5b000a579d7255000a53007a4f007a4d002a4b002a49007a479fa245002a43002a41001a3f001a3b001a37001a3300095f00095d00095b00095798115500095300794f00794d00394b0039490079479f814500394300394100193f00193b00193700193300292f00392b93512700292300085f00085b00085700085300084f00084d00184b00184900084700084500084300084100183f00183d00083b00183700483500183300282f00482b00482a00482759c02600282300381f00481b00481a004817268016003813001d6c002d68001d64001d60009c6c000c60002a587102549d624400c86c00286000084059b024001d6c003d68001d64001d60009c6c000c6000395841015498014400c86c003860000840267014001d6e001d6d001d6c009c6e000c6d009c6c004c5e000c5d007b6e001b6d007b5e001b5d007b5c001b59001b52001b51001b50000b4d001b459f626d002a699c5265002a61007a5d002a599e1255002a51000a4d9d5245001a3d9bc2359f516d00396996916500396100795d00395998e15500395100094d97f14500193d96013500c86e00486d00c86c00085e00085d00084e00484900084200084100084000183a00083600482a59a02600481a2660160048507a9034265014006c59001c51000b5d000b5500ca56002a55001a3a001a3600c95d9f31559a614d40c14500193d95f13500c85e00485900485200485100485000084e00084d00183d00183a0018360048357a803400282a00282600481a264016004c5800aa5c00bc6c004c60001c5000ab6c001b4000ca5c002a509f106c00486000c85c0048507a70345990240048507a6034598024007c59001c51000b5d000b5500ca5d9ef2559ea24d70b245001a3d9bb23500c95600395500193a00193600c85e00485900485200485100485000084e00084d00183d00183a0018360048357a503400482a59702600381a003816004c5800da5c00ec6c004c60001c5000db6c001b4000c95c0039509ed06c00486000c85c0048507a4034263014001c5f001c5e004c5b004c59001c57001c53001c52001c51001c50000b5f000b5e000b5d001b4f007b4e001b4b001b49001b47001b43001b42001b41001b4000ca5f9f225d002a5b9f02579bd255002a53007a4f9e924d002a4b9df24770a245002a43001a3f001a3d001a3b001a379ba235001a3300c95f9ee15d00395b9ec15796115500395300794f9a514d00394b98c14740b14500394300193f00193d00193b00193795e13500193300292f00392b93412700292300485f00c85e00485b00485900185700485300485200485100485000084f00084e00084d00183f00183d00183b00183a0018370018360048357a303400183300282f00482b00482a00482759602600282300381f00481b00481a0048172620160038137a203400bc5e004c52000b5e000b5d007b4e001b49001b42001b41001b40007a46002a45001a3d002a359ea15d95d15500794d9e614500193d95b13500084d00084500183d00183a0018360048357a103400282d00482500481a261016000c5d000c59000c55000c51007b5e001b5d001a5d001a59002a55001a51000a4a000a46001a3d002a359e815d00395995c15500395100094d97814500193d95a13500485d00285900285500285100282d00482500481a260016001b409591347a0034000c5e000c5a000c56000c52000b5d9e63559e534d001b4995c345001b41000a5a000a56002a4d002a49002a45002a4100794e00394d00393a95813600292a00292600484d00284900284500284100483a79f03600282d004825000c5f000c5e000c5b000c5a000c57000c56000c53000c52000b5f000b5d000b5b000b579e9355000b53007b4f007b4d001b4b001b49007b479e7345001b43001b41000a5f000a5b000a5a000a57000a56000a53002a47007a46002a45001a3f002a3b002a37001a3300095f00095d00095b00095797715500095300794f00794d00394b0039490079479e414500394300394100193f00393b95713700193300292f00292b00292700292300085f00085b00085700085300084f00084d00284b00284900084700084500084300084100183f00483b00483a00483779e03600183300282f00282d00082b00282700482500282300381f00481b00481a00481725f016003813001c6c002c68001c64001c60006c58000c50001b688e33649e035400085000a84c00184079d034001d6c002d68001d64001d608e335c001b5071026c002a609b9234000840001b4c00a83c006d68001d60001c609e035c001b50007b4c001b40007a4c002a409b823400486000a85c79c034 17 131071 7 127 11 2047 24 16777215
def cc_15_80 : Nat → List (Nat × Nat) := unpackCursorV4 0x808280017d857d017b837b807b807a82790379007900790079007900730c641e38d7320d2b8d2b01260a2581208a1f82190d1802118d10820c09058d04820009 0xa19144a12134a18034005a50a1b244a14154a17144a1d05c001b40001a50a1b244a11124005940a1804ca19344a14254a17244a1534aa14346a1324aa1224600594aa1114600993e00393200992e002922005816004815a1f45aa1e456001b5aa1c356003b4e001b4d005a5aa1a256009a4e002a42001a3e005a39001a32001a31001a3000295aa1615600193d00193a001936002935a1013400292d00292500183d00483500582600482500281a002816000c5f001c5ba42457000c53000b5f000b5e005b5b005b5a005b57a3f356000b53000b52001b4f001b4e005b4b005b4a005b47a3b346001b43001b42000a5f002a5b002a5a002a57a35256000a53001a4f002a4b002a4a002a47a2e246001a43002a3f002a3d002a3b002a39002a37002a35002a33002a3100095f00395b00395a003957a2015600095300194f00394b00394a003947a0f14600194300293f00293d00393b00393900293700293500293300293100292f00292b00292700292300085f00485b00485700085300184f00484b00484700184300483700583600483500282f00282b00282a00282700282600282300281f00381b00381a003817003816003813000c6ca0b464a07364000a4c004a48000a44000a40008a38000a30a0316400293000692c000920001c5ca09454a05354001a4c004a48001a44001a40008a38001a30a0015400293000692c001920000a5c000b6c004b68000b64000b60a0b358000b5000292039106c0048608f4054000a4c001b5c004b58001b54001b50a09348001b4000292037a05c0048507ae044000a3c00692c008b68000b60a07358000b50000a60005a58000a50003960a0215400693c8f305400582c004820001a3c00692c008b58001b50a05348001b40001a50005a48001a400039509ff14400693c7ad04400582c00482000093c008928002c50008a58000a50006a48000a4000095000094000581c004810006b68000b60a03358000b50000a60005a58000a50002960a0215400893c8f205400582c00482000193c008928002b40008a48001a40006a38001a3000194000193000581c004810 16 65535 7 127 11 2047 24 16777215
def cc_15_81 : Nat → List (Nat × Nat) := unpackCursorV4 0xb205886b491fe8e0c68620b0e1841b379942c62620ae95702b233bf1d04e42685330980cc0060030012309004802210f8c07c001 0x37205c000b50000b40a37244a2a144000c5ea3e45aa3d456000c52001b5aa3c356005b4e001b4d002a5aa36256002a4d002a49002a45002a4100395aa2915600394d00394900394500394100184d00184900484500184100183d00483500282a00282600381a003816a28154a18024005a50a37234a19154a17134a3905c000a40000b40a37244a26144002c5e000c5da3a35da33355000b4da38345007a5e003a52000a4e005a49000a42000a41000a40005a3aa3623600094d00094a000946003945a2514400393aa1613600292d00292500084d00484500582600482500381a003816a15144a24144a14134a23034005a50a30244a12154a22144a3205c001b40001a50a30244a11124a3445aa33456001b5aa31356002b4e001b4d005a5aa2f256009a4e003a42001a3e005a39001a32001a31001a3000395aa2115600193d00193a001936003935a1013400292d00292500183d00483500582600482500381a003816a27154a23024005a50a2a234a24154a22134a2c05c000a40000b40a2a244a26144a2824da24245a2723da1923500794e00394200793e00293200592aa26126005816004815005940a2304ca24344a12254a22244003c5e000c5da2d35da1e355000b4da2b345007a5e002a52000a4e005a49000a42000a41000a40005a3aa2923600094d00094a000946002945a2514400293aa2113600292d00292500084d00484500582600482500281a002816a13144 13 8191 5 31 11 2047 24 16777215
def cc_15_82 : Nat → List (Nat × Nat) := unpackCursorV4 0xa200a200a2009c0c97897643748373037281728071827101700270006f816d056d006d006d006d006d00670c581e570252894c0d1d5e1a85111311000f04001e 0xbb4aa60346a5f24aa5e246008a39002a31a5d14aa5c14600593900193100b836004835006a4c003a40002a3000994c00394000193000192000b83c004830000b4f00bb4ba6e34aa6d347a6b346000b43000a4f00ea4ba6924aa68247a66246000a43002a3f002a3e003a3b003a39001a37002a33002a32002a31002a3000094f00594ba6414aa63147a6114600094300193f00193e00393b00393900193700193300193200193100193000192f00192e00292b00292900192700192300192200192100192000084f00484b8f604700084300b83fa5b03d00483ba5a0375a103500483300e82fa4902d00482ba4602726c02500482300581fa1001d00481b9ff0172c5015004813002950a53144a4c134a55244a4d154a52144a4b234a55244a4a124002b4000aa30a5103ca5113400ab50a53344a4d254a52244a5005ca4e34aa4d34600ea4aa4c246006a3e003a32a4b14aa4a14600592900192100e82600482500ec5aa58456001b5aa57356001b4d001b45a5625aa54256005a49001a4100295aa4f15600e94e00294900294200294100294000193d00193a001936002935a4913400392e00292d00e84600484500183a00183600281d004815002a4c008a38008b48002b40002a4000194000993c00293000192000e82c004820008b5c009a5c002a50001a40001a30a4715c00295000e94c002940a4613400e84c0048405a0014000c5f00ec5ba8f45aa8d457a8a456000c53000b5f001b5b001b5a001b57a86356000b53001b4f003b4e001b4d000a5f005a5ba8425aa81257a7b256000a53001a4f001a4e002a4b002a49001a47001a43001a42001a41001a40001a3f001a3e001a3b005a39001a37001a33001a32001a31001a3000095f00295b00295a002957a7015600095300294f00e94e00294b00294900194700294300294200294100294000193f00193d00193b00193a001937001936002935a5913400193300292f00392e00292d00085f00485b8f505700085300e84fa4804d00484ba4504726b04500484300183f00183d00183b0018377af03500183300582fa0f02d00482b9fe0272c402500482300281f00281d00281b00281759f015002813372254a39144a32134a2c044a1d034000c5000cb6c005b68a3d364005b60000b5ca40354001b4ca3c344002a68a33264a38254a31244003968a1e164a2b154a1c144a4306c004860001c50001b40a30234a1b134005c5e000c5da4135d001b59a3d355001b51000b4da40345002a5d002a59002a55002a51002a3aa2f23600395d00395900395500395100393aa1a13600085d00085900485500085100084d00484500282a00282600381a003816 16 65535 7 127 11 2047 24 16777215
def cc_15_83 : Nat → List (Nat × Nat) := unpackCursorV4 0x82a9050202237646c88d9018aa30445f84ad495a02b015504a514f751ec037986624cc01494290046307a48f4014a829003a605090a0000500000000 0x1b4e005b49001b42001b41001b4000aa3e001a39001a32001a31001a3000d93e00293da7f04d7b5045a7d03d2d1035a5502d27802500281d5b0015001a50a7d244a6212400182c005c5e000c5d00ab5e001b59001b52001b51001b50a8025e001a59001a52001a51001a50000a4d000a4a000a46001a45a7e244003a3e001a3d00d95e00295d00192d00192a001926002925a61124a7c05d2d005500084d8fb045a5403d27703500182d7b402500281d5af015002c5000eb4800da5c00295000eb4e002b49002b42002b41002b4000da4e001a4d00c94e002949002942002941002940a7904d276045a7403d5ab03500182d7b3025a1901d2ce01500bb5c003a5000aa4c003950005940a1801c00aa3e00ea3900aa3200ea3100aa3000c94e00594900c942005941005940a7604d7b2045a7203d5aa035a5202d275025a1701d2cd015003a4000aa30a5102c00ab50a74344a73254a72244a5003c002c5e000c5d00ab5e00eb5900ab5200eb5100ab50000b4d000b4a000b46a7a345a78344001a5d001a5aa77256001a55a6b254000a4d000a4a000a46001a45a75244003a3e001a3d003959000951005949000941002939001931005929001921a7105d5a905500084d8fa045a4f03d27403500182d7b1025a1601d2cc015000a4600ba4500da3e002a32005929001921a4e03d27203500b82da6f025a1501d2cb01500bb48000b4000aa5c003a50002a3000c95c00395000193000192000bb4e000b4d00aa4e003a49003a42003a41003a4000c94e003949003942003941003940a6c04d5a604500083d8f9035a4d02d271025a1401d2ca015000a4600ea4500aa3e003a32005929001921a5f03d5a503500e82da6a025a1301d2c901500db5c002b5000ea48000a40002a3000c95c00295000193000192000eb4e000b4d00da4e002a49002a42002a41002a4000c94e002949002942002941002940a6704d26f04500083d8f8035a5e02d5a4025a1201d2c801500094600594500b93e00393200c92e002922a5d03d5a3035a4b02d26e02500581da6501500db5c001b5000aa5c001a50002a30005948000940001930001920005b4e000b4d00da4e001a49001a42001a41001a4000a94e001949001942001941001940a6204d2c604500083d8f7035a5c02d5a2025a4a01d26d015 15 32767 6 63 11 2047 24 16777215
def cc_15_84 : Nat → List (Nat × Nat) := unpackCursorV4 0xb780b780b18cb180b101b002b000af81ad059e1e9d029889920d635e6183529e51824b0d4983478435a43384330130851baa1a030b1e0a020804018d00030000 0x6b4e003b42aa024da9b24500da3da9f235005939000931a9e12aa9d12600d836004835002a4000ba30a9802ca9813400bb50a9b344a9a254a99244a9703c000c5d000c5500db5daa5355000b4daa4345005a59000a51aa323aaa123600d95e00295900295200295100295000094d00094a000946002945a9c14400293aa9613600392e00292d00d85600485500084a00084600281d004815002b5c008b48008c58002c50002b5000095000794c00294000093000d83c004830008c6c007a6c002a60000a50000a40a9416c00296000d95c002950a9314400d85c0048505b7014000c5f003c5e000c5d00db5fad335d001b5bad1357a8a355001b53000b4f000b4d000b4b000b47acd345000b43000a5f000a5e002a5b002a59000a57000a53000a52000a51000a50000a4f000a4e000a4b005a49000a47000a43000a42000a41000a40001a3f005a3bacb23aac8237ac2236001a3300295f00d95e00295b00295900095700295300295200295100295000094f00094d00094b00094a000947000946002945ab014400094300193f00293b00293a002937aa613600193300292f00392e00292d00d85fa9505d00485ba9205728705500485300084f00084d00084b0008478fe04500084300183f00483b7c103700183300582fa2002d00482ba0102731202500482300281f00281d00281b0028175b6015002813a6a1440029305b5014000c5d001c55000b5600eb55001b4a000b46005a39001a3100095a00095600194d00194a001946002945a6914400e93e00293900293200293100293000392e00292d00184d7bd04500e83da90035a1f02d2d502500281d5b4015002b5800da5c00ec58000c5000db6c00ca6c002a60001a40001a30a8e16c002960a7a15400e94c002940a68134002c5c00eb4c00da4c002950a79144a6713400281c00ec5e000c5d00db5e001b5d00ca5e002a59002a52002a51002a50a8c15e00295900295200295100295000094d00094a000946002945a7814400193d00193a001936002935a6613400392e00292da8b05d27b05500084d8fd04500183d7bc035a1e02d2d402500281d5b301500bb5c003a5000395000c94c003940005a50a7f244a88154a76144a1d02c001c5e000c5d003b59000b5100eb49000b4100ca5e005a5900ca52005a51005a50000a4d000a4a000a46a82245a7e244001a3e001a3200295d00295aa89156002955a6b15400094d00094a000946002945a7514400e93e00293200392e00292da8705d7b905500084d8fc045a5703d27a035a1c02d2d302500281d5b2015a652340019307b7034000b5a000b56003b4e001b4d000a5d002a55001a3d001a3a001a36002a35a6423400095600595500c94e00294200193e00593900193200193100193000292a000926a5604d27904500183d7b603500282d5b102500581da85015001a4800d94c001c50001b40005a5800d94c00ac6c001c60a8336c001b60a82354005a58000a50001a40005a38001a3000d96c002940a63134001b5c005b4800d93c 16 65535 7 127 11 2047 24 16777215
def cc_15_85 : Nat → List (Nat × Nat) := unpackCursorV4 0x80807a8c76097600700c6b896b80619461806180618061805b8c570935c3338433802994278426821d921d011c02198504aa0303018301010100000200000000 0xab4e003b4200da36001a35005939000931ab504d5c104500d83dabe035a2701d31901500ec5c002c50002b4000da3c001a3000c95c00295000094000093000a94e00394200c93e002932001926005925ab404d5c0045a9e03d28d03500581dabb015002c5000eb58000b5000bb48000b40000950000940005928001920000a4e00ea49000a42000a41000a40000a3e00ba39000a32000a31000a3000592e00192dab304d5bf045a9d03d28c035ab802d31702500181d7c6015008b49002b4100aa4dab6245ab523da74235005949000941ab412aab312600a846004845006b5c003b50002b4000795c00395000094000093000a84c004840002b4f002b4e003b4b003b49000b47002b43002b42002b41002b4000aa4fac024d001a4babf247aad245001a4300da3fabd23d001a3babc237a78235001a3300094f00094e00394b00394900094700094300094200094100094000093f00093e00293b00293900093700093300093200093100093000192f00592baba12aab9127ab712600192300a84fab204d00484bab10475be04500484300d83fa9c03d00483ba9303728b03500483300182f00482b7c502700182300581fa2501d00481ba02017316015004813003c5000bb4800aa5c00395000bb4e003b49003b42003b41003b4000aa4e001a4d00c94e003949003942003941003940aae04d5ba045a9b03d28a03500182d7c4025a2401d31501500eb5c002a5000da4c002950005940a2301c00da3e00ba3900da3200ba3100ba3000c94e00594900c942005941005940aab04d7c3045a9903d289035aa802d5b9025a2201d314015003b4000ba30a9803c00bb50aa9344a5e254aa8244a9705c003c5e000c5d00db5e00bb5900db5200bb5100bb50000b4d000b4a000b46aaf345aad344001a5d001a5aaac256001a55a66254000a4d000a4a000a46001a45aaa244002a3e001a3d002959000951005949000941003939001931005929001921a9605d28805500084d8ff045aa703d5b803500182d7c2025a2101d313015002950a9f144a9a134aa2234a9b154a99134a9e244aa2244a9d144 16 65535 7 127 11 2047 24 16777215
def cc_15_86 : Nat → List (Nat × Nat) := unpackCursorV4 0xc024be83bd03bc81bc80bb82ac9eab82a50d765e7483659e64825e0d5c045b815905442a4283339e328230842a0d288328801e941e801c840aa40a80048c0009 0x5c5e000c5d00db5e001b59001b52001b51001b50ae325e001a59001a52001a51001a50000a4d000a4a000a46001a45ae1244002a3e001a3d00a95e00395d00192d00192a001926003925a61124adf05d35805500084d90c045ad903d5cc03500182d7cc02500381d2a2015003950aa9144a60134ada244a5e154aa8144a5d134ada244a5c12400bc5aadd456001b5aadc356001b4d001b45adb25aad9256005a49001a4100395aaa715600b94e00394900394200394100394000193d00193a001936003935a5b13400292e00292d00b84600484500183a00183600381d004815003b4c006a3c006b5c009a5c003a50001a40001a30ad715c00395000b94c003940a5a13400b84c0048402a1014000c5f00bc5baf245aaf0457aed456000c53000b5f001b5b001b5a001b57ae9356000b53001b4f002b4e001b4d000a5f005a5bae725aae4257ade256000a53001a4f001a4e003a4b003a49001a47001a43001a42001a41001a40001a3f001a3e001a3b005a39001a37001a33001a32001a31001a3000095f00395b00395a003957aa615600095300394f00b94e00394b00394900194700394300394200394100394000193f00193d00193b00193a001937001936003935a5913400193300292f00292e00292d00085f00485b90b05700085300b84fad804d00484bad60475ca04500484300183f00183d00183b0018377cb03500183300582fa2e02d00482ba0402735602500482300381f00381d00381b0038172a0015003813abe1540029405c9014000c5a000c56000b5a000b5600db46001b45005a49000a4100095d00095a000956002955abd15400d94e00294900294200294100294000193a00193600392e00292d00085d90705500d84dad4045a2d02d32002500281d5c8015002c5800eb5c00ec6c00db5c001b5000ca6c002a60000a50000a40ad216c00296000d95c002950abc144aac134003b5000aa5c00395000c94c003940005a50ac6234acf154aab134a2c02c003c59001c51000b5e000b5d00db4e001b4200ca5e005a5900ca52005a51005a50000a4e000a42001a3d001a3a001a36ac9235ac523400295d00295aad0156002955aad15400d94e00294200193d00193a001936002935aaa13400392e00292dace05d7ca055aa404d29404500183d7c9035a2b02d31f02500281d5c7015abb244000940903044003c5e000c5d000b4d001b45000a4d000a4a000a46002a45aba244001a3d002a3500c95e00295200094e00594900094200094100094000193600593500292a001926aa305d29305500084d90204500282d5c602500581dacc015000a3800e93c000b50000b40005a5800e93c00bc68000c60aca458000c50ac9354000a60005a58000a50005a38001a30002960ab915400e94c000a4c005a3800e92c000a4e005a49000a42000a41000a40000a3e00ba39000a32000a31000a3000e92e00292dac604d7c8045aa203d292035ac402d31c02500281d5c5015000b40ac4244ab814400084c003c5e000c5d000b5e00bb59000b52000b51000b50000b4eac7349000b42000b41000b40000a4d000a4a000a46001a45ac5244005a3e001a3d00094d00094a000946002945ab714400e93e00293daa105d29105500084d901045ac303d31b03500182d7c702500281d5c401500db4e002b4200aa36001a35005939000931aa004d28f04500a83dac1035a2801d31a01500bb5c003b50002b4000aa4c001a4000c95c003950000940000930 16 65535 7 127 11 2047 24 16777215
def cc_15_87 : Nat → List (Nat × Nat) := unpackCursorV4 0xcb04b924b783b603b581b580b482a59ea4829e0d6f5e6d835e9e5d82570d5583538441a43f843f013c8527aa2603171e160214040d8d0c030c00021402000004 0xb40aff244ab814400084c002c5e000c5d000b5e00eb59000b52000b51000b50000b4eb02349000b42000b41000b40000a4d000a4a000a46001a45b00244005a3e001a3d00094d00094a000946003945ab714400b93e00393daf805d5da05500084d910045afe03d35f03500182d7d802500381d2ab015003950ab6144a73134af9234a74154a72134ab4144af9244ab3144000c5d000c5500ab5dafc355000b4dafb345005a59000a51afa23aaf823600a95e00395900395200395100395000094d00094a000946003945ab214400393aa7113600292e00292d00a85600485500084a00084600381d004815003c5c006b4c006c6c007a6c003a60000a50000a40af616c00396000a95c003950ab114400a85c0048502aa014000c5f002c5e000c5d00ab5fb0e35d001b5bb0c357aed355001b53000b4f000b4d000b4b000b47b08345000b43000a5f000a5e003a5b003a59000a57000a53000a52000a51000a50000a4f000a4e000a4b005a49000a47000a43000a42000a41000a40001a3f005a3bb0623ab03237afd236001a3300395f00a95e00395b00395900095700395300395200395100395000094f00094d00094b00094a000947000946003945ab014400094300193f00393b00393a003937a7013600193300292f00292e00292d00a85faf705d00485baf50575d805500485300084f00084d00084b00084790f04500084300183f00483b7d703700183300582fa3502d00482ba0602735e02500482300381f00381d00381b0038172a9015003813a6f1440039302a8014000c5d001c55000b5600bb55001b4a000b46005a39001a3100095a00095600194d00194a001946003945a6e14400b93e00393900393200393100393000292e00292d00184d7d504500b83daf3035a3402d35d02500381d2a7015003b5800aa5c00bc58000c5000ab6c00ca6c003a60001a40001a30af116c003960aaf15400b94c003940a6d134003c5c00bb4c00aa4c003950aae144a6c13400381c00bc5e000c5d00ab5e001b5d00ca5e003a59003a52003a51003a50aef15e00395900395200395100395000094d00094a000946003945aad14400193d00193a001936003935a6b13400292e00292daee05d5d005500084d90e04500183d7d4035a3302d35c02500381d2a601500eb5c002a5000295000c94c002940005a50ae2244aeb154aab144a3202c001c5e000c5d002b59000b5100bb49000b4100ca5e005a5900ca52005a51005a50000a4d000a4a000a46ae5245ae1244001a3e001a3200395d00395aaec156003955a6615400094d00094a000946003945aaa14400b93e00393200292e00292daea05d7d105500084d90d045adc03d5cf035a3102d35b02500381d2a5015001a30a651347cf034000b5a000b56002b4e001b4d000a56005a5500ba4e003a42001a3e005a39001a32001a31001a3000095d00395500193d00193a001936003935a6413400292d000925adb04d5ce04500183d7ce03500582dae802500381d2a4015001a4800a94c001c50001b40005a5800a94c00dc6c001c60ae636c001b60ae5354005a58000a50001a40005a38001a3000a96c003940a63134001b5c005b4800a93c001b4e005b49001b42001b41001b4000da3e001a39001a32001a31001a3000a93e00393dae204d7cd045ae003d359035ada02d5cd02500381d2a3015001a50ae0244a6212400182c 16 65535 7 127 11 2047 24 16777215
def cc_15_88 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe80bc05b018ae83ad829ba4958c9501930483208300828182017e0857cd5603471e46023f8d3d843d013a8525aa2403151e140212040b8d0a030a0000140000 0xb2145cb2035cb1f25cb1e15c37205cb2845e000c5db2735e001b5db2625e002a5db2515e00395db2405eb2305db2205c004859371055b1d05200485100485000084d91a04500183d7e003500282d5e802500381d2b4015000b4c00ea3c00b93cb01244ac6144001c5e000c5d000b5e005b59000b52000b51000b50000b4eb1b349000b42000b41000b40000a4d000a4a000a46002a45b0024400ea3e002a3d00094d00094a000946003945ac514400b93e00393db1a05d7de05500084d919045b1603d36e03500282d5e702500381d2b3015004c5c005b4c001b4000ea4c002a4000b94c0039400048583660547dd0345e60242b201400085c000b40aff244ac414400084c000c5e91b45ab17456000c52001b5ab16356001b4d001b49001b45001b41002a5aafe256002a4d002a49002a45002a4100395aac315600394d00394900394500394100085e00085236604600484500183a00183600282a00282600381a003816000a4c000b4cb14568000d60004c5ca0935cb1325cb1215c36604c004840000c5f000c5eb3045bb2e45ab29457b1c456000c53000c52000b5f001b5b001b5a001b57b19356000b53001b4f005b4e001b4d000a5f002a5b002a5a002a57afd256000a53002a4f00ea4e002a4d001a3f001a3b001a37001a3300095f00395b00395a003957ac215600095300394f00b94e00394d00193f00193b00193700193300292f00292b00192700292300085f00485b918057000853b1804fb1504d00484b004849b1104736504500484300484100183f00183d00183b0018377dc03500183300282f00282d00282b0028275e502500282300381f00381d00381b0038172b1015003813ac11540039402b0014000c5a000c56000b5a000b5600ab46001b45005a49000a4100095d00095a000956003955ac015400a94e00394900394200394100394000193a00193600292e00292d00085d91605500a84db0f045a3a02d36402500381d2af015003c5800bb5c00bc6c00ab5c001b5000ca6c003a60000a50000a40b0d16c00396000a95c003950abf144a77134002b5000da5c00295000c94c002940005a50b01234b0a154a76134a3902c002c59001c51000b5e000b5d00ab4e001b4200ca5e005a5900ca52005a51005a50000a4e000a42001a3d001a3a001a36b04235b0023400395d00395ab0b156003955a7815400a94e00394200193d00193a001936003935a7513400292e00292db0905d7db055afb04d5dd04500183d7da035a3802d36302500381d2ae015000a40abb144912044002c5e000c5d000b4d001b4500aa5e003a52000a4e005a49000a42000a41000a40001a36005a3500094d00094a000946003945aba14400193d00393500292d001925afa05d5dc05500084d91104500582db0702500381d2ad015000a3800b93c000b50000b40005a5800b93c00ec68000c60b05458000c50b04354000a60005a58000a50005a38001a30003960ab915400b94c000a4c005a3800b92c000a4e005a49000a42000a41000a40000a3e00ea39000a32000a31000a3000b92e00392db0104d7d9045af903d5db035aff02d36002500381d2ac015 16 65535 7 127 11 2047 24 16777215
def cc_15_89 : Nat → List (Nat × Nat) := unpackCursorV4 0x9880899e5e57578d56825582550152064c0c4b814984448a3e0d20bb1a8c1a010a20098109010881088004880382028201820082000100000000000000000000 0x2b5ab07356001b4d002b45000a5eb3e25a91f256000a52001a4e001a4a001a46001a42001a3e002a3a001a36001a3200395aacc15600194d00394500392d00192900192500192100485a91d05600184a00184600582e00482d000c5f001c5b001c57000c53000b5f002b5b002b5a002b57b06356000b53001b4f001b4d001b4b001b47002b45001b43000a5f000a5e005a5b005a5a005a57b3f256000a53000a52001a47001a46005a45001a3f001a3e002a3b002a3a001a37001a36001a33001a3200095f00395b00395a003957acb15600095300194f00194d00194b00194700394500194300293f00293b00193700293300292f00292d00192b00192900192700192500192300192100085f00485b91c05700085300184f00184b00184700184300283f00283d00283b0028375ec03500283300582f00582d00482b004829005827b3d02500482300482100381f00381d00381b0038172b8015003813000b6cb35364001b4c000b48000b44000b40b0526400ea4c000a40aca16400b94c000940002920000a58002958000a5800295800281000cb6cb3a26cb3916c002920b3806c004860000c60000c50005b68005b60000b5cb34354001b4cb0425400ea4cac915400b94c002920000b5c001c50000b50000b40002920000c6c001c68000c64000c60b35458000c50b2d36c001b60b34354002920001b5c004b58001b54001b5000ea5c002a5000b95c00395000292000483837a0345eb0242b7014000d6eb3b56ab37566000d62001c6ab36466005c5e001c5d000b6e005b6ab33366000b62001b5e001b5d001b5c001b4e001b4a005b49005b48001b42001b41001b40002a6ab0326600ea5e002a5d00ea5c001a4a001a46003a3e002a3d00396aac816600b95e00395d00b95c00194a00194600293e00293d00292e003929002922002921002920b3205d0048597e305500485100184d7e204500583d004839a0803500483100282d5ea02500381d2b6015000d6cb28564b1b464000b5c005b48000b40b0226400ea3c000a30ac716400b93c000930004b58000c5d001c55000b56b28355000b4e001b4a000b46000b42000a5d002a55002a3d000a39000a35000a3100095d00395500393d00093900093500093100485900085100184d7e104591b03d004839b2f03500483100282d5e902500381d2b5015000b48000b58000b58000c6cb28458000c50b2d36cb2c26cb2b16cb2a06c004860000b5cb21050000b5cb20050000c5cb1f050000c5cb1e050004c5c 16 65535 7 127 11 2047 24 16777215
def cc_15_90 : Nat → List (Nat × Nat) := unpackCursorV4 0x9709bf589fa00ee1e770037c7967aead0d53862823506767d0c3e409b280d8026b8135c019e20cc06650229921343099024a841d500ea00740239811ac403d341e00001e 0xcb6c005b68b61364005b60000b5cb4b354001b4cb1a344002a68b60264b09254aea244003968b5f164ace154a87144002920a4303c004830001d6e000d6d000c6e000c6d000c5e001c59000c52000c51000c5000cb6eb6d36d00cb6cb6936a005b69005b68b65366b37365b1c36400cb62005b61005b60000b5e000b5d000b5c000b5a000b56b56355b4a354000b52001b4e001b4d001b4c001b4a001b46b36345b19344001b42002a6d002a6a002a69002a68b64266002a65aed264002a61000a5d000a5a000a56002a55b08254001a4d001a4a001a46002a45ae9244003a3e002a3d00396d00396a003969003968b62166003965a8a16400396100095d00095a000956003955acd15400194d00194a001946003945a8614400293e00293d00292e003929002922002921002920b5e06d0048697fb06500486100085d93405500184d7fa045a4203d00483939803500483100282d5f602500381d2c2015000c5e000c5a000c56000c52000b5a000b56005b4e001b4d000a5d002a55002a4d000a49000a45000a4100095d00395500394d000949000945000941b5c04d0048497f804500484100183d7f703500282d5f502500381d2c1015000b5d002b55002b4aae8346000a5e000a5a000a56000a52001a4eb5a24a7f8246001a42000a3e002a3a000a36000a3200095d00395500394aa8514600392d00092900092500092100085a00085600484a7f604600582e00482d000c5f000c5b000c57000c53000b5f000b5d000b5b000b57002b55000b53001b4f002b4b002b4a002b47ae7346001b43000a57000a56005a55001a4f001a4e005a4b005a4a005a47b5b246001a43001a42000a3f000a3e002a3b002a3a000a37000a36000a33000a3200095f00095d00095b00095700395500095300194f00394b00394a003947a8414600194300293f00293b00093700293300292f00292d00092b00092900092700092500092300092100085f00085b00085700085300184f00484b7f504700184300283f00283d00283b0028375f403500283300582f00582d00482b004829005827b5902500482300482100381f00381d00381b0038172c0015003813000b5c001b58000b54000b50001b4cb2d34400da5c001a50ae624400a95c001950a83144002920001d60001c50005b68005b60000b5c001b4cb3434400da5cae524400a95ca82144002920000b6c004b68000b64000b6000da6c002a6000a96c0039600029200048383910345f30242bf014005d6e000d6db5746d001c69b37465001c61000c5db56455000b6e000b6d000b6c000b5e000b5a005b59005b58000b52000b51000b50001b4e005b4ab33346001b4200da6e002a6d00da6c000a5a000a56002a4aae4246003a3e002a3d00a96e00396d00a96c00095a00095600394aa8114600293e00293d00292e003929002922002921002920b5506d00486992606500486100085d92505500583d004839a0a03500483100282d5f202500381d2be015001c6c005c58000c50001b68b27364b4c35400da4c001a40ae323400a94c001940a80134004b4c000c5e000c5a000c56000c52000b5a000b56b27346001b45002a4d001a49001a45001a41001a3d002a3500394d00194900194500194100193d00393500085d9240557f404d004849b5204500484100483900183100282d5f102500381d2bd015000c58000c58001d6cb3546cb2735c001b50b5026cb4f16cb4e06c004860001b4c00da3c00a93cae2234a7f134001c5e005c59001c52001c51001c50000b5e000b5db4c34e001b49001b42001b41001b4000da4e002a4d001a3d001a3a001a36002a35ae123400a94e00394d00193d00193a001936003935a7e134b4b05d7f3055b4704d38904500183d7f203500282d5f002500381d2bc015004d6c005c5c000c5000da5c002a5000a95c0039500048683830649220445ef0242bb01400185c001b40ae0234a7d13400183c000c5d000c59000c55000c517f435d001b59b48355001b51000b4db47345002a5d002a59002a55002a51002a3aadf23600395d00395900395500395100393aa7c13638305600485500084a00084600183e00183200282a00282600381a003816000b5c000c5c004d6ca0b46cb4536c001b60b4426cb4316c38305c004850000c5f005c5e000c5db5335fb5135d001b5b001b59b4d357b1c355001b53001b51000b4f000b4d000b4b000b47b4a345000b43002a5f00da5e002a5d000a4f000a4b000a47000a43001a3f002a3b002a3a002a37ade236001a3300395f00a95e00395d00094f00094b00094700094300193f00393b00393a003937a7b13600193300292f00292b000927002923b4905fb4605d00485b004859b4205738205500485300485100084f00084d00084b00084792104500084300183f00483b7f103700183300282f00282d00282b0028275ee02500282300381f00381d00381b0038172ba015003813005c5e000c5d000b5d000b59001b55000b51000b4d001b45002a5d001a59001a55001a51001a3d002a3500395d00195900195500195100193d003935b4005d00485991f05500485100084d91e04500282d5ed02500381d2b9015 17 131071 7 127 11 2047 24 16777215
def cc_15_91 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c57958d9501900a8f02888d820d7d0a7c02758d74827009698d4c3b215620021f021d041c021b021a02180417021602158112860c8c0a84048c040102040004 0xc5f000c5e00ec5b00ec5a00ec57ba1456000c53000c52000b5f001b5b001b5a001b57b9f356000b53001b4f001b4d001b4b001b49001b47001b45001b43001b41000a5f002a5bb9a257000a5300ea4f00ea4d002a4b002a4900ea47b94245002a43002a41001a3f001a3d001a3b001a37b8d235001a3300095f00395b00395a003957b7f15600095300194f00194d00394b00394900194700194500194300194100193f00193b00193700193300292f00392b00392a003927a4812600292300085f00485b00485700085300484700e84600484500183f00183b00183a00183700183600183300282f00482b00482700282300181f00381b00381a003817003816003813000d6cb7c564b7a464000b5c004b58000b54000b50008b48000b40b7416400194000993c000930000b5c000c6c004c68000c64000c60b7c458000c500019303dc06c00486093d054000b4c00993c008c68000c60b7a458000c50000b6000eb58000b50003960b7315400994c93c05400e83c004830002b5c004b58002b54002b50008b48001b40002a58b13254b7624400194000993c002930a47124002c5c004c58002c54002c50b1324c002a400019303c005c00485062a024002a3c00992c008c58002c50002b50b7624c002a4000ea3c002a3000395000994ca4612400e83c004830629024000a4c008a38001c50008b58000b50009b48000b40000a50000a4000e82c004820009c68000c60b74458000c50000b6000eb58000b50001a60b73254008a4c93b05400e83c004830000d6eb7d56a965566000d62000c6e00ec6ab7b466000c62004c5e004c5d004c5c001b6ab79366008b5e001b5d008b5c003b4e001b4db7825d002a5964d255002a5100ea4d002a49b77245002a41001a3db7523500396ab7216600995e00395d00995c00194e00194d00193e00393900193200193100193000392aa4512600486a93a06600e85e00485d00e84e00484d00e84c00484900484200484100484000183d00383500482a62802600381d001815000c5f000c5e00ec5bc4745ac44457c35456000c53000c52000b5f001b5b001b5a001b57c2c356000b53001b4f003b4e001b4d000a5f002a5bc10257000a5300ea4fc0824d002a4b002a49bfa247b10245002a43002a41001a3f001a3d001a3b001a37bdb235001a3300095f00395b00395a003957ba315600095300194f00194e00194d00193f00193e00193b00393900193300193200193100193000292f00392b00392a003927a4412600292300085f00485b93905700085300e84fb7e04d00484b004849b710473b604500484300484100183f00183d00183b00183780103500183300282f00482b62702700282300381f00381d00381b0038172c3015003813000a50002950000a50002950b6c364b6f264b6e16400292037205c004850000c50000b40000b50000b40000c50b6c264b6b254b6a244000b5c000b4c000b5c000b4c000a30005d6cb6846cb6736c000b40b6606c004860002d6c00bc6c00ab6c000b40003a6000ca5c00ca50003960003958b63154ad0144a89134002c50000a30003950002940003d6c00ec6c00db6c000b40002a6000ca5c00ca50002960002958b63154b0b144aec13437205c003a50003950acf144a88134002a50002950b0a144aeb134 16 65535 7 127 11 2047 24 16777215
def cc_15_92 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa252969033e58c9c6022c3103870c19197cc816212f8d782ba15829d78e805cc2e01684b024e527013048c6460230108878601e 0x2c50002a50b90234a5312400ab40b96234a55144a52124b9c04ca51014372354b9c244b8f124b88044a5001400ac6c00ec68b9846400ac60000c5cb9e454001b68b92364b9d354000a50002a48b95244b8e234003968a54164b87154a4f124b9b06c00486037205c000b40b96244b86144000a30000b50000b40b96244b85144000c5eb9945ab98456000c52001b5ab97356001b4d001b49001b45001b41002a5ab9525600ea4e002a4d00395ab8415600394d00394900394500394100284d00284900484500284100183a00183600282d00482500381a003816a4e124b83144a4d124002a50b90244a4c124002b40b8203400aa50b90244a4a154b81144b8f05cb9345ab9245600eb5ab91356006b4e003b42002a5ab8e256001a4e001a4d00ea3e002a39002a32002a31002a3000395ab8015600193d00193500292d00292a002926003925a4912400e83600483500282d00482500381a003816007a4e003a42007a3e001a32b8c14db83145b8a13da5513500e92db8612500e826004825b8a254b8201400ab50b83254b85134b81124b8805c000a40000b40b86244b8514400a940b8204cb83344a4a154b81144003c5e000c5d007b5e001b52000b4e00eb49000b42000b41000b40000a4d000a4a000a46001a45b8b244001a3d001a35b8915da5415500094db8714500e93db8413500192db8012500084d00484500e83600483500182a001826 13 8191 5 31 11 2047 24 16777215
def cc_15_93 : Nat → List (Nat × Nat) := unpackCursorV4 0xa584a5809b94998498828f928f018e028b8576aa7680708c70806f036d836d806d016d006c816b826b806b016885599e588254094d8d1ede1e800f9e0f01001e 0x3c5000bb48003a5000c95c00bb4e003b49003b42003b41003b4000aa4e003a49003a42003a41003a4000c94e00294dbbd04d632045bad03d2e3035b8302d32d02500281d62e015005b5c001a5000da4c00195000a940b8201c00da3e00ba3900da3200ba3100ba3000a94e00e94900a94200e94100a940bba04d62d045bab03d2e2035bb702d630025b8101d32c015003b4000ba30baa03c00bb50bb8344a5c154bb7144ba905c003c5e000c5d00db5e00bb5900db5200bb5100bb50000b4d000b4a000b46bbe345bbc344001a59000a5100ea49000a41003a39002a3100295d00295abbb156002955a6115400094d00094a000946002945bb914400193e00193d00e92e002922ba805d2e105500084d93f045bb603d631035b8002d32b02500281d62c015009b4e003b42009a39000a31bb414dbad14500d93dbb2135baf12daa212500d836004835001a50bb2244bac124bad254a9d134bab124baf344001a4000ba30baa02cbaa03400bb50bad344bac154bab144ba903c000c5d000c55009b59000b5100da5e001a59001a52001a51001a50000a4d000a4a000a46001a45bb3244003a3e001a3d00d95dbb115500094dbb0145bae13daa113500192dba812500d85600485500084a00084600182d004825001b5c008b48008c58001c50001b50000a50007a4c001a40000a3000d83c004830008c6c007b6c001b60000b50000b40ba626c001a6000da5c001a50ba524400d85c004850803024000c5f003c5e000c5d000b5f000b5e001b5b001b59000b57000b53000b52000b51000b50000b4f000b4e000b4b00eb49000b47000b43000b42000b41000b40001a5f00da5e001a5b001a59000a57001a53001a52001a51001a50000a4f000a4d000a4b000a4a000a47000a46001a45bd4244000a43001a3f003a3e001a3d00d95fbcf15d00295bbcc157a7b15500295300094f00094d00094b000947bc814500094300e93fbc313d00293bbbf137ac213500293300192f00192d00192b001927bb512500192300d85fba705d00485bba40572e005500485300084f00084d00084b00084793e04500084300e83fb7f03d00483bb7203732a03500483300182f00182d00182b00182780202500182300281f00481b62b01700281300ec5e000c5d001b5d001b59001b55001b51ba225d002a59b98255002a51000a4db9e245001a3db9123500395d00395900395500395100392aa5812600085d00085900485500085100084d00484500183a00183600381a003816b8c144001c5e000c5d007b5e003b52000b4e00eb49000b42000b41000b40ba025db92255000a4db9d24500ea3db9723500094d00094a000946003945b8b14400193d00193500392aa5712600084d00484500e83600483500381a003816 16 65535 7 127 11 2047 24 16777215
def cc_15_94 : Nat → List (Nat × Nat) := unpackCursorV4 0xce1ecd02c68d97de9780918c8d098d00870c8289614361005b0c5b0059834a9e498245093e8d3c843c01398524aa24801e8c1e801d030e1e0d0208890684000d 0xbc5abe3456be235abe1356008b49002b41002a5abdf256001a4d001a4500395abb615600b94e00394900394200394100394000193e00193d00292d00292a002926003925a5b12400b84600484500282a00282600381d004815003b4c00993c006b5c003b50002b40009a5c002a30bdd15c00395000b94c003940a5a12400b84c0048402f6014000c5f00bc5bbf845abf6457bf3456000c53000b5f00eb5bbf135abef357bec356000b53002b4f002b4e003b4b003b49002b47002b43002b42002b41002b40000a5f002a5b002a5a002a57be4256000a53001a4f001a4e001a4d002a3f00ea3e002a3b002a39002a37002a33002a32002a31002a3000095f00395b00395a003957bb515600095300394f00b94e00394b00394900294700394300394200394100394000193f00193e00193d00292f00292d00292b00292a002927002926003925a5912400292300085f00485b94a05700085300b84fbde04d00484bbdc04764604500484300e83fb8d03d00483bb750373b703500483300282f00282d00282b00282763502500282300381f00381d00381b0038172f5015003813005b49001b41005a49000a4100c94600294500c84dbda045bb403d2ea035b8c02d33402500bb5c003b50001b4000aa5c003a50000a40000a3000c94c002940008b49001b41008a49000a4100c94dbd7145bd313da7f135bc712dac612500c846004845009b5c003b50001b40007a5c003a50000a40000a3000c84c004840001b4f001b4e003b4b003b49000b47001b43001b42001b41001b40000a4f000a4e003a4b003a49000a47000a43000a42000a41000a40000a3f000a3e001a3b001a39000a37000a33000a32000a31000a3000c94fbd914d00294bbd8147bbc14500294300d93fbd213d00293bbcd137a7e13500293300e92fbc612d00292bbc1127ac512500292300c84fbd604d00484bbd504780d04500484300d83fbb303d00483bba50372e903500483300e82fb8b02d00482bb7302733302500482300281f00481b63401700281300bb4e003b4200ba39000a3100d936002935bd304d80c04500d83dbd1035b8a02d332025bd1254001a4080b024000c5a000c5600bb49000b41000a5d000a5a000a56001a55bd225400da4e001a49001a42001a41001a40003a3e001a3d00095a00095600d94600294500192d00292500085d94505500d84dbd0045b8903d33103500182d80a025001b5c005b48005c58001c50001b50000a5000aa4c001a40000a3000d93c002930005c6c00ab6c001b60000b50000b40bce26c001a6000da5c001a50bcd24400d95c002950bbb124003b50003a5000aa4c00c95c003a4000ab50bca254ab3134bba124b8803c003c59002c5100ab5e00eb5900ab5200eb5100ab50000b4e000b42001a5d001a5abcb256001a55bbc25400da4e001a42003a3e001a3d00095e00095d00d94e00294200293d00293abc0136002935ab713400192d00192a001926002925bb9124bc905d633055bb004d2e6045b8703d33003500182d80902500281d62f01500aa4e003a4200aa3e001a3200e926002925bc704d808045baf03d2e503500e82dbc5025bc5344000a40941044003c5e000c5d000b4d000b4a000b46001b45bc634400aa5e001a52000a4e00ea49000a42000a41000a40001a3a001a3600094d00294500193a00193600e926002925bae05d2e405500084d94004500183d80703500e82dbc4025000a4c005a38001c50005b58000b5000bb48000b40000a50000a4000e92c002920000b50000b4000ea5800593c00bc68000c60bc2458000c50000b6000eb58000b50001a60bc1254005a4cbc015400e93c002930 16 65535 7 127 11 2047 24 16777215
def cc_15_95 : Nat → List (Nat × Nat) := unpackCursorV4 0xb1895f12a66518d85f7080dd4f3a026d9ad80da822c2456868f791a1200d3e867910ab2144428803d507220e401c0233141350183028203080600003 0x2c50000b50000b40001920000b50000b4000ea4800b93c000c60000c5000eb6800eb60000b5cbfe354002b4cbfd254005a4cbc015400b94c001920002c5c004c58002c54002c50005b5c001b5000b95c0039500019300048483c00448170342ff014000d6ec0756ac03566000d62000c6e00ec6ac01466000c62002c5e002c5d002c5c001b6abff366005b5e001b5d005b5c003b4e001b4d002a6abfc26600ea5e002a5d00ea4e002a4d00ea4c002a49002a42002a41002a40001a3d002a3500396abbf16600b95e00395d00b95c00194e00194d00193e00393900193200193100193000292a001926bfb05d00485964d05500485100e84d004849b7704500484100183d81603500282d64002500381d2fe015003930a6f1242fd014000b5600bb5500db4e002b42000a5d002a55001a3d000a3500095a00095600194e00194d00b93e00393900393200393100393000292d00292a002926003925a6e124b9304d3be04500b83dbf903500282d63f02500381d2fc015003b5800c95c00bc58000c5000ab6c003b60002b4000ca6c002a30bf716c003960bbe15400b94c003940a6d124003c5c00bb4c00c94c003950bbd144a6c12400381c00bc5e000c5d00ab5e003b59003b52003b51003b5000ca5e002a5dbf515e00395900395200395100395000094d00094a000946003945bbc14400193e00193d00292d00292a002926003925a6b124bf405d64a05500084d94d045b9203d3bd03500282d63e02500381d2fb015002a30a6a12463d024000b5600eb5500ab4e003b42000a5a000a56001a4e001a4d00ea3e002a39002a32002a31002a3000095d00395500193d00093500292d00292a002926003925a69124be204d64904500e83dbf203500282d63c02500381d2fa015002a5800c95c00dc6c002c6000eb58000b50002b40bf026c002a60beb25400ea3c002a3000c96c003940a68124002c5c00eb4c00c94c002a50bea244a6712400282c00ec5e000c5d00db5e002b59002b52002b51002b50bee25e002a59002a52002a51002a50000a4d000a4a000a46002a45be9244001a3e001a3d00c95e00395d00292d00292a002926003925a66124bed05d3bb05500084d94c045be103d64803500282d63b02500381d2f9015002c50002b5000ea4800c95c00eb4e002b49002b42002b41002b4000da4e002a49002a42002a41002a4000c94e00394dbea04d3ba045be703d637035be002d64302500381d2f8015005b5c001a5000195000a94c00194000aa50be7244be6154bba144b8f02c002c5e000c5d001b59000b5100bb49000b4100aa5e00ea5900aa5200ea5100aa50000a4d000a4a000a46beb245be9244002a3e002a3200395d00395abe8156003955a6115400094d00094a000946003945bb914400b93e00393200192e00192dbe505d63605500084d94b045bdf03d642035b8e02d3b902500381d2f7015003950bb8144a60124a5f124be0244a5e124be0244a5c154bb7144 15 32767 6 63 11 2047 24 16777215
def cc_15_96 : Nat → List (Nat × Nat) := unpackCursorV4 0xdd24d70cd583c0aabe84bc84b68cb601b502b304b085b001ae04a49373e27301641e6400551e53835380449e1957128d1182108210010d060c81078a0682000d 0xec5e002c59002c52002c51002c5000db5e001b5dc2025e002a59002a52002a51002a50000a4e000a4d001a3d001a3a001a36002a35be923400c95e00395d00292d00292a002926003925a78124c1f05d3ca055c1604d65904500183d81e03500282d64502500381d305015001d6c00bc6c003b6000ab5c00ab5000ca6c000a40003960003958c1a154bcb144a77124b01234a7f144a76124001c5e001c52000b5e000b5200ab4e00eb4900ab4200eb4100ab4000ca5e002a52000a4e000a4d002a3d002a3abfd236002a35b0023400c95e00395200394d00394ac19146003945a7e14400193e00193d00292d00292a002926003925a75124c1c05d81d055c1404d658045b9d03d3c903500282d64402500381d304015001c50003a50001a40000930001c50001a4000aa3c00d94c003d6c005c6c001b6000ab5c00ab50001a60001a58c1a254c1924400d96c000940be812437205cbe7234a74124003b50003950bca144a7312400ab40af9234c13144a72124b9c03c001a30001b50001a50c13244be612400ac6c00ec68c1746400ac60000c5cc16454001b68c15364c14354002a48af8244be5234003968c12164bc9154001930a71124b9b04c004840002d6e000d6d00ac6ec2946d00ac6cc2646a00ec6900ec68c22466c03465b1c46400ac6200ec6100ac60000c5e000c5d000c5c000c5a000c56c21455c1e454000c52001b6d001b6a001b69001b68c1d366001b65bf3364001b61000b5d000b5a000b56001b55c1b354003b4e001b4d000a6e000a6d000a5e002a59000a52000a51000a50002a4d002a4a002a49002a48bfc246002a45afd244002a41001a3d001a3a001a36002a35be423400396d00396a003969003968c18166003965a7b16400396100095d00095a000956003955bc815400194e00194d00193e00393900193200193100193000292d00292a002926003925a70124c1106d00486965706500486100085d956055b9a04d0048493c804500484100183d81c03500282d64102500381d303015bc7144001c5e000c5d00ab5e003b52000b4e00eb49000b42000b41000b40000a4d002a4500ea36002a3500094d00094a000946003945bc614400193d00193500292d003925c0f05d81a05500084d95504500e83dc0b03500381d30201500ec5e000c5d001b5d001b59001b55001b51000a5d000a59002a55000a51000a4d002a45001a3a001a3600395d00295900295500295100292d003925c0d05d00485995405500485100084d95304500183d81903500381d301015000b40bc5144950044001c5ac0b456000b5ec0a35a954356000b52001b4e001b4a001b46001b42001a4a001a46002a3d002a39002a35002a3100395abc415600393d00293900293500293100292d00392500485a94f05600e83e00483d00282a002826000c5f001c5b001c5a001c57c0e456000c53000b5f000b5e00eb5b00eb5a00eb57c0c356000b53000b52001b4f001b4e001b4b001b4a001b47001b46001b43001b42000a5f002a5b002a57000a53001a4f001a4b001a4a001a47001a46001a43002a3700ea36002a3500095f00395b00395a003957bc315600095300194f00194b00194700194300193f00193d00293b00293900193700193500193300193100292f00292d00192b00292700392500292300085f00485b94e05700085300184f00184d00184b00184781804500184300e83f00e83d00483b00483900e837c0903500483300483100282f00282b00282700282300381f00381d00381b003817300015003813000d6cc02564c00464000b5c002b58000b54000b50005b48000b40bc216400194000b93c000930000b48001948000b58001a5800182000ac6cc0636cc0516c001930c0406c004860000b5c000c6c002c68000c64000c60c02458000c50b2c26c002a60bfe254001930000b4c00b93c005c68000c60c00458000c50000b6000eb58000b50bfd25400ea3c002a30003960bc115400b94c 16 65535 7 127 11 2047 24 16777215
def cc_15_97 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc00b808b20cb181a1a0a101a100a0819c88764d7483659e64825e0d5c834d9e4c82460d175e160215021304120211020f040e020d020c810986038c02030004 0x2d6cc0246cc4036cb2625c002a50c3f16cc3e06c004860004d6c00ec5c000c5000db5c001b5000c95c0039500048683cf06496204482703430b01400285c000c5d000c59000c55000c51001b5d001b59001b55001b5166225d002a59c3b255002a51000a4dc1f245001a3dbed23500395d00395900395500395100392aa8b1263cf05600485500084a00084600183a00183600282e00282200381a003816000b5c000c5c004d6cb7c46cc3936cc3826c002a60c3716c3cf05c004850000c5f00ec5e000c5d001b5f00db5e001b5d000b4f000b4b000b47000b43c4325fc4125d002a5b002a59c3d257b1c255002a53002a51000a4f000a4d000a4b000a47c1e245000a43001a3f001a3d001a3b001a37bec235001a3300395f00c95e00395d00094f00094b00094700094300193f00193b00093700193300292f00392b00392a003927a8a126002923c3c05fc3a05d00485b004859c360573ce05500485300485100084f00084d00084b00084796104500084300183f00183d00183b00183782603500183300282f00482b66102700282300381f00381d00381b00381730a015003813003950bda144309014000c5d000c55005b59000b5100ca56002a55000a4a000a4600c95e00395900395200395100395000094d00094a000946003945bd914400193e00193d00292a00292600c85dc3405500084d95f045ba003d3cc03500381d308015003c5800bb5c00bc6c00ab6c003b60000b50000b4000ca5c002a50c3216c00396000c95c003950bd8144a89124003950bd7144a88124000c5d000c55008b59000b5100ca5dc30255000a4dc1c245c0f23db1a23500c95e00395900395200395100395000094d00094a000946003945bd614400193e00193d00392aa8712600c85600485500084a00084600381d004815003c5c009b4c009c6c007b6c003b60000b50000b40c2e16c00396000c95c003950bd514400c85c004850307014000c5f001c5e000c5d000b5f000b5e003b5b003b59000b57000b53000b52000b51000b50000b4f000b4e000b4b00eb49000b47000b43000b42000b41000b4000ca5fc3325d002a5bc31257bf3255002a53000a4f000a4d000a4b000a47c1b245000a4300ea3fc0e23d002a3bbff237b19235002a3300395f00c95e00395b00395900095700395300395200395100395000094f00094d00094b00094a000947000946003945bd414400094300193f00193e00193d00292f00392b00392a003927a8612600292300c85fc2f05d00485bc2d05781f05500485300084f00084d00084b00084795e04500084300e83fb9f03d00483bb790373cb03500483300282f00482b66002700282300381f00381d00381b003817306015003813000b50001950000b40001a40b6c454c2b354c2a154001930000c50000a50000a50000a40b6c364c28354000a50c27234000b5c000a38000c58000b5800093000ed6cc2546cc2426c000a40c2306c004860002d60000c6c00ec5800ec5000db6c002a60002a48bfe244beb23400c96c001930a7a124002c5c00da4c00c94c002a50bea234a7912400282c 16 65535 7 127 11 2047 24 16777215
def cc_15_98 : Nat → List (Nat × Nat) := unpackCursorV4 0x9bc0cd6126a0332859900cc6065e0b25937d2bbce35dd14ed827386b8235b714da826a06adaed17ac8b803e4f1f200db3c42571dc68d4342f76118c08808048001020001 0x1a30001b50001a50c5e244bac124002a4000bb40c5c244a9d134bab124c5903ca98014baa014372354c5a244c59144ba9024a9701400dc6c00bc68c6246400bc60000c5cc61454001b68c60364c5f354002a68c5d264c5b254001a30003948aa1144ba8134a96124c5804c004840000c5f000c5d000c5b000c59000c57000c55000c53000c5100db5f00db5d001b5b001b5900db57c6b355001b53001b51000b4f000b4d000b4b000b47c69345000b4300da5f00da5d002a5b002a5900da57c66255002a53002a51000a4f000a4d000a4b000a47c63245000a43001a3f002a3bc57237001a3300095f00095d00395b00395900095700095500095300095100094f00094b00094700094300193f00393b00393a003937ba713600193300292f00392b00392a003927a9512600292300485700d85600485500084f00084b00084a00084700084600084300183f00483b00483700183300282f00482b00482700282300081f00381b00381a003817003816003813001c6c004c68001c64001c60008c58000c50001b68c39364c5335400095000794c001940ba6134001d6c004d68001d64001d60c3935c001b5000094040f06c004860858034001b4c00793c008d68001d60001c60c5335c001b5000db4c001b4000396000795cba513400d84c004840857034002c6c004c68002c64002c60008c58000c50002a68b44264c4f25400095000794c002940a94124002d6c004d68002d64002d60b4425c002a5000094040406c00486066a024002b4c00793c008d68002d60002c60c4f25c002a5000da4c002a4000396000795ca9312400d84c004840669024004d6e004d6d004d6c008c6e000c6d008c6c003c5e000c5dc5536d001b69874365001b6100db5d001b59c54355001b51000b4dc52345c5126d002a69686265002a6100da5d002a59c50255002a51000a4dc4e24500796e00396d00796c00095e00095d00094e00394900094200094100094000393aba413600392aa9212600d86e00486d00d85e00485d00d85c00485900485200485100485000084d00384500483a85603600482a66802600381d000815000c5f003c5e000c5d00db5fcbd35d001b5b001b59cba357c35355001b53001b51000b4f000b4d000b4b000b47cb1345000b4300da5fca925d002a5b002a59ca3257b41255002a53002a51000a4f000a4d000a4b000a47c95245000a43001a3f002a3bc6d237001a3300095f00095e00095d00094f00094e00094b00394900094300094200094100094000193f00393b00393a003937ba313600193300292f00392b00392a003927a9112600292300d85fc5605d00485b004859c4d0573f905500485300485100084f00084d00084b00084797304500084300183f00483b85503700183300282f00482b66702700282300381f00381d00381b003817311015003813000c5d001c55000b5e000b5a000b56000b52000b4e001b4a000b46000b42000a5a000a5600ea3e002a3d00095d00395500393d00093900093500093100184d82c045c4b03d00483966603500483100282d66502500381d310015000c5d001c55000b5e000b5a000b56000b52000b4e001b4a000b46000b42001a4dbf2245c4923d002a39666235002a3100095d00395500393d00093900093500093100392aa9012600085a00085600e83e00483d00482a664026000c5f000c5d000c5b000c57001c55000c53000b57000b5600eb55000b4f000b4e001b4b001b4a000b47000b46000b43000b42000a5f000a5b000a57000a53001a4f001a4d001a4b001a47bf1245001a4300ea3f00ea3d002a3b002a3900ea37c4a235002a33002a3100095f00095d00095b00095700395500095300194f00194b00094700194300193f00193d00093b00093900093700093500093300093100292f00392b00392a003927a8f12600292300085f00085b00085700085300184f00184d00184b00184782b04500184300e83f00e83d00483b00483900e837c4803500483300483100282f00482b66302700282300381f00381d00381b00381730f015003813000c6c002c68000c64000c6000db6c001b60002a48b2c244bf023400c96c002960001930a8e124000c6c004c68000c64000c6000db6c001b6000c96c0039600019300048483dc04482a03430e01400ed6e000d6d000c6e000c6d000c6c000c5e000c5a00ec5900ec58000c52000c51000c5000db6e001b6d00db6c000b5a000b56003b4e001b4dc4626d002a69c03265002a61000a5dc2125500ea4d002a49c01245002a41001a3dbef23500c96e00396d00c96c00095a00095600194e00194d00193e00393900193200193100193000392aa8d126c4506d00486996506500486100085d96405500e84d004849b7b04500484100183d82903500381d30d015002d6c00ec5c000c5000db5c001b50002a68b26264c20244bee23400c95c002950a8c124004a5c000c5d000c59000c55000c51001b5d001b59001b55001b51b26256002a55000a4a000a46001a3a001a3600395d00295900295500295100292d00392566205d004859c4205500485100084d96304500183d82803500482900282100381d30c015000b5c000c58 17 131071 7 127 11 2047 24 16777215
def cc_15_99 : Nat → List (Nat × Nat) := unpackCursorV4 0xb584af8cad84ac03972a9504930491048b0c8a81888486058385830182818084771346624600371e3681279e27802603171e16811503061e0581048202840005 0x1c50001a4000da3c00a94c002d6c005c6c001b6000db5c00db50001a60001a58c7f254c7e24400a96c000940bbb124002c50002a5000da3c00c95cbe7244ab3134bba124002c5e002c52000b5e000b5200db4e00bb4900db4200bb4100bb4000aa5e001a52001a4d001a4ac7c246001a45be9244002a3e001a3d00a95e00395200094e00094d00393d00393ac77136003935ab713400192d00192a001926003925bb9124c7b05d66c055c5b04d3fb045c7203d67003500182d85a02500381d340015003c50000b50000b40001920000b50000b4000ba4800e93c000b50000b4000ba4800593c000c60000c5000bb6800bb60000b5cc79354003b4cc78254005a4cc7715400e94c00192037205c003c50003950bb8134aa912400bb40ada244c71134aa8124c5a04c00bb40be0244c70134bb7124c5904c000a30000a30000b50000b40c71244c7014400dc6c00bc68c7546400bc60000c5cc74454001b68be1364c73354002a68ad9264c72254000950003948c6f144bb6134aa7124c5806c004860003d6e000d6d00dc6ec9246d00dc6cc8f46a00bc6900bc68c8b466c87465b1c46400dc6200bc6100bc60000c5e000c5d000c5c000c5a000c56c86455c83454000c52001b6d001b6a001b69001b68c82366001b65bec364001b61000b5d000b5a000b56001b55c80354002b4e001b4d002a6d002a6a002a69002a68c7d266002a65ade264002a61000a5d000a5a000a56002a55c7a254001a4e001a4d001a3e002a39001a32001a31001a3000096e00096d00095e00395900095200095100095000394d00394a003949003948c76146003945ac214400394100193d00193a001936003935bb513400292d00292a002926003925aa6124c5706d0048693fa06500486100085d974055c6e04d00484967804500484100183d85903500282d66b02500381d33f015000c5d000c59000c55000c5100db5e001b5dc6c25d002a59c62255002a51000a4dc64245001a3dc6023500395d00395900395500395100392aaa512600185d00185900485500185100084a00084600183d00483500381a003816bb4134009c5e003c52000b5e000b5d00db4e001b49001b42001b41001b40c6a25dc6125500da4dc67245001a3dc5f23500094d00094500193d00193a001936003935bb313400392aaa412600d84600484500183d00483500381a003816001b40c5e234bb2134000c5d000c59000c55000c51c6835d001b59c62355001b51000b4dc6734500da5e002a5d002a3ac5d23600395d00395900395500395100393abb113600285d00285900485500285100084a00084600282d00482500381a003816aa0124002a50c5c234a9f124006c5e003c52c6535dc6135500db4dc64345000a5e000a5d00da4e002a49002a42002a41002a40002a3ac5b23600094d00094500393abb013600292d00292a002926003925a9c12400d84600484500282d00482500381a00381637205cbad134a9b124002b50002a50c5c244a9a12400bb40c5e244aa2134a99124c5a03c 16 65535 7 127 11 2047 24 16777215
def cc_15_100 : Nat → List (Nat × Nat) := unpackCursorV4 0xab039c1e9b02948d93039281839e82827c0d4d5e4c024b0249044802470245044402430242813f863e823d823d013a06340c328330841ea4188c1703022a0004 0x2a40abe12467502400ac5e003c5200db46001b45000a5e000a5d00da4e002a49002a42002a41002a40001a3a001a3600094d00094500193d00393500292d00292a002926003925abd124c9905d68305500d84dc9e04500282d67402500381d345015002b5800c95c00ed6c002d60002c5000db4c001b40c9c26c002a6000da4c002a40c7c23400c96c003950abc124003950bca134ab6124ab5124008c59002c5100ab5dc9a355c9934dc16345000a5d000a55002a3ac7b23600a95e00395900395200395100395000094e00094d00393abc913600292d00292a002926003925ab212400a85600485500282a00282600381d004815003c5c00794c006c6c003c60002c50007a6c002a40c9716c00396000a95c003950ab112400a85c004850344014002c5f002c5e003c5b003c59002c57002c53002c52002c51002c5000ab5fca135d001b5bc9f357c83355001b5300db4fc9d34d001b4bc9b347c1e345001b43000a5f000a5e000a5d002a4f00da4e002a4b002a49002a47002a43002a42002a41002a40001a3f002a3b002a3a002a37c7a236001a3300395f00a95e00395b00395900295700395300395200395100395000094f00094e00094d00193f00393b00393a003937bc813600193300292f00292d00292b00292a002927002926003925ab012400292300a85fc9805d00485bc9605768105500485300d84fc6304d00484bc4e0473ff04500484300183f00483b86503700183300282f00282d00282b00282766f02500282300381f00381d00381b003817343015003813000b50001a50000b40001a40b6c454c94354c93254001a30000c50000950000a50000a40b6c364c91354000950c90134000b5c000938000c58000b5800083000bd6cc8e46cc8d16c000940c8c06c004860000b48001a48000b58001a5800192000dc6cc8a36cc8926c001a30c8806c004860003d60000c6c00bc5800bc5000ab6c00ca6c001a30003960003948c79144bbe134aaf124003c5c00aa4c00c94c003950bbd134aae12400381c00bc5e003c59003c52003c51003c5000ab5e001b5d00ca5e002a5dc8515e00395900395200395100395000094e00094d00193d00193a001936003935bbc13400292d00292a002926003925aad124c8405d67a055c6104d3fd04500183d85c03500282d66e02500381d342015001d6c00ec6c002b6000db5c00db50002a60002a58c7f254c7c24400c96c000940aac124ae2244ac6134aab124001c5e001c52000b5e000b5200db4e00bb4900db4200bb4100bb4000ca5e002a52002a4d002a4ac7e246002a45ae1244001a3e001a3d00c95e00395200094e00094d00393d00393ac78136003935ac513400292d00292a002926003925aaa124c8105d85b055c5f04d3fc045c7303d67903500282d66d02500381d341015001c50002a50001a40000930 16 65535 7 127 11 2047 24 16777215
def cc_15_101 : Nat → List (Nat × Nat) := unpackCursorV4 0xaf4f4cd5e591b260d845dc1c0df03cf7027846bbc0dc03cdf026c46aa77952029a1e4d0022c79130689803d4f13d5c911a438a21410f0346b1a183b0b4181e780d04000d 0xc5e000c5a000c56000c52000b5a000b56001b4d001b49001b45001b41000a5dc9e255cbf24d002a49694245002a4100394d00194900194500194100193d00393500392aad412600d84e00484d00183a00183600482a692026000c5f000c5e000c5b000c5a000c57000c56000c53000c52000b5f000b5b000b5a000b57000b56000b53001b4700db46001b45000a5f000a5d000a5b000a57c9d255000a5300da4f00da4d002a4b002a4900da47cc0245002a43002a41001a3f001a3b001a37001a3300095f00095b00095700095300094f00094d00194b00194900094700094500094300094100193f00193d00093b00193700393500193300292f00392b00392a003927ad312600292300085f00085d00085b00085798505500085300d84f00d84d00484b00484900d847cbe04500484300484100183f00183b00183700183300282f00482b69102700282300381f00381d00381b003817353015003813001d6c002d68001d64001d6000ec6c000c60002a58b50254c9c24400c96c002960000940ad2124001d6c004d68001d64001d6000ec6c000c6000c96c00396000094000485840f054984044352014001d6e001d6d001d6c00ec6e000c6d00ec6c003c5e000c5d00db6e001b6d00db5e001b5d00db5c001b59001b52001b51001b50000b4d001b45cbc26d002a69c8b265002a6100da5d002a59ca7255002a51000a4dc9b245001a3dc8223500c96e00396d00c96c00095e00095d00094e00394900094200094100094000193a00093600392aad1126cbb06d00486987406500486100d85d004859c5405500485100084d98304500183d86f03500381d351015003950bda134350014005c59001c51000b5d000b5500ca56002a55001a3a001a3600c95e00395900395200395100395000094e00094d00193d00193a001936003935bd913400292a00292600c85dcb9055c6a04d40c04500183d86e03500381d34f015003c5800aa5c00bc6c003c60001c5000ab6c001b4000ca5c002a50cb716c00396000c95c003950bd8134ad0124003950bd7134acf124008c59001c51000b5d000b5500ca5dcb5255cb024db4b245001a3dc8123500c95e00395900395200395100395000094e00094d00193d00193a001936003935bd613400392aace12600c85600485500183a00183600381d004815003c5c007a4c009c6c003c60001c50007b6c001b40cb316c00396000c95c003950bd513400c85c00485034e014001c5f001c5e003c5b003c59001c57001c53001c52001c51001c50000b5f000b5e000b5d001b4f00db4e001b4b001b49001b47001b43001b42001b41001b4000ca5fcb825d002a5bcb6257c83255002a5300da4fcaf24d002a4bca5247b4a245002a43001a3f001a3d001a3b001a37c80235001a3300395f00c95e00395b00395900195700395300395200395100395000094f00094e00094d00193f00193d00193b00193a001937001936003935bd413400193300292f00392b00392a003927acd12600292300c85fcb405d00485bcb205787005500485300d84fc6904d00484bc5204740b04500484300183f00183d00183b00183786d03500183300282f00482b69002700282300381f00381d00381b00381734d015003813bd313400bc5e003c52000b5e000b5d00db4e001b49001b42001b41001b4000da46002a45001a3d002a3500094d00094500193d00193a001936003935bd213400292d003925cb005d86c05500d84dcac04500183d86a03500381d34c015000c5d000c59000c55000c5100db5e001b5d001a5d001a59002a55001a51000a4a000a46001a3d002a3500395d00295900295500295100292d003925cae05d00485986b05500485100084d97d04500183d86903500381d34b015001b40bd1134868034000c5e000c5a000c56000c52000b5dcac355cab34d001b4986b345001b41000a5a000a56002a4d002a49002a45002a4100394d00294900294500294100393abd013600292d00392500d84e00484d00483a86703600282a002826000c5f000c5e000c5b000c5a000c57000c56000c53000c52000b5f000b5d000b5b000b57caf355000b5300db4f00db4d001b4b001b4900db47cad345001b43001b41000a5f000a5b000a5a000a57000a56000a53002a4700da46002a45001a3f002a3b002a37001a3300095f00095b00095700095300094f00094d00294b00294900094700094500094300094100193f00393b00393a003937bcf13600193300292f00292d00092b00292700392500292300085f00085d00085b00085797c05500085300d84f00d84d00484b00484900d847caa04500484300484100183f00483b86603700183300282f00282b00282700282300381f00381d00381b00381734a015003813001c6c002c68001c64001c60005c58000c50001b68c40364ca635400095000a94c001940bce134001d6c002d68001d64001d60c4035c001b50b5026c002a60c7f234000940001b4c00a93c005d68001d60001c60ca635c001b5000db4c001b4000da4c002a40c7e23400396000a95cbcd134002d6c004d68002d64002d60005c6c000c6000a96c00396000094000485840405497b044349014002d6e002d6d002d6c005c6e000c6d005c6c003c5e000c5dca836d001b69c8b365001b6100db5d001b59ca7355001b51000b4dca534500da6e002a6d00da5e002a5d00da5c002a59002a52002a51002a50000a4d002a45002a3ac7d23600a96e00396d00a96c00095e00095d00094e00394900094200094100094000393abcc13600292a000926ca406d00486968606500486100d85d004859c5005500485100084d97a04500282d67702500381d348015003940ac112434701400dc5e002c5200ab46001b45000a4d000a45001a3d002a3500095e00095d00a94e00394900394200394100394000193a00193600292d00292a002926003925ac0124c6505d40205500a84dca204500282d67602500381d346015003c5800c95c00bc6c003c60002c5000ab5c001b5000ca6c002a40ca016c00396000a95c003950bcb134abf124 17 131071 7 127 11 2047 24 16777215
def cc_15_102 : Nat → List (Nat × Nat) := unpackCursorV4 0x88c6bd0ede800e51e7240b5679ab00cf8c67c033c05803cc0005f41afa017a06ae1e416b9f034f702768a3ac11bc34dc046989318697234af143a3b07ab03c00003c0000 0x3c5c004c58003c54003c50005b5c001b5000ea5c002a50001a300048486d2044880034697024000d6ece656ac87566000d62000c6e00bc6ace4466000c62003c5e003c5d003c5c001b6ace2366005b5e001b5d005b5c002b4e001b4d002a6acdf26600ea5e002a5d00ea5c001a4e001a4d001a3e002a39001a32001a31001a3000396ac7616600b95e00395d00b94e00394d00b94c00394900394200394100394000193d00293500292d001925cde05d00485942805500485100b84d004849cc404500484100183d87f03500282d69602500381d42701500bc5e000c5d001b5d001b59001b55001b51002a5d002a59002a55002a51cdc15d003959c7515500395100094dc7414500193dbe313500292dadd12500085d00085900485500085100084d00484500183a00183600282a002826cd8244001c5e000c5d007b5e002b52000b4e00bb49000b42000b41000b40000a4d000a4a000a46002a45cd7244001a3d001a35cda15dbe115500094dc7314500b93dcd213500292dadc12500084d00484500b83600483500282a002826007a4e002a42007a3e001a32cd814dbe0145cd613dada13500b92dcd112500b826004825cd6244002c5e000c5d007b5e001b52000b4e00bb49000b42000b41000b40000a4d000a4a000a46001a45cd7244001a3d001a35cd515dad915500094dc7214500b93dcd013500192dbdf12500084d00484500b83600483500182a001826000b40cd1244c71144000b40cd1244c70144000c5ecd345ac75456000c52001b5acd2356001b4d001b49001b45001b41002a5acd0256002a4d002a49002a45002a4100395ac6f15600b94e00394d00384d00384900484500384100183a00183600282a00282600381d004815000c5f000c5e00bc5b00bc5a00bc57cdb456000c53000c52000b5f001b5b001b5a001b57cd9356000b53001b4f001b4d001b4b001b49001b47001b45001b43001b41000a5f002a5b002a5a002a57cd4256000a53001a4f001a4d002a4b002a49001a47001a45001a43001a41001a3f001a3b001a37001a3300095f00395bc6e15700095300b94f00b94d00394b00394900b947ccf14500394300394100193f00193d00193b001937bde13500193300292f00292d00292b002927ad812500292300085f00485b00485700085300484700b84600484500183f00183b00183a00183700183600183300182f00282b00282a00282700282600282300381f00481b004817003813000d6cccc564cca464000b5c004b58000b54000b50006b48000b40cc8264001a40009a3c000a30000b5c000c6c004c68000c64000c60ccc458000c50001a306ea06c0048609ab054000b4c009a3c006c68000c60cca458000c50000b6000bb58000b50002a60cc7254009a4c9aa05400b83c004830000a4c006a38001c50006b58000b50009b48000b40000a50000a4000b82c004820009c68000c60cc8458000c50000b6000bb58000b50001a60cc7254006a4c9a905400b83c004830003c5c004c58003c54003c50006b4c001b40009a4c002a40001a30003958b12154bdd134ad7124003c5c004c58003c54003c50001a30b1214c0039406d205c004850426014000d6eccd56a9c1566000d62000c6e00bc6accb466000c62004c5e004c5d004c5c001b6acc9366006b5e001b5d006b5c002b4e001b4d002a6acc6266009a5e002a5d009a5c001a4e001a4d001a3e002a39001a32001a31001a30cc515d00395942815500395100b94d003949cc414500394100193dbdc13500292dad612500486a9a806600b85e00485d00b84e00484d00b84c00484900484200484100484000183d00283500282d00182500481a425016000c5f000c5e00bc5bd2945ad26457d17456000c53000c52000b5f001b5b001b5a001b57d0e356000b53001b4f002b4e001b4d000a5f002a5b002a5a002a57cf6256000a53001a4f001a4e001a4d001a3f001a3e001a3b002a39001a33001a32001a31001a3000095f00395bc6d15700095300b94fce714d00394b003949cdd147b1014500394300394100193f00193d00193b001937bdb13500193300292f00292d00292b002927ad512500292300085f00485b9a705700085300b84fcce04d00484b004849cc30476d004500484300484100183f00183d00183b00183787e03500183300282f00282d00282b00282769502500282300381f00481b424017003813000c5e000c5a000c56000c52000b5a000b56001b4d001b49001b45001b4100da4e002a4d001a3a001a3600394d00194900194500194100193d00393500085d986055cc104d00484969404500484100282d69302500381d354015 17 131071 7 127 11 2047 24 16777215
def cc_15_103 : Nat → List (Nat × Nat) := unpackCursorV4 0xe280dc8cdc80db03cc1ecb02c689c00d915e9100821e8181729e72806c8c6c806c015d1e5d005b835b805a034b1e1fd7190d1881138a12820c0d0b020689000d 0x9b4e002b42009a39000a31cfe14dbe714500a93dcfc135cef12daf912500a836004835001a50cfc244be6124000c5d000c55009b59000b5100aa5e001a59001a52001a51001a50000a4d000a4a000a46001a45cfd244002a3e001a3d00a95dcfb15500094dc7b145cee13daf813500192dbe512500a85600485500084a00084600182d004825001b5c006b48006c58001c50001b50000a50007a4c001a40000a3000a83c004830006c6c007b6c001b60000b50000b40cf926c001a6000aa5c001a50cf824400a85c004850888024000c5f002c5e000c5d000b5f000b5e001b5b001b59000b57000b53000b52000b51000b50000b4f000b4e000b4b00bb49000b47000b43000b42000b41000b40001a5f00aa5e001a5b001a59000a57001a53001a52001a51001a50000a4f000a4d000a4b000a4a000a47000a46001a45d07244000a43001a3f002a3e001a3d00a95fd0215d00395bcff157ade15500395300094f00094d00094b000947c7a14500094300b93fced13d00393bcdf137afd13500393300192f00192d00192b001927be412500192300a85fcfa05d00485bcf705769e05500485300084f00084d00084b0008479b404500084300b83fcd403d00483bcc60376bd03500483300182f00182d00182b00182788702500182300381f00481b43301700381300bc5e000c5d001b5d001b59001b55001b51002a5d002a59002a55002a5100095d00095900395500095100094d00394500193a00193600292a002926cf505d0048599b305500485100084d9b204500183d88603500282d69d025cf1244001c5e000c5d00cb5e002b52000b4e00bb49000b42000b41000b40000a4d000a4a000a46002a45cf0244001a3d001a3500094d00394500b93600393500292a002926cf305d88405500084d9b104500b83dceb03500282d69c02500ca4e002a4200aa3e001a3200b926003925cf104d883045cef03d69a03500b82dcea025cef244002c5e000c5d00ab5e001b52000b4e00bb49000b42000b41000b40000a4d000a4a000a46001a45cf0244001a3d001a3500094d00394500b93600393500192a001926cee05d69905500084d9b004500b83dce903500182d882025000b40cea2449af044000b40cea2449ae044000c5ecec45a9b3456000c52001b5aceb356001b4d001b49001b45001b41002a5ace9256002a4d002a49002a45002a4100394d00394900394500394100193a00193600292a00292600485a9ad05600b84e00484d00381a003816000c5f000c5e00bc5b00bc5a00bc57cf4456000c53000c52000b5f001b5b001b5a001b57cf2356000b53001b4f001b4d001b4b001b49001b47001b45001b43001b41000a5f002a5b002a5a002a57ced256000a53001a4f001a4d002a4b002a49001a47001a45001a43001a41001a3f001a3b001a37001a3300095f00395b00395700095300394700b94600394500193f00193b00193a00193700193600193300192f00292b00292a00292700292600292300085f00485b9ac05700085300b84f00b84d00484b00484900b847ce804500484300484100183f00183d00183b00183788103500183300282f00282d00282b00282769802500282300381f00381b003817003813000d6cce5564ce3464000b5c003b58000b54000b50005b48000b40ce1264001a4000ea3c000a30000b5c000c6c003c68000c64000c60ce5458000c50001a30b2b16c003960c79154000b4c00ea3c005c68000c60ce3458000c50000b6000bb58000b50002a60ce025400ea4cc7815400b93c003930000a4c005a38001c50005b58000b5000eb48000b40000a50000a4000b92c00392000ec68000c60ce1458000c50000b6000bb58000b50001a60ce0254005a4cc7715400b93c003930 16 65535 7 127 11 2047 24 16777215
def cc_15_104 : Nat → List (Nat × Nat) := unpackCursorV4 0xf40cf381e3a0e301e281e280de88b84db683a79ea682a00d9e838f9e8e82880d595e5900530c4e894e80488c440922c322801c8c1c801b030c1e0b020689000d 0x4d6c00bc5c000c5000ab5c001b5000ca5c002a500048686dd0649be0448970346ae02400385c000c5d000c59000c55000c51001b5d001b59001b55001b51002a5d002a59002a55002a5143715d003959d1d15500395100094dc8414500193dbf413500292daee1256dd05600485500084a00084600183a00183600282a00282600381e003812000b5c000c5c004d6cccc46cd1b36cd1a26cd1916c0039606dd05c004850000c5f00bc5e000c5d001b5f00ab5e001b5d000b4f000b4b000b47000b43002a5f00ca5e002a5d000a4f000a4b000a47000a43001a3f001a3b000a37001a33d2515fd2315d00395b003959d1f157b1c15500395300395100094f00094d00094b000947c8314500094300193f00193d00193b001937bf313500193300292f00292d00292b002927aed125002923d1e05fd1c05d00485b004859d180576dc05500485300485100084f00084d00084b0008479bd04500084300183f00183d00183b00183789603500183300282f00282d00282b0028276ad02500282300381f00481b436017003813002a50d0d2446ac024000c5d000c55005b59000b5100ca5e002a59002a52002a51002a50000a4d000a4a000a46002a45d0c244001a3e001a3d00c95600395500094a00094600292d00392500c85dd1605500084d9bb045cda03d6da03500282d6ab025002c5c00eb4c00ec6c00db6c002b60000b50000b40d1426c002a6000ca5c002a50d0b24400c95c003950aec124002a50d0a244aeb124000c5d000c55006b59000b5100ca5e002a59002a52002a51002a50000a4d000a4a000a46002a45d09244001a3e001a3d00c95dd1215500094dc81145cf313db1a13500292daea12500c85600485500084a00084600282d004825002c5c009b4c009c6c007b6c002b60000b50000b40d1026c002a6000ca5c002a50d0824400c85c0048506aa024000c5f001c5e000c5d000b5f000b5e002b5b002b59000b57000b53000b52000b51000b50000b4f000b4e000b4b00bb49000b47000b43000b42000b41000b40002a5f00ca5e002a5b002a59000a57002a53002a52002a51002a50000a4f000a4d000a4b000a4a000a47000a46002a45d07244000a43001a3f001a3e001a3d00c95fd1515d00395bd13157bec15500395300094f00094d00094b000947c8014500094300b93fcf213d00393bce2137b1913500393300292f00292d00292b002927ae912500292300c85fd1105d00485bd0f05788f05500485300084f00084d00084b0008479ba04500084300b83fcd903d00483bcc90376d903500483300282f00282d00282b0028276a902500282300381f00481b435017003813005b49001b41005a49000a4100c94600394500c84dd0d045cfe03d6a2035cd802d6c102500eb5c002b50001b4000da5c002a50000a40000a3000c94c003940006b49001b41006a49000a4100c94dd0a145d0613dae2135cf112db0112500c846004845009b5c002b50001b40007a5c002a50000a40000a3000c84c004840001b4f001b4e002b4b002b49000b47001b43001b42001b41001b40000a4f000a4e002a4b002a49000a47000a43000a42000a41000a40000a3f000a3e001a3b001a39000a37000a33000a32000a31000a3000c94fd0c14d00394bd0b147be914500394300a93fd0513d00393bd00137ae113500393300b92fcf012d00392bce0127b0012500392300c84fd0904d00484bd0804788c04500484300a83fcfd03d00483bcf80376a103500483300b82fcd702d00482bcc70276c002500482300381f00481b43401700381300cb4e002b4200ba39000a3100a936003935d0604d88b04500a83dd04035cd602d6b9025001a50d0424488a024000c5d000c5500bb59000b5100aa5e001a59001a52001a51001a50000a4d000a4a000a46001a45d05244002a3e001a3d00a95600395500094a00094600192d00392500a85dd0305500084d9b5045cd503d6b803500182d889025001b5c005b48005c58001c50001b50000a5000da4c001a40000a3000a93c003930005c6c00db6c001b60000b50000b40d0126c001a6000aa5c001a50d0024400a95c003950be8124 16 65535 7 127 11 2047 24 16777215
def cc_15_105 : Nat → List (Nat × Nat) := unpackCursorV4 0xa89dd4402843d4181994f4ca026207221e7b6bbc035d614ea0271c6b7435b014babb47eb23e01013c808038cf1195c7f1a390d0ddd856302a02052002408100408000008 0x3d6e003d6d003d6c005c6e000c6d005c6c002c5e000c5dd4336d001b69c22365001b6100ab5d001b59d42355001b51000b4dd4034500da6e002a6d00da6c000a5e000a5d000a4e002a49000a42000a41000a40002a3acff23600a96e00396d00a95e00395d00a95c00395900395200395100395000094d00294500393ac1813600292d000925d3f06d00486944006500486100a85d004859d3005500485100084d9d004500282d6b502500381d43f015000c5d000c59000c55000c5100ab5e001b5d002a5d002a59002a55002a51d3d15d003959c1715500395100094dc9a14500193dc1513500292dafc12500185d00185900485500185100084a00084600183d00483500282a002826cfe234009c5e002c52000b5e000b5d00ab4e001b49001b42001b41001b40000a4d000a45001a3d001a3a001a36002a35cfd234d3b15dc1615500a94dd3814500193dc1413500292dafb12500a84600484500183d00483500282a002826001b40cfc234c13134000c5d000c59000c55000c51d3935d001b59c17355001b51000b4dd38345002a5d002a59002a55002a51002a3acfb23600a95e00395d00393ac1213600385d00385900485500385100084a00084600282a00282600381d004815000c5f000c5d000c5b000c59000c57000c55000c53000c5100ab5f00ab5d001b5b001b5900ab57d3c355001b53001b51000b4f000b4d000b4b000b47d3a345000b43000a5f000a5d002a5b002a59000a57000a55000a53000a51000a4f000a4b000a47000a43001a3f002a3b002a3a002a37cfa236001a3300a95f00a95d00395b00395900a957d3715500395300395100094f00094d00094b000947c9814500094300193f00393bc1113700193300292f00292d00292b002927af712500292300485700a85600485500084f00084b00084a00084700084600084300183f00483b00483700183300082f00282b00282a00282700282600282300381f00481b004817003813001c6c004c68001c64001c60006c58000c50001b68d1b364d33354000a50007a4c001a40cf9234001d6c004d68001d64001d60d1b35c001b50000a4070e06c0048608b6034001b4c007a3c006d68001d60001c60d3335c001b5000ab4c001b40002a60007a5ccf823400a84c0048408b5034003d6c004d68003d64003d60006c5c000c50007a5c002a50000a40003968b43164c97144af6124003d6c004d68003d64003d60000a40b4315c00395070306c00486043e014004d6e004d6d004d6c006c6e000c6d006c6c002c5e000c5dd3536d001b698c5365001b6100ab5d001b59d34355001b51000b4dd32345007a6e002a6d007a6c000a5e000a5d000a4e002a49000a42000a41000a40002a3acf7236d3116d00396944016500396100a95d003959d3015500395100094dc9614500292daf512500a86e00486d00a85e00485d00a85c00485900485200485100485000084d00284500483a8b403600282d00082500481a43d016000c5f002c5e000c5d00ab5fd5835d001b5b001b59d55357d17355001b53001b51000b4f000b4d000b4b000b47d4c345000b43000a5f000a5e000a5d000a4f000a4e000a4b002a49000a43000a42000a41000a40001a3f002a3b002a3a002a37cf6236001a3300a95fd4415d00395b003959d3e157b4115500395300395100094f00094d00094b000947c9514500094300193f00393bc1013700193300292f00292d00292b002927af412500292300a85fd3605d00485b004859d2f05770105500485300485100084f00084d00084b0008479cf04500084300183f00483b8b303700183300282f00282d00282b0028276b402500282300381f00481b43c017003813000c5d001c55000b5e000b5a000b56000b52000b4e001b4a000b46000b42000a5d002a55002a3d000a39000a35000a3100095a00095600b93e00393d00184d89c045d2d03d00483943b03500483100282d6b302500381d43a015000c5d001c55000b5e000b5a000b56000b52000b4e001b4a000b46000b42000a5d002a55002a3d000a39000a35000a3100194dbf9145d2b13d00393943b13500393100292daf312500085a00085600b83e00483d00481a439016000c5f000c5d000c5b000c57001c55000c53000b57000b5600bb55000b4f000b4e001b4b001b4a000b47000b46000b43000b42000a5f000a5d000a5b000a57002a55000a53001a4f001a4b000a47001a43001a3f001a3d000a3b000a39000a37000a35000a33000a3100095f00095b00095700095300194f00194d00194b001947bf814500194300b93f00b93d00393b00393900b937d2c13500393300393100292f00292d00292b002927af212500292300085f00085b00085700085300184f00184d00184b00184789b04500184300b83f00b83d00483b00483900b837d2a03500483300483100282f00282d00282b0028276b202500282300381f00481b438017003813000c6c003c68000c64000c6000ab6c001b6000ca6c002a60001a30003948b2b144bf7134af1124000c6c004c68000c64000c6000ab6c001b6000ca6c002a60001a300048486ea04489a0346b102400bd6e000d6d000c6e000c6d000c6c000c5e000c5a00bc5900bc58000c52000c51000c5000ab6e001b6d00ab6c000b5a000b56002b4e001b4d00ca6e002a6d00ca6c000a5a000a56001a4e001a4d001a3e002a39001a32001a31001a30d2816d003969c8716500396100095dc8615500b94d003949ce414500394100193dbf613500292daf0125d2706d0048699c106500486100085d9c005500b84d004849ccb04500484100183d89903500282d6b0025003d6c00bc5c000c5000ab5c001b5000ca5c002a50003968b25164c85144bf5134aef12400495c000c5d000c59000c55000c51001b5d001b59001b55001b51002a5d002a59002a55002a51b2515600395500094a00094600193a00193600292a00292643705d004859d2405500485100084d9bf04500183d89803500282d6af025004819003811000b5c000c5c003d6cce546cd2236cd2126cb2515c003950d2006c004860 17 131071 7 127 11 2047 24 16777215
def cc_15_106 : Nat → List (Nat × Nat) := unpackCursorV4 0xb91dd1d5a8e01381e9c004a479fbaef70d7846b4ceda306c29e60c12ec357306aa9e54c128c34e8bc7400328f19204ab3c55802a019147833ae130d0705034080d1a000d 0x4d6e004d6d004d6c009c6e000c6d009c6c001c5e000c5d007b6e001b6d007b6c000b5e000b5d000b4e001b49000b42000b41000b40d6226d002a69725265002a6100ca5d002a59d61255002a51000a4dd4d245001a3dd0f235d6016d00396945416500396100c95d003959d5f15500395100094dcb214500193dc2d13500c86e00486d00c85e00485d00c85c00485900485200485100485000084d00184500183d00083500482a71e02600481a451016000c5f001c5e000c5d000b5f000b5e000b5d000b4f000b4e000b4b001b49000b43000b42000b41000b4000ca5fd7425d002a5b002a59d71257d17255002a53002a51000a4f000a4d000a4b000a47d4c245000a43001a3f001a3d001a3b001a37d0e235001a3300c95fd6c15d00395b003959d68157c3515500395300395100094f00094d00094b000947cb114500094300193f00193d00193b001937c2c13500193300292f00392bb5d12700292300c85fd6305d00485b004859d5e0578d805500485300485100084f00084d00084b0008479eb04500084300183f00183d00183b0018378cf03500183300282f00482b71d02700282300381f00481b450017003813000c5e000c5a000c56000c52000b5a000b56001b4d001b49001b45001b41002a4d001a49001a45001a41001a3d002a3500a94e00394d00193a00193600085d9dc055d5c04d00484944f04500484100282d6cf02500381d44e015000c5e000c5a000c56000c52000b5a000b56001b4d001b49001b45001b41002a4d001a49001a45001a41001a3d002a3500095dca2155d5a14d00394944f14500394100292db0f12500a84e00484d00183a00183600481a44d016000c5f000c5e000c5b000c5a000c57000c56000c53000c52000b5f000b5b000b5a000b57000b56000b53001b4700ab46001b45000a5f000a5b000a57000a53000a4f000a4d001a4b001a49000a47000a45000a43000a41001a3f001a3d000a3b001a37002a35001a3300095f00095d00095b000957ca115500095300a94f00a94d00394b00394900a947d5b14500394300394100193f00193b00193700193300292f00292d00292b002927b0e12500292300085f00085d00085b0008579db05500085300a84f00a84d00484b00484900a847d5904500484300484100183f00183b00183700183300282f00282d00282b0028276ce02500282300381f00481b44c017003813001d6c003d68001d64001d6000bc6c000c6000ca6c002a60000a40003958b4f154ca0144b0d124001d6c004d68001d64001d6000bc6c000c6000ca6c002a60000a4000485870e0549da0446cd024001d6e001d6d001d6c00bc6e000c6d00bc6c002c5e000c5d00ab6e001b6d00ab5e001b5d00ab5c001b59001b52001b51001b50000b4d001b4500ca6e002a6d00ca6c000a5e000a5d000a4e002a49000a42000a41000a40001a3a000a36d5716d003969c2216500396100a95d003959d4215500395100094dc9f14500193dc1d13500292db0c125d5606d0048698c506500486100a85d004859d3405500485100084d9d904500183d8c003500282d6cc025002a50d0d2346cb024005c59001c51000b5d000b5500ca5e002a59002a52002a51002a50000a4e000a4d001a3d001a3a001a36002a35d0c23400c95600395500193a00193600292d00392500c85dd54055d3b04d70b04500183d8bf03500282d6ca025002c5c00da4c00ec6c002c60001c5000db6c001b40d5226c002a6000ca5c002a50d0b23400c95c003950b0b124002a50d0a234b0a124006c59001c51000b5d000b5500ca5e002a59002a52002a51002a50000a4e000a4d001a3d001a3a001a36002a35d0923400c95dd50155d4914db4b14500193dc1c13500292db0912500c85600485500183a00183600282d004825002c5c007a4c009c6c002c60001c50007b6c001b40d4e26c002a6000ca5c002a50d0823400c85c0048506c9024001c5f001c5e002c5b002c59001c57001c53001c52001c51001c50000b5f000b5e000b5d001b4f00ab4e001b4b001b49001b47001b43001b42001b41001b40002a5f00ca5e002a5b002a59001a57002a53002a52002a51002a50000a4f000a4e000a4d001a3f001a3d001a3b001a3a001a37001a36002a35d07234001a3300c95fd5315d00395bd51157c1e15500395300a94fd4814d00394bd40147b4a14500394300193f00193d00193b001937c1b13500193300292f00292d00292b002927b0812500292300c85fd4f05d00485bd4d0578c105500485300a84fd3a04d00484bd3204770a04500484300183f00183d00183b0018378be03500183300282f00282d00282b0028276c802500282300381f00481b44b017003813000c5d000c59000c55000c5100ab5e001b5d002a5d002a59002a55002a5100195d00195900395500195100094a00094600193d00393500292a002926d4b05d0048598bd05500485100084d9d404500183d8bb03500282d6bc025d0623400cc5e002c52000b5e000b5d00ab4e001b49001b42001b41001b40000a4d000a45001a3d001a3a001a36002a35d0523400a94600394500193d00393500292a002926d4905d8bc05500a84dd4604500183d8ba03500282d6bb025001b40d042348b9034000c5d000c59000c55000c51d4735d001b598bd355001b51000b4dd46345002a5d002a59002a55002a51002a3ad0323600395d00395900395500395100094a00094600292a00292600a85e00485d00483a8b803600381a003816000c5f000c5d000c5b000c59000c57000c55000c53000c5100ab5f00ab5d001b5b001b5900ab57d4a355001b53001b51000b4f000b4d000b4b000b47d48345000b43000a5f000a5d002a5b002a59000a57000a55000a53000a51000a4f000a4b000a47000a43001a3f002a3b002a3a002a37d02236001a3300395700a95600395500094f00094b00094a00094700094600094300193f00393b00393700193300092f00292b00292a00292700292600292300a85f00a85d00485b00485900a857d4505500485300485100084f00084d00084b0008479d204500084300183f00483b8b703700183300282f00282d00282b0028276b702500282300381f00381b003817003813001c6c003c68001c64001c60005c58000c50001b68d22364d41354000a5000da4c001a40d01234001d6c003d68001d64001d60d2235c001b50000a40b4f16c003960c1a134001b4c00da3c005d68001d60001c60d4135c001b5000ab4c001b40002a6000da5cd0023400a94c003940c19134003d6c004d68003d64003d60005c6c000c6000da6c002a60000a400048587030549d10446b6024 17 131071 7 127 11 2047 24 16777215
def cc_15_107 : Nat → List (Nat × Nat) := unpackCursorV4 0x29b013e9e9f404be7a08aefd8d7b86b66edb300ca9e65402ee7920ae898d42451f834c176608028cf14600853c1757084682e280a1a000a 0xc5d000c59000c55000c51001b5d001b59001b55001b51002a5d002a59002a55002a51000a4a000a46001a3a001a3600c95e00395d00292a002926d7805d00485946205500485100084d9f304500183d8d703500381d461015000c5d000c59000c55000c51001b5d001b59001b55001b51002a5d002a59002a55002a51000a4a000a46001a3a001a36d7615d00395946215500395100094dcb914500193dc3413500c85e00485d00282a00282600481a460016000c5f000c5d000c5b000c59000c57000c55000c53000c51000b5f000b5d001b5b001b59000b57000b55000b53000b51000b4f000b4b000b47000b43002a5700ca56002a55000a4f000a4b000a4a000a47000a46000a43000a3f001a3b001a3a001a37001a36001a3300c95f00c95d00395b00395900c957d7715500395300395100094f00094d00094b000947cb814500094300193f00193d00193b001937c3313500193300292f00292b00292700292300c85f00c85d00485b00485900c857d7505500485300485100084f00084d00084b0008479f204500084300183f00183d00183b0018378d603500183300282f00282b00282700282300381f00481b45f017003813002d6c003d68002d64002d6000bc6c000c6000ab6c001b60000b40003958c3f154cb7144c32134002d6c004d68002d64002d6000bc6c000c6000ab6c001b60000b400048588e10549f10448d5034002d6e002d6d002d6c00bc6e000c6d00bc6c001c5e000c5d00ab6e001b6d00ab6c000b5e000b5d000b4e001b49000b42000b41000b4000ca6e002a6d00ca5e002a5d00ca5c002a59002a52002a51002a50000a4d001a45001a3d000a35d7316d003969b6516500396100c95d003959d6a15500395100094dcb614500193dc3113500292db64125d7206d00486972506500486100c85d004859d6105500485100084d9f004500183d8d403500282d724025000c5d000c59000c55000c51001b5d001b59001b55001b5100ca5e002a5d00295d00295900395500295100094a00094600193a00193600292d003925d7005d00485972305500485100084d9ef04500183d8d303500282d722025000c5d000c59000c55000c51001b5d001b59001b55001b51d6e25d002a59723255002a51000a4dd54245001a3dd1623500395d00395900395500395100094a00094600193a00193600c85e00485d00482a72102600381a003816000c5f000c5d000c5b000c59000c57000c55000c53000c51000b5f000b5d001b5b001b59000b57000b55000b53000b51000b4f000b4b000b47000b4300ca5f00ca5d002a5b002a5900ca57d6f255002a53002a51000a4f000a4d000a4b000a47d53245000a43001a3f001a3d001a3b001a37d15235001a3300395700c95600395500094f00094b00094a00094700094600094300093f00193b00193a00193700193600193300292f00392b00392700292300c85f00c85d00485b00485900c857d6d05500485300485100084f00084d00084b0008479ee04500084300183f00183d00183b0018378d203500183300282f00482b72002700282300381f00381b003817003813002d6c003d68002d64002d6000ec5c000c5000db5c001b50000b40002a68d21264d52244d14234002d6c003d68002d64002d60000b40d2125c002a50c3f16c003960b63124003d6c004d68003d64003d6000ec6c000c6000db6c001b60000b400048588da0549ed0448d1034003d6e003d6d003d6c00ec6e000c6d00ec6c001c5e000c5d00db6e001b6d00db6c000b5e000b5d000b4e001b49000b42000b41000b40d6b26d002a69b65265002a6100ca5d002a59d6a255002a51000a4dd51245001a3dd1323500c96e00396d00c95e00395d00c95c00395900395200395100395000094d00194500193d00093500392ab62126d6906d00486945406500486100c85d004859d5f05500485100084d9ec04500183d8d003500381d453015000c5d000c59000c55000c51001b5d001b59001b55001b5100ca5e002a5dd6715d003959b6115500395100094dcb514500193dc3013500292db6012500285d00285900485500285100084a00084600183a00183600282d004825000c5d000c59000c55000c51001b5d001b59001b55001b51d6525d002a59b61255002a51000a4dd50245001a3dd1223500c95e00395d00392ab5f12600385d00385900485500385100084a00084600183a00183600381d004815000c5f000c5d000c5b000c59000c57000c55000c53000c51000b5f000b5d001b5b001b59000b57000b55000b53000b51000b4f000b4b000b47000b4300ca5f00ca5d002a5b002a5900ca57d66255002a53002a51000a4f000a4d000a4b000a47d4f245000a43001a3f001a3d001a3b001a37d11235001a3300c95f00c95d00395b00395900c957d6415500395300395100094f00094d00094b000947cb414500094300193f00193d00193b001937c2f13500193300292f00392bb5e12700292300485700c85600485500084f00084b00084a00084700084600084300083f00183b00183a00183700183600183300282f00482b00482700282300381f00481b004817003813002d6c004d68002d64002d60009c5c000c50007b5c001b50000b40002a68d1a264d4e244d10234002d6c004d68002d64002d60000b40d1a25c002a508e106c00486071f024003d6c004d68003d64003d60009c5c000c50007b5c001b50000b40003968c37164cb3144c2e134003d6c004d68003d64003d60000b40c3715c0039508da06c004860452014 17 131071 7 127 11 2047 24 16777215
def cur_15 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_15_107 (Nat.sub p 3424)) (cc_15_106 (Nat.sub p 3392)) (Nat.blt p 3424)) (cc_15_105 (Nat.sub p 3360)) (Nat.blt p 3392)) (cc_15_104 (Nat.sub p 3328)) (Nat.blt p 3360)) (cc_15_103 (Nat.sub p 3296)) (Nat.blt p 3328)) (cc_15_102 (Nat.sub p 3264)) (Nat.blt p 3296)) (cc_15_101 (Nat.sub p 3232)) (Nat.blt p 3264)) (cc_15_100 (Nat.sub p 3200)) (Nat.blt p 3232)) (cc_15_99 (Nat.sub p 3168)) (Nat.blt p 3200)) (cc_15_98 (Nat.sub p 3136)) (Nat.blt p 3168)) (cc_15_97 (Nat.sub p 3104)) (Nat.blt p 3136)) (cc_15_96 (Nat.sub p 3072)) (Nat.blt p 3104)) (cc_15_95 (Nat.sub p 3040)) (Nat.blt p 3072)) (cc_15_94 (Nat.sub p 3008)) (Nat.blt p 3040)) (cc_15_93 (Nat.sub p 2976)) (Nat.blt p 3008)) (cc_15_92 (Nat.sub p 2944)) (Nat.blt p 2976)) (cc_15_91 (Nat.sub p 2912)) (Nat.blt p 2944)) (cc_15_90 (Nat.sub p 2880)) (Nat.blt p 2912)) (cc_15_89 (Nat.sub p 2848)) (Nat.blt p 2880)) (cc_15_88 (Nat.sub p 2816)) (Nat.blt p 2848)) (cc_15_87 (Nat.sub p 2784)) (Nat.blt p 2816)) (cc_15_86 (Nat.sub p 2752)) (Nat.blt p 2784)) (cc_15_85 (Nat.sub p 2720)) (Nat.blt p 2752)) (cc_15_84 (Nat.sub p 2688)) (Nat.blt p 2720)) (cc_15_83 (Nat.sub p 2656)) (Nat.blt p 2688)) (cc_15_82 (Nat.sub p 2624)) (Nat.blt p 2656)) (cc_15_81 (Nat.sub p 2592)) (Nat.blt p 2624)) (cc_15_80 (Nat.sub p 2560)) (Nat.blt p 2592)) (cc_15_79 (Nat.sub p 2528)) (Nat.blt p 2560)) (cc_15_78 (Nat.sub p 2496)) (Nat.blt p 2528)) (cc_15_77 (Nat.sub p 2464)) (Nat.blt p 2496)) (cc_15_76 (Nat.sub p 2432)) (Nat.blt p 2464)) (cc_15_75 (Nat.sub p 2400)) (Nat.blt p 2432)) (cc_15_74 (Nat.sub p 2368)) (Nat.blt p 2400)) (cc_15_73 (Nat.sub p 2336)) (Nat.blt p 2368)) (cc_15_72 (Nat.sub p 2304)) (Nat.blt p 2336)) (cc_15_71 (Nat.sub p 2272)) (Nat.blt p 2304)) (cc_15_70 (Nat.sub p 2240)) (Nat.blt p 2272)) (cc_15_69 (Nat.sub p 2208)) (Nat.blt p 2240)) (cc_15_68 (Nat.sub p 2176)) (Nat.blt p 2208)) (cc_15_67 (Nat.sub p 2144)) (Nat.blt p 2176)) (cc_15_66 (Nat.sub p 2112)) (Nat.blt p 2144)) (cc_15_65 (Nat.sub p 2080)) (Nat.blt p 2112)) (cc_15_64 (Nat.sub p 2048)) (Nat.blt p 2080)) (cc_15_63 (Nat.sub p 2016)) (Nat.blt p 2048)) (cc_15_62 (Nat.sub p 1984)) (Nat.blt p 2016)) (cc_15_61 (Nat.sub p 1952)) (Nat.blt p 1984)) (cc_15_60 (Nat.sub p 1920)) (Nat.blt p 1952)) (cc_15_59 (Nat.sub p 1888)) (Nat.blt p 1920)) (cc_15_58 (Nat.sub p 1856)) (Nat.blt p 1888)) (cc_15_57 (Nat.sub p 1824)) (Nat.blt p 1856)) (cc_15_56 (Nat.sub p 1792)) (Nat.blt p 1824)) (cc_15_55 (Nat.sub p 1760)) (Nat.blt p 1792)) (cc_15_54 (Nat.sub p 1728)) (Nat.blt p 1760)) (cc_15_53 (Nat.sub p 1696)) (Nat.blt p 1728)) (cc_15_52 (Nat.sub p 1664)) (Nat.blt p 1696)) (cc_15_51 (Nat.sub p 1632)) (Nat.blt p 1664)) (cc_15_50 (Nat.sub p 1600)) (Nat.blt p 1632)) (cc_15_49 (Nat.sub p 1568)) (Nat.blt p 1600)) (cc_15_48 (Nat.sub p 1536)) (Nat.blt p 1568)) (cc_15_47 (Nat.sub p 1504)) (Nat.blt p 1536)) (cc_15_46 (Nat.sub p 1472)) (Nat.blt p 1504)) (cc_15_45 (Nat.sub p 1440)) (Nat.blt p 1472)) (cc_15_44 (Nat.sub p 1408)) (Nat.blt p 1440)) (cc_15_43 (Nat.sub p 1376)) (Nat.blt p 1408)) (cc_15_42 (Nat.sub p 1344)) (Nat.blt p 1376)) (cc_15_41 (Nat.sub p 1312)) (Nat.blt p 1344)) (cc_15_40 (Nat.sub p 1280)) (Nat.blt p 1312)) (cc_15_39 (Nat.sub p 1248)) (Nat.blt p 1280)) (cc_15_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_15_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_15_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_15_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_15_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_15_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_15_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_15_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_15_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_15_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_15_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_15_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_15_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_15_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_15_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_15_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_15_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_15_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_15_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_15_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_15_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_15_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_15_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_15_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_15_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_15_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_15_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_15_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_15_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_15_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_15_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_15_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_15_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_15_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_15_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_15_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_15_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_15_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_15_0 p) (Nat.blt p 32)
def f_15 : Nat → Nat × Nat := unpackForestF 0x6bc05dd752abaec5775d42aeaf25dd722dbae41b75792beb805dd6d4abadc9775b42aeaf15dd694dbad29575a436eaf157d672bbac89575952eeb2155d5e0bbabe9b757d2aeaf96dd5f2ababc15c005a3eae04dd5928bab453756422e97b5dd562dbaac1b74bdabeaa055d4d2bbaa49b3534abea8155d4d0bba9c9b35342be97b45d4b0bba8ad575242eea2b45d466bba8cd175142ae9795dd3f6dba7ed57505ae69fb45d3f0dba5e55f4f4aee9bb55d3b2bba6ed174e1aee9c345d372aba5e1774c1b6e98355d336b9a60d174c0b6e98155d2f0ae00291f4b41ee95135d2b27ba540d730e2d69396dd270db98715f460afe92055d182bba40db34813669006cd182afa3017f474aae8c05dd196d9a329b3464b668c057cc38ada2c15743caee8a26cd0f2afa2455743c2ee8826cd0f0af986d5b43422e8414dd0828fa1451742026e84047cf7489a0c13740d22682244d030ab9ee57740136680244cf72af9fc5373ed2267e244cfb2ab9ee1773e13667c244cf70af98695b3d42ee74456cf30bb9d0d5b3c426e77244cef4899dc1773a12b674c5ace96ad9d49133a52b674045cc329b9bd5ab3962c66f466ce38b19bcd9b3822c670254cde4cd9bc17730ca3e6e15dccf8ad9b457733dab66c14dcd54899ac913354aee67a56cd08b59a0d5b34522668256ccf28b986137312b5666458cc48cd995163311b3663c58cc74a998899b310aee62145cc308e0028df30426e5f245cbf49b97c117135aee5da6dcbb0db89ad5f2e42ae5925dcb72d996495f2d52ae5905dcb32d996415f135a2e5805dcaa6ab95c1772a9a2e55b55cab69b9541171352ee5236dca46ab94cd73291a2e5206dc4d4af944117259aee5016cc966af93c117259a6e4e26cc9668f932d57265a6e4b05dc972d992c15f13522e49b54c934a98dd1b7241aa648134c6e8d59191b3230b664606cc6e8cd910db32213664406cc6e8cb8dd157210af64205dc6e8a98dcd9b2042ee37354c7e4a98fc9131b93363da46c7b0bb8dc9531ddaa63ba54c772a98dc51b1be32637c54c6f6a98de9531c122638144c6f2898dc1371351be3625dc576ab8d497715da2e33b5dc6768b8ae957191aee32345c5748b8b11931622a62c364c586a98bc9131613262e244c584a98b2913164a262c04cc5746f89a177139b6e27355c536b989cd1713936e27255c4f4b989c9171342b800947c4b07b8908d71251ee24035b718b588a9b711436db8c57c364bf8841570d92ee1f36cc3e2d987c1b30d92be1b05fc3b4ab86c1770ddb661ba6cc372d986c15edc62b61a055c2d4bb8645b30b52be18255c2d0bb85c5b30b42bdb8b56c2a6a985455304636e13b54c274698231ab08e36611a6cc230d982319b0462ae0fa5ec1f0bb823153045b360e05dc116a983295306522608966c128c9825153049b2609354c1348982459304436db8a57c0f0bb81315b0342ee04b56c0a8ad814d6b0241adb8a4dbfbad5808db3010b660206cbfbacd805162fee33600458bfb6cd7fad52ff52a5fda66bfb0bb6e291efe41adee45abf72d97b915efd0af5fa05dbdc8ad7e40d6f71ad5f826cbdc6af7da97afb42edee356be548b7d4136f95225f2956be64897cc552f942edee256bdf8ad7bed6af7dab5f0244bdf4ad7b8136f74ae5ee047b7146b7b4116f54a6dea947bd728b7aa136f5423dd2244bd309b7a0952f452a5e8045ba42bb79a9b2f35225d2157bc94ad794952f242edd2145bc709b788d12f15a25e2025ba427b781162f012a5e0154ba426f76cd16ef426ddb344bb62ad774136ed8a25dbb44bb728976c0f6e9092dda14dba8489764912ea0aadd4145baf6897504f6ea5a25d4954ba92897540d2ea41e5d4125ba40bb74a9b2e95225d2057b712ad744976dfe2b5d025db7f6ad737152e6daa5ce244b9b0d96fe95ee562d5cac56b956ad72c912e552b5bfa45b8e8b571d15ae39ab5c7a44b8f0b971c95adfd1adc614db80489714952e00aedc405cb8028b70a912e14a25c0135b81689704132e04a25c0125b7f2ad6e2136dcab55be458b728cd6f5162dc9b35b925db7248b6ec932dc91adb9c58b734a96e459adc423800937b6e4c96dc592d79b6db5264b6a4a96d4912d79b55b346cb666d96cc1b2d79b35af266b632a96bc59ad7db25afa64b5f2c96bc1b67f62bdae04db5948d6b492ad6412cfeb5ab558db6ab156d5436cfeb57b426bf6a4116d09aeda726cb4e2d969c1b2d09abda5b4eb4b0bb684d16d082fda3b55b4768b684176d0db65a1a6cb432d968415e7f5ab5a005db3d4ad67c96acf412cfeb4ab32ad56709b2ce0b659c06cb32acd66519acd22c59a354b326cd6641767f5a3d88c5bb2f06b62316aca9b659526cb2a2d96541b2c462bd8ec5eb1d6bd63a97ac74af58e85eb1d0bb63a172c7a2e58f35cb1e4b963c572c7429588c56b1a693634176c45ab58884fb168ad62cd5ac4426d89568b124b9624572c4423cfeb46b0f08b5ead76c34b657ab57b092ad614552c242ed7ab45b0704b5ea8eac122c582354af546f5fcd26c0426d7f244aff4895fc0f6bd51b57c355af868b5f08eabe52257c236af50bb5ec5b2bd42bcfea56af306b5ad16abc4b656b457aee2bd5dc176b5a2b575156aeb2a95d4176b59ab574025ad64b55cadb2b95aa56b257adf4bd5c4136b7d22570244adf0bb5ac95ab662b56cb56ad94b55b4912b652b56b04dad72b95ac11e7f52356a045a926bb5a45b2a49abd67156acf2a959c176a49a2d66015a92475593162b25aa549237ac369358c136b0d22562244ac307b5248dab041ad58a4dab148f57c0d6ac51ed58a37abb02b5624aaac493d5c02dab124d566916acd1ed5992aab324d562136ac423d49144aa768b55c136a9da2553a56aab09b54e912aa1a2554244aa707b5244daa59aad4b345a96475544912a591b54ea4da9d46b53a4aaa749354b144a9768952e952a5d2254c134a9707952c4daa482ed4996ca9328952415e7f4ab548035a458b551c5b29162bd4595ea8b0bb48b15aa1cab544154a870bb48ad5aa140ad22a5aa826d9504d529152bd3e25ea7f09b4f89129f52253e05da454ad4e2d169e426d38b44a714ad4ec1369c522539344a724a94e49129c42ed22956a6f04b4b4d2a969a3d3604da5a68d4d40969692552d247a6709b4b491a9940ad2d14aa5a28f4c4136968a352e346a5c4954b891a970a552e146a5a07b4b40de9149a524c56a496ad49296a95522524a56a506894a09129449a52805ca492ad494d2a929a3525246a4a29549451a9249a52284da462b948c4d291423cfe946a430d941f15e901aed20345a0f6ad47916a8f22b51e356a0f68d46cd768e42e51b345a3748946c8da83d2b517c5aa2f8ad4641728bdab518244a2f4ad41e91a885aed1605ca2168b4549128851b51324da2647b44c49a884a2511344a230994449128849b507956a108b542115a8742e508356a1b48942095a85da250c04ca1748942055a845a5508b46a1149542291a844a3508134a0f28d3fa0f67fa354ff45aa0b6b13fcd9a825a44ff356a076b13fc99a815a44ff256a026b14045527f8b34ffb489ff2893fc55a7f41b8009279fb29b3f09167e526cfc1458f06bb3ea9b67d4b6c783579f32ab3d89767c4364f62579ef4ab3d85767b4364f61578f068b3d4576791aacf415d9e468b3cad56795a6cf21458f04bb3bcdb6779aacf035c9de68b3bc5b63c12bcee1459d06bb3b41b2741abcec1459d069b3ac9b2741a3ce9b559d369b3a0576744364e81578f048b39ad527352a4d446d9ca6a93940d26a2354e346c9c62d938c1b26a2334e136c9c24d93845b26a232cd44559be2bb37c17a6a22a4d43669bb2bb350d526e12a4dc2449a84cd36a91a6d4aecd42549ad8c935b1526b5aa4d6a549ae48935c5126b4224d414d9a96a93529526a4aa4d40468f046f34c976645aacd225d99168b342d76685a2cc8a5599e6bb33cd1664522cc94649928a9324d92649aa4cc2449924c932c9126492a4c9a549932a93245326451bc7815d9886db310d56635ae4c43459884db3109566252e4c42458f02af30c9165d1aecc206c9746af3049165d1a6cc016c97468f2fad765f5a2cba25d97b0d92e895e5e1aecbc34597449b2ec5b25d123cba2378f028b2e2d525c4aa49d46d96e6a92dc0d24ea354b546c96a4d92d41b24ea334b336c9664d92cc5b24ea32c9d4559624bb2c417a4ea2a49d36695f4bb274d52562324ac4549586c92b0d525652a4ac15493a4db27495653e2a4a7b6494f6a92a4d5253d364a834494f06927493652e2a4a5b5494b4a92748d65212a4a424493a2cd27e91a4fcaeca224493f29b2825325041249f93d93f24b2745524edaa49da5493b0a927411a3c09bc9b3549364a926c5523c636c78c559324a92645523c5b6c97a5492f0491e2daa4ae36495b6c92b0d91e2d9a49e36493a6c9272d91e2d963c5aac9135d92269b24417a3c5aa48ec6c91d4c923a95247412478b4a9198d1233152465aa478b468f14cd220d76454a248834d9126992240924411d4882368f14a9219152431aa4862548f148d212552424a24789668ff6bb20c5123fda6c81b4c9030291fe8ea3fd1b47f9468ff26d1e25523da2a47b3548f64a91ec5523dda247ba448f72891ec4d23c4a34792548f22a91e41523c41b47812700108f1dc4f63ad1ac7623d8eb26ae6316a3a136c7416d7318af1b297e394aac6ca5d8e16d91c25b23843646ca578d92bf1bc956364aec6d36c8da4d91b41b2364abb98c568d72ab1a0976354364682578d34ab1a0576344364681577316ad19ad523342a45a46d8ca6a91948d22d23546346c8c64d918c5b22d23345a4558c24bd1845762d22a45a3668bf2bb168d522e23245c4548b86c9170d522e52245c0648b42db16a9522d52245a0667314af1645762b22b45815d8ac6ad15b15a2b5ad45613573149b13d5aa29db645396c8a70d913d59a2962c44f4668a38b113cd9a281aa45025489e4cd13c575cc523c4e13587f8b51341b21fe2bc4b95d8970bd0ff15a2549ac3fb5a8934d90fed5e2412f44815d87f6ad110916234a6c4424488a489114152220aec4405687f4ad10515a209ad44135688348910495a1fca6c4005c87f28ee628d61f1aa43e0548568db0f2d521e49a42b46a8758d90ea9b21d4b642b4668568ab0e29761c4af42b4548566cd0dc976159aa433c648678a90ced9219daa4342548670a90ac9b61592ac2f45485e6c90bcd52185aa42f26c85f6890bc4d215926c2d45485a6a90b49521591ac2ba548574890ac199cc4abc2a25d83f8ad0a49760fdab426c5484d6a909cd12134b641fa578468b508d15a119ab423a448472b908c95a0fd22c2045a8408ad080d5a1052242025683f46ae625360bab541d36c83a4d90741b20bab341c45882e8cd06d1620b9b341725d82e48b0649320b91ac17b5482f4a905c599cc4a3c162358028b50541b200a2bc13a5d8270bd00515a0951ac0135a8232d9004d5e0812ec1015e8026ad03b152075aa4012578198b503315a065ab40124d8170b900491e04e2d409c568136ad0048f6044ae40123780348b01c53600d22405a5480b08900657600ca2c0434480327b00a912014ae40192d8030ad004559cc49abff3447fe488ffc511eaeb53fe36c7abaccf57199fdab43fb2547f6488fec091eadb53f946c7f28a8fe4d51eadb33f7a447ef288f56d75fb1223f60247ab6b4fd15a1fa1ae3f405c7ab6acfc95a1f912e3f215c7ab6aaf56d15f762d3eec567dd6b4fbad59f74273d5b447d88a8fb0d51f65223ec2347ab4ccf56959f322d3e64567d3268f98d69f31ab3e7b587cf048f98969f35223e62567ab488f85151f09aa3e42447c2468f8c491f08aa3e1b447c3488f844d1eacb33df9447bf268f56559ec22d3d84567bb268f60d69ec1ab3dbb587b7028f60969ed5223d82567b2688f64911ec0ab3d81367ab288f58911eb0a23d60447ab06ce6249dea422bd214d7a428ef4c515e9026bd2047732488f44135e7d2a3d025479f08ae64575e71363ce2447322aef30959e652a3cc05d73228af2c135e4da23ca34479304ae644f5e3e2c3c7a5478f2a8e644dde15a2bc604d785688f0a559e2426bc2944786688f0c511e141eb9912578329aeee951ddcaabc024477728aefcd51ddc9ebbc3547782a8ef0511de4223bc03c77724ae64175dd1363ba2447320aeed6959dc5223b595d76b29aeda571db4123b593d76b24ae64115da4a6baeb447676a8eba575d942e3ae945761688ec4131d84a23ae93575e488ebc511d7492b9903d7598b0eb2951d642a39903774468aeac535d11a23a9b54753088e88575d10a2ba7a4474f2b8e884f5d35a23a212d7440ace8a135d141eba403c74505ae8c131d140eba204473204ae66d51ccd2a3a0344733468e7c491cccaa39db4473b288e664d1ce09239c0247330a8e68d11cd0a239a044733068e6405dcc42b00083772e4c8e5c191c79b6b9526472a4a8e54911c79b539346c7266d8e4c5b1c79b338f2667216c8e42991c843238f16d71f2a8e3c1991922bb8e14d71948ce34929c6492a3235a7158dae2b155c54b6a323577026bee24515c09aeb8726c70e2d8e1c1b1c09abb85b4e70b2bae04d15c08afb83b5570768ae04575c0db6381a6c7030d8e0455d191ab38015d6fd4acdfc969bf492a3234a6f2ad4df09b1be0b637c06c6f2accde5199bd22c37a3546f26ccde4575191a3b68c5b6ef26ada3169ba9b637526c6ea2d8dd41b1b462bb6ec5e6dd6bcdba979b74af36e95d6dd2b8dc1171b81ae37025c6dd2a4dbc141b742f368c566da692db4575b45ab36894f6d68acdacd59b44a6b695686d24b8da4171b44a3a323466cf28ad6ad75b343635ab576cb0a8d92575b242b35ab456c724ad6a8e9b122c3623546b546ed7cd25b04a6b5f2446bf488d7c4f5ad51b35c3556b868ad708e9ae52235c2366b52bad6c1b1ad4aba322566b326ad2d169ac43634b4576ae2bad5c179a5a2b3560546aa2bad54159a59ab3541256964b4d4adb1a95aa34b25769f4bcd44535a7d2235024469f2bad2c959a662b34cb566994b4d34911a652b34b14d6970b8d2c51d191233493546924a8d241519a236b3445568e4a8d1c1519a1b6b45a5468b248cd0da9a1e36343b6c6872d8cd0d999a1aab4135d68269ad045799a1aa33ec6c67d4c8cfa9519f49233434a6798d0cf31519e5aa3343466684ccce0d759d42233834d672698ce44919c11d3382366684a8cd91519b1aa33625466848ccd25519a4a23340664642aecc8d1199122332044628ad4cc4db18a2b331446665cad0cb89519712232e1246286d4cb11b19622a32c3546286cccaa9119542231435d652488ca44918a1ad32756864e6b8c9c5718a1ab3143456478b4c8f15991dad323b5664729cc50d1190a2a321354643488c848d18a1333142566368b4c6d1598f41a31b35a6366acc72d618e49231b25a637488c6c9598a12231635462c4a8c64d118b11a31812462c2a8c5ad118b4a23161346282ccc525118a49a31405646428ec4c5b18462bb1135d6232b8c44d15845ab30ec5a61d8acc3c571875ab308b466186bac30d158652230c2366114acc2516984a2b309356613488c249598452323213d5f88d4c191b18313630606c5f88ccbf116981eb4303a5c6070b8bf1159815ac2fc366603690bf0d59805ac2fc2665ff690bf09597f12a2fe1545f82ccbf29117e4a22fc15646426eb3f15d7d5232cfb5a5f30d8b3ed5d7bdaeaf7b455ef0bcb3ed597b52b2cfb4a5eb0b8b3ed1d79a2d2f34565e66acbcc13967da32f134a5e268cbc491967d2d2f016c59f4aebb2d75765a2aeca3a5db488bb28d9764af2cfa565d56b4baad597552b2cfa4a5d32b8b3e91d72e2d2e5c565cb6acb96969735222e5a565cb29cb3e919724222dbb5d5b768ab6e8e9715222dba365b728ab7e9356fd1eadf92a5bf24cb6e5116f1ae2de1445b7274b72d116e5222db9365b70acb3e5596d41a2d045a5a08acb40d596812d2d82445a04acb5b1616b49a2d015a5aa688b54911680ab2d01355a2694b44d19689252d12465a2294b445196809a2d004659f28c8c849567422a8735d59b2d8a1cd5d65cab2cc1545970baa1cd156540aa8723a5928b0b24d514391bac634958f09ab18911635222c603d50e46cb140d55e926abd24758706aaf48f55e91bac201557a254af449d60416abd12657c48aaf88f55f0952be12657a09aaf411d438a22b834557709aae0d115c12b2ba04d570488ae2d115c5222b803d50e26cabed5557da2aafa3a56b4a8abe8d959926ab3235566254acc49957caa2b03545604a8ac0911584a22b003c55f26ca1c175570b62ae14450e0aeab4511549aeaa934d5566b8aac0515491d2a92365522acaa44d943822aa2c545456a8a9c9115151a2a61245452a8a92d11525222a2934546248a8c0915142a2870375376baa841714dda2a9fa4d53f47aa6e9114eda229e04c53b488a6e8d94e12229c14453726ca1c0b54cdac2999545330a8a1c09d4c422287b5d50f68aa1e9154b126a9623d50f488a52d714a4a2287a3a526688a4c91143d1b29224450f274a42911484a228793650f0aca2e93545d1ea8e23c517254a2e4994652628b82a51704ca1e111441a2288244510288a224d14441a28802450f06ca1c0551902b2860354658b4a145b11962ba8395e5070ba8cb15940cab2821545030ba8cad594040aa32a5a4fe6d89fcd511952ba7c25e4fb09a9f09113e52227c05d4654ac9dad153d426a76b444ed4ac9e41353b5222773444ee4a89dc9113b42ea329564eb04a9acd29359a3a7404d4d668c9cc0953592526b2474e309a9ac9193840aa6b14a4d628e9bc135358a326c3464d84949b0919360a526c1464d607a9ac0dd1949a266c544cd6a899a951334aa2673444ce48899c5113349a2328574bc8ac978d592f12d2643444bc4ac986d1130d222622344c30b89785592f5a525eb464bd48c97a5292f4a325e14446509a9725712e49a2328474b726894d16929a2b25335a4a66ac9631612c40a25325a4af68894c9592b1a22562444a62ac94c51929d222539444a708894c1591941aa4ac5a4958ac944171255ab24f34449f09893c9112552b24cb4a49968c9329292652324aa3449648892c491254ab23282d4916909225112442223282748f0688cd16919a2b23335648a8b09144d11992d243b444874888cc9591991aa40b4a48168c9029292052323323447f4688cc5691f12223e1244662ac8ead111d52223c1344752488ec0511d42223305646608c8ced2919da3233a4a46748c8dc92119ca523613446728c8d4d2119c2523423446708c8cc0d11940aa3204600104e8c0991180b22300644516da8ba59117432228a6d4592c88b2551164a2228a6a4558d88aadb115536228a664512cc8a41511443300145744d4a889a5511342a21ec6d43d8aa8925911243221ea6d4452c888a5511149a21ea6a4418d8882db11053621ea6643d2cc87c1510f4330013574394888725110e422212d6a4374d884b5990963321a3544256cc8625510c42a212a5d42d2a885a5110b49a212a5a429ad0852d710a52e212a564252ac84c1110942b001347423ad0836d1d08126a1023541b28c838d29071a320e24641b26c00496905a36a0b4554166da82cd540092b9fd35f41348a7f4d7503d3620796c40f0d87f4d5d031a720625d3fa68a7f497d021aaa043453fa4ba808db1010b620206c3fa4ae800d75001a6a0024e3fa48a7f71b0fee2a1fdb543fb4a87f48dc0092b1fc46c3f06ae7ea974fd5229f81563f16b47e2d58fc52b1f81360024947c95a8fadb61f596c3eb0d87c9598f92331f235d3e468a7cb160f95aa1f226600248e76f16cf851a9dbc5a3dc6d87b89b0f70b61ee06c3b78ae79f178f3daf1e7a5e3cf4ba79e970f522e1ea35c3cf4a47a4540f3caf1e81503cf0bc76f158f31a49e625d3b76ac793150f25aa1dba573b749e789158f11ad1e23563b749a7815a0f00ae1e005c3b748e771168ee22b1dc35a3b86ac774910ee12b1dc23e3b746a004918ed5b61d6c573b26ba764d14eb4ab1d745a3ae8ac75cd58eb4a300123a39a8d47511b0ea0b61d406c39a8cc735168e8eb41d195c3a30b8735158e69b31cd35639e6b073c950e69331cdb4839b4887349580091b9ab4573566b672c918d59ad1c8c6c3914d87225b0e44361ab3573838bc706d78e0dae9c1b5c38b8b8706d48e0da29c42503834bc70c940e0caf1c22503830bc6acd58d59a59bfa5a37f4ac6acd28deab41bd25c37a2b86f4170d59a39b345a3668b26cd160dc9ae1b925c3722b86e4170d9a2b1b835c3668a26ccd58db6281b334e36b8a06cc938da6281b314e3678a06cc138d59a31afb5d35f68a6be924d7d1d1b024435f46c6ac958d5e2d1abc563576ac6ae968d65221aba563574726ac9180091b1aa2453126ba6a41b0c49ab9a805434e4ba69c158c49a29a5b5534b68a624974d2436189257347088688d74d11a69a205631248a681150d01aa1a025431246e674974cf5ae19d24533b288674498c489d19bc583376a86244dccada499a14d32b488664950cacae99594532f6886564f4cb1a219614432b24a6244d8c95ae99425c32568a64c910c949b18912a3226b0644950c4893989b5d31368a626924c4d1d18e24431346c62e934c5d1e98b92a31724c626510c51a218a24431326c624498008ab1882352c48b461c1b0b122b985a5d30b0bc589158c242a183a5d3070ac588d58c122a1823542c44ae603158c05ab16224d2ff0b858891cbf41a17b45a2f68ac5ecd68bd9ab17c2442f64ac5ec118b111a97824d2f38b05e08d4bc49a1781262c42b45dadb0bb5aa1621572e14bc5d4534b85221742542e12ba5c2514b95a217093d2e26885c4510b84929621562da8b45b5158b752e16d3562db4885b4558b109516bb482d748858849cb162d162c562c56ac58a968b4522162a562c547259ad10b35221629562c669458cd18b19251632462c629458c518b149a16212600228c4d715cb0523135b5a2bf0d84d6d5caedae95db452bb0bc4d6d58ae52b135b4a2b70b84d6d1caca2d1594562b26ac5641389ada31580442aa6ba554d14aa91d1562442aa46c5541589ad2b1540342a18b4543158a85ab150a5a2a3488542958a8423135a4629a694534d18a762c14d24629b2685345189acad14ba6c2974a84d655ca21ae944345288474524910a211b14415e28c49a5188f4a3095146126288288512d10a252214413626b2ac502d68a05ab14235c2814ac504510a04ab13594a27e4b84fc9109aca393645a26c8ac4d8d589b12d13c24426c4ac4ead109d52213615626c29c4dad289b5a3136a4a26d48c4da5289b4a313613426b28c0044d89a5228df35d2670d837cd5c9942a131a5d2630ac37cd14981aa9303451be4ba4bc1b06f92b92e0442596ba4b2d349642b0df2452558a84aad509552a0df23724f4ba4a4d7093d2292814424f04c37c4e89322c1263541be26e480d24924a69202442474a8480574900a292234424027a482d10904a21201251be26c474d748f52e11d34523b4884740d86f89511bb582374a837c49c8a1ae9143452284924508e88c52211423622c49a4588f48b095116126228288452d108a5221141361be24c44c4d480d26901a4722326a4068f480d1b90fa4d21f46a40653480ca390da4d21b46a4064f480c9b90192721529a42a4f48540b10182a20304e41e13483c1e90782d20f02a40609882d26905a3d20b04c40606880c0b90224d20447a4084a88109310202620302c37c11078da290014d1e36883c69587f4a68f1a441f96a83f29507e5220f195d1e328a3e6d107cd220fa2441f32b83c64f47bda20f7a441ef2883c64947ada20f614c1eb4883c6068791a20f22441e40883ca8d07949a0f20241e302c37c0d8784a20dfb5d1bf68a37e914771268ee23d1bf4883b2d70764a20dfa3a1d66883ac9106fd1b0df9561cf49a39e8f47451e0e792a1cf24c37e51072da20e5a441cb28837e4d871d220e424c1c728837e0e8701220e01441c00883828d07041a0e00241bf06c37c0980082b0de2350f28b43741b03ca2b8dba5d1b70bc1e51586d42a0d9a5d1b30ac1e4d586c22a0d83540f24ae35b1586b5ab07924d1ab0b81e491c6a41a0d145a1a28ac344d68689ab0d22441a24ac3441183c91a8ce24d19f8b03388d46749a0ce0260f22b4332db0665aa07915718d4bc32c534635220ca25418d2ba31a514645a20c693d18e68831c510634928791561868b430d1586252e0c335618748830c1583c8950c1b481834881e449c5c62d0b8c561716ac2e29685f5220b8a561714722f2d105e5220b89561726942e4d185c9250b92461722942e45185c49a07912615168a2dc534545a20a8a5616b29a2a291059daa0b3a541674882a2574544a28b0b441614882c4910584ae0a893d15d6882ba910574a20a89251596882b4530565220a881a1526882a4910548220a9a341532682a40905440b07905614f24a23cd28479a38a614d11e68c2944944792508f24714729a23c918511a20a224411e28e280d28501a30a024611e27a23c4dc4eda509db4613b48c23c4b44789389b13d13625a26c0584782508f04713009a2600d44c01689801d11e08c254d284a9a309524a12a48c2541184780d08f01711f69423ed1847d2508fa4611f29423e5184811a09013411f08c23c0583c81a08e1340f38b41e71583cdab08bc581172681e6968451a208a2440f34ac1e68d4439a508734610e49421c9183cd1a084b441094882144d0424920799560f328c1fed283fda307fa4a0ff48c2049203fca50801340ff28c1e64d03ed1a07e3480fb2681e61683d12207a1240f70281e81103d51a07a0240f30ac1e409800823001c570ef48c006d683b436001b570e96ba1d2d143a42f001b560e74ac006d283942e001b470e08b41c1158381ab07004e00368c1bc110361ae86c3450d84741b49103611b06c0560034ac1ac0d033e2d067c560cf6ac19e96834522067a560cf08c006918321a50643460cb8b01909183249a0640460032b418a9b03152a0019570b66ba16cd142d91d0602440b646c16c5782e92685d23d0ba2541744982d8a205bb440b748816c4d800cab057b5a0af6ac164d702bd2b0581440af0ac0065282b12e05624400328e13516826a2b04d35609a4b414c9102692b051b440a3488134558268a704db4a09b68c13692826d2304d94a09b28c1344d000ca304c1440766ba0ecd141d922849a4d09347a0ec910241ae04814407647411ad102352203b2360762ac10c9342191e84423c08625410c4981d8a20413440824881045101d89b03f24407f4980fc5101d81d03ba440772880ee1101e11a03c0340770480ec0d800c2b03a13404b8b409715812dab037c5806f2680969681b1a203624404b4ac0968d4199a50333460664940cc91812d1a030b440614880c44d01849202595604b28c0aed2815da302ba4a05748c0b492015ca502c13405728c0964d014d1a02a3480532680961681312202612404f0280981101351a02602404b0ac006118011a382413600449400891c1112682223500448c0845180111d00223703d69407ad180f5230022360394740728d80e49b00214a00428e0649340c91a81912a033268064498010a301724a02e48c05c5180109d00213702669404cd180992301314a02726804c5180109b01023a02046c0404e80809b01003600409400811c0592680b2350162540344d00589300b02a01726802c0980102300824a01048c020528040a30080460040740080dc015a5002b4600548c00a5280249a00294600509400c4d0014230020360030480040d80040b80001f 12 11
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 3449 bds_15 (dagTraceF m_15 s_15 9 f_15) (cur_15 0) s_15 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_0 : treeBlockF 0 32 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_1 : treeBlockF 32 64 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_2 : treeBlockF 64 96 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_3 : treeBlockF 96 128 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_4 : treeBlockF 128 160 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_5 : treeBlockF 160 192 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_6 : treeBlockF 192 224 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_7 : treeBlockF 224 256 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_8 : treeBlockF 256 288 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_9 : treeBlockF 288 320 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_10 : treeBlockF 320 352 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_11 : treeBlockF 352 384 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_12 : treeBlockF 384 416 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_13 : treeBlockF 416 448 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_14 : treeBlockF 448 480 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_15 : treeBlockF 480 512 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_16 : treeBlockF 512 544 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_17 : treeBlockF 544 576 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_18 : treeBlockF 576 608 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_19 : treeBlockF 608 640 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_20 : treeBlockF 640 672 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_21 : treeBlockF 672 704 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_22 : treeBlockF 704 736 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_23 : treeBlockF 736 768 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_24 : treeBlockF 768 800 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_25 : treeBlockF 800 832 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_26 : treeBlockF 832 864 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_27 : treeBlockF 864 896 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_28 : treeBlockF 896 928 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_29 : treeBlockF 928 960 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_30 : treeBlockF 960 992 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_31 : treeBlockF 992 1024 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_32 : treeBlockF 1024 1056 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_33 : treeBlockF 1056 1088 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_34 : treeBlockF 1088 1120 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_35 : treeBlockF 1120 1152 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_36 : treeBlockF 1152 1184 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_37 : treeBlockF 1184 1216 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_38 : treeBlockF 1216 1248 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_39 : treeBlockF 1248 1280 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_40 : treeBlockF 1280 1312 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_41 : treeBlockF 1312 1344 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_42 : treeBlockF 1344 1376 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_43 : treeBlockF 1376 1408 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_44 : treeBlockF 1408 1440 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_45 : treeBlockF 1440 1472 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_46 : treeBlockF 1472 1504 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_47 : treeBlockF 1504 1536 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_48 : treeBlockF 1536 1568 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_49 : treeBlockF 1568 1600 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_50 : treeBlockF 1600 1632 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_51 : treeBlockF 1632 1664 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_52 : treeBlockF 1664 1696 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_53 : treeBlockF 1696 1728 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_54 : treeBlockF 1728 1760 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_55 : treeBlockF 1760 1792 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_56 : treeBlockF 1792 1824 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_57 : treeBlockF 1824 1856 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_58 : treeBlockF 1856 1888 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_59 : treeBlockF 1888 1920 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_60 : treeBlockF 1920 1952 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_61 : treeBlockF 1952 1984 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_62 : treeBlockF 1984 2016 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_63 : treeBlockF 2016 2048 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_64 : treeBlockF 2048 2080 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_65 : treeBlockF 2080 2112 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_66 : treeBlockF 2112 2144 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_67 : treeBlockF 2144 2176 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_68 : treeBlockF 2176 2208 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_69 : treeBlockF 2208 2240 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_70 : treeBlockF 2240 2272 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_71 : treeBlockF 2272 2304 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_72 : treeBlockF 2304 2336 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_73 : treeBlockF 2336 2368 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_74 : treeBlockF 2368 2400 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_75 : treeBlockF 2400 2432 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_76 : treeBlockF 2432 2464 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_77 : treeBlockF 2464 2496 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_78 : treeBlockF 2496 2528 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_79 : treeBlockF 2528 2560 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_80 : treeBlockF 2560 2592 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_81 : treeBlockF 2592 2624 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_82 : treeBlockF 2624 2656 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_83 : treeBlockF 2656 2688 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_84 : treeBlockF 2688 2720 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_85 : treeBlockF 2720 2752 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_86 : treeBlockF 2752 2784 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_87 : treeBlockF 2784 2816 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_88 : treeBlockF 2816 2848 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_89 : treeBlockF 2848 2880 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_90 : treeBlockF 2880 2912 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_91 : treeBlockF 2912 2944 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_92 : treeBlockF 2944 2976 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_93 : treeBlockF 2976 3008 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_94 : treeBlockF 3008 3040 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_95 : treeBlockF 3040 3072 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_96 : treeBlockF 3072 3104 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_97 : treeBlockF 3104 3136 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_98 : treeBlockF 3136 3168 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_99 : treeBlockF 3168 3200 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_100 : treeBlockF 3200 3232 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_101 : treeBlockF 3232 3264 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_102 : treeBlockF 3264 3296 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_103 : treeBlockF 3296 3328 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_104 : treeBlockF 3328 3360 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_105 : treeBlockF 3360 3392 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_106 : treeBlockF 3392 3424 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_107 : treeBlockF 3424 3449 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) = true := by decide +kernel
theorem nj_15_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_15_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_15_1 h1 h2)
theorem nj_15_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_1 (fun _ h1 h2 => treeBlockF_at nb_15_2 h1 h2)
theorem nj_15_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_2 (fun _ h1 h2 => treeBlockF_at nb_15_3 h1 h2)
theorem nj_15_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_3 (fun _ h1 h2 => treeBlockF_at nb_15_4 h1 h2)
theorem nj_15_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_4 (fun _ h1 h2 => treeBlockF_at nb_15_5 h1 h2)
theorem nj_15_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_5 (fun _ h1 h2 => treeBlockF_at nb_15_6 h1 h2)
theorem nj_15_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_6 (fun _ h1 h2 => treeBlockF_at nb_15_7 h1 h2)
theorem nj_15_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_7 (fun _ h1 h2 => treeBlockF_at nb_15_8 h1 h2)
theorem nj_15_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_8 (fun _ h1 h2 => treeBlockF_at nb_15_9 h1 h2)
theorem nj_15_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_9 (fun _ h1 h2 => treeBlockF_at nb_15_10 h1 h2)
theorem nj_15_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_10 (fun _ h1 h2 => treeBlockF_at nb_15_11 h1 h2)
theorem nj_15_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_11 (fun _ h1 h2 => treeBlockF_at nb_15_12 h1 h2)
theorem nj_15_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_12 (fun _ h1 h2 => treeBlockF_at nb_15_13 h1 h2)
theorem nj_15_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_13 (fun _ h1 h2 => treeBlockF_at nb_15_14 h1 h2)
theorem nj_15_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_14 (fun _ h1 h2 => treeBlockF_at nb_15_15 h1 h2)
theorem nj_15_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_15 (fun _ h1 h2 => treeBlockF_at nb_15_16 h1 h2)
theorem nj_15_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_16 (fun _ h1 h2 => treeBlockF_at nb_15_17 h1 h2)
theorem nj_15_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_17 (fun _ h1 h2 => treeBlockF_at nb_15_18 h1 h2)
theorem nj_15_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_18 (fun _ h1 h2 => treeBlockF_at nb_15_19 h1 h2)
theorem nj_15_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_19 (fun _ h1 h2 => treeBlockF_at nb_15_20 h1 h2)
theorem nj_15_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_20 (fun _ h1 h2 => treeBlockF_at nb_15_21 h1 h2)
theorem nj_15_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_21 (fun _ h1 h2 => treeBlockF_at nb_15_22 h1 h2)
theorem nj_15_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_22 (fun _ h1 h2 => treeBlockF_at nb_15_23 h1 h2)
theorem nj_15_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_23 (fun _ h1 h2 => treeBlockF_at nb_15_24 h1 h2)
theorem nj_15_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_24 (fun _ h1 h2 => treeBlockF_at nb_15_25 h1 h2)
theorem nj_15_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_25 (fun _ h1 h2 => treeBlockF_at nb_15_26 h1 h2)
theorem nj_15_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_26 (fun _ h1 h2 => treeBlockF_at nb_15_27 h1 h2)
theorem nj_15_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_27 (fun _ h1 h2 => treeBlockF_at nb_15_28 h1 h2)
theorem nj_15_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_28 (fun _ h1 h2 => treeBlockF_at nb_15_29 h1 h2)
theorem nj_15_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_29 (fun _ h1 h2 => treeBlockF_at nb_15_30 h1 h2)
theorem nj_15_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_30 (fun _ h1 h2 => treeBlockF_at nb_15_31 h1 h2)
theorem nj_15_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_31 (fun _ h1 h2 => treeBlockF_at nb_15_32 h1 h2)
theorem nj_15_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_32 (fun _ h1 h2 => treeBlockF_at nb_15_33 h1 h2)
theorem nj_15_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_33 (fun _ h1 h2 => treeBlockF_at nb_15_34 h1 h2)
theorem nj_15_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_34 (fun _ h1 h2 => treeBlockF_at nb_15_35 h1 h2)
theorem nj_15_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_35 (fun _ h1 h2 => treeBlockF_at nb_15_36 h1 h2)
theorem nj_15_37 : ∀ i, 0 ≤ i → i < 1216 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_36 (fun _ h1 h2 => treeBlockF_at nb_15_37 h1 h2)
theorem nj_15_38 : ∀ i, 0 ≤ i → i < 1248 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_37 (fun _ h1 h2 => treeBlockF_at nb_15_38 h1 h2)
theorem nj_15_39 : ∀ i, 0 ≤ i → i < 1280 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_38 (fun _ h1 h2 => treeBlockF_at nb_15_39 h1 h2)
theorem nj_15_40 : ∀ i, 0 ≤ i → i < 1312 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_39 (fun _ h1 h2 => treeBlockF_at nb_15_40 h1 h2)
theorem nj_15_41 : ∀ i, 0 ≤ i → i < 1344 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_40 (fun _ h1 h2 => treeBlockF_at nb_15_41 h1 h2)
theorem nj_15_42 : ∀ i, 0 ≤ i → i < 1376 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_41 (fun _ h1 h2 => treeBlockF_at nb_15_42 h1 h2)
theorem nj_15_43 : ∀ i, 0 ≤ i → i < 1408 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_42 (fun _ h1 h2 => treeBlockF_at nb_15_43 h1 h2)
theorem nj_15_44 : ∀ i, 0 ≤ i → i < 1440 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_43 (fun _ h1 h2 => treeBlockF_at nb_15_44 h1 h2)
theorem nj_15_45 : ∀ i, 0 ≤ i → i < 1472 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_44 (fun _ h1 h2 => treeBlockF_at nb_15_45 h1 h2)
theorem nj_15_46 : ∀ i, 0 ≤ i → i < 1504 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_45 (fun _ h1 h2 => treeBlockF_at nb_15_46 h1 h2)
theorem nj_15_47 : ∀ i, 0 ≤ i → i < 1536 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_46 (fun _ h1 h2 => treeBlockF_at nb_15_47 h1 h2)
theorem nj_15_48 : ∀ i, 0 ≤ i → i < 1568 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_47 (fun _ h1 h2 => treeBlockF_at nb_15_48 h1 h2)
theorem nj_15_49 : ∀ i, 0 ≤ i → i < 1600 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_48 (fun _ h1 h2 => treeBlockF_at nb_15_49 h1 h2)
theorem nj_15_50 : ∀ i, 0 ≤ i → i < 1632 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_49 (fun _ h1 h2 => treeBlockF_at nb_15_50 h1 h2)
theorem nj_15_51 : ∀ i, 0 ≤ i → i < 1664 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_50 (fun _ h1 h2 => treeBlockF_at nb_15_51 h1 h2)
theorem nj_15_52 : ∀ i, 0 ≤ i → i < 1696 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_51 (fun _ h1 h2 => treeBlockF_at nb_15_52 h1 h2)
theorem nj_15_53 : ∀ i, 0 ≤ i → i < 1728 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_52 (fun _ h1 h2 => treeBlockF_at nb_15_53 h1 h2)
theorem nj_15_54 : ∀ i, 0 ≤ i → i < 1760 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_53 (fun _ h1 h2 => treeBlockF_at nb_15_54 h1 h2)
theorem nj_15_55 : ∀ i, 0 ≤ i → i < 1792 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_54 (fun _ h1 h2 => treeBlockF_at nb_15_55 h1 h2)
theorem nj_15_56 : ∀ i, 0 ≤ i → i < 1824 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_55 (fun _ h1 h2 => treeBlockF_at nb_15_56 h1 h2)
theorem nj_15_57 : ∀ i, 0 ≤ i → i < 1856 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_56 (fun _ h1 h2 => treeBlockF_at nb_15_57 h1 h2)
theorem nj_15_58 : ∀ i, 0 ≤ i → i < 1888 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_57 (fun _ h1 h2 => treeBlockF_at nb_15_58 h1 h2)
theorem nj_15_59 : ∀ i, 0 ≤ i → i < 1920 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_58 (fun _ h1 h2 => treeBlockF_at nb_15_59 h1 h2)
theorem nj_15_60 : ∀ i, 0 ≤ i → i < 1952 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_59 (fun _ h1 h2 => treeBlockF_at nb_15_60 h1 h2)
theorem nj_15_61 : ∀ i, 0 ≤ i → i < 1984 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_60 (fun _ h1 h2 => treeBlockF_at nb_15_61 h1 h2)
theorem nj_15_62 : ∀ i, 0 ≤ i → i < 2016 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_61 (fun _ h1 h2 => treeBlockF_at nb_15_62 h1 h2)
theorem nj_15_63 : ∀ i, 0 ≤ i → i < 2048 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_62 (fun _ h1 h2 => treeBlockF_at nb_15_63 h1 h2)
theorem nj_15_64 : ∀ i, 0 ≤ i → i < 2080 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_63 (fun _ h1 h2 => treeBlockF_at nb_15_64 h1 h2)
theorem nj_15_65 : ∀ i, 0 ≤ i → i < 2112 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_64 (fun _ h1 h2 => treeBlockF_at nb_15_65 h1 h2)
theorem nj_15_66 : ∀ i, 0 ≤ i → i < 2144 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_65 (fun _ h1 h2 => treeBlockF_at nb_15_66 h1 h2)
theorem nj_15_67 : ∀ i, 0 ≤ i → i < 2176 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_66 (fun _ h1 h2 => treeBlockF_at nb_15_67 h1 h2)
theorem nj_15_68 : ∀ i, 0 ≤ i → i < 2208 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_67 (fun _ h1 h2 => treeBlockF_at nb_15_68 h1 h2)
theorem nj_15_69 : ∀ i, 0 ≤ i → i < 2240 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_68 (fun _ h1 h2 => treeBlockF_at nb_15_69 h1 h2)
theorem nj_15_70 : ∀ i, 0 ≤ i → i < 2272 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_69 (fun _ h1 h2 => treeBlockF_at nb_15_70 h1 h2)
theorem nj_15_71 : ∀ i, 0 ≤ i → i < 2304 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_70 (fun _ h1 h2 => treeBlockF_at nb_15_71 h1 h2)
theorem nj_15_72 : ∀ i, 0 ≤ i → i < 2336 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_71 (fun _ h1 h2 => treeBlockF_at nb_15_72 h1 h2)
theorem nj_15_73 : ∀ i, 0 ≤ i → i < 2368 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_72 (fun _ h1 h2 => treeBlockF_at nb_15_73 h1 h2)
theorem nj_15_74 : ∀ i, 0 ≤ i → i < 2400 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_73 (fun _ h1 h2 => treeBlockF_at nb_15_74 h1 h2)
theorem nj_15_75 : ∀ i, 0 ≤ i → i < 2432 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_74 (fun _ h1 h2 => treeBlockF_at nb_15_75 h1 h2)
theorem nj_15_76 : ∀ i, 0 ≤ i → i < 2464 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_75 (fun _ h1 h2 => treeBlockF_at nb_15_76 h1 h2)
theorem nj_15_77 : ∀ i, 0 ≤ i → i < 2496 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_76 (fun _ h1 h2 => treeBlockF_at nb_15_77 h1 h2)
theorem nj_15_78 : ∀ i, 0 ≤ i → i < 2528 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_77 (fun _ h1 h2 => treeBlockF_at nb_15_78 h1 h2)
theorem nj_15_79 : ∀ i, 0 ≤ i → i < 2560 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_78 (fun _ h1 h2 => treeBlockF_at nb_15_79 h1 h2)
theorem nj_15_80 : ∀ i, 0 ≤ i → i < 2592 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_79 (fun _ h1 h2 => treeBlockF_at nb_15_80 h1 h2)
theorem nj_15_81 : ∀ i, 0 ≤ i → i < 2624 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_80 (fun _ h1 h2 => treeBlockF_at nb_15_81 h1 h2)
theorem nj_15_82 : ∀ i, 0 ≤ i → i < 2656 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_81 (fun _ h1 h2 => treeBlockF_at nb_15_82 h1 h2)
theorem nj_15_83 : ∀ i, 0 ≤ i → i < 2688 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_82 (fun _ h1 h2 => treeBlockF_at nb_15_83 h1 h2)
theorem nj_15_84 : ∀ i, 0 ≤ i → i < 2720 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_83 (fun _ h1 h2 => treeBlockF_at nb_15_84 h1 h2)
theorem nj_15_85 : ∀ i, 0 ≤ i → i < 2752 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_84 (fun _ h1 h2 => treeBlockF_at nb_15_85 h1 h2)
theorem nj_15_86 : ∀ i, 0 ≤ i → i < 2784 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_85 (fun _ h1 h2 => treeBlockF_at nb_15_86 h1 h2)
theorem nj_15_87 : ∀ i, 0 ≤ i → i < 2816 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_86 (fun _ h1 h2 => treeBlockF_at nb_15_87 h1 h2)
theorem nj_15_88 : ∀ i, 0 ≤ i → i < 2848 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_87 (fun _ h1 h2 => treeBlockF_at nb_15_88 h1 h2)
theorem nj_15_89 : ∀ i, 0 ≤ i → i < 2880 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_88 (fun _ h1 h2 => treeBlockF_at nb_15_89 h1 h2)
theorem nj_15_90 : ∀ i, 0 ≤ i → i < 2912 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_89 (fun _ h1 h2 => treeBlockF_at nb_15_90 h1 h2)
theorem nj_15_91 : ∀ i, 0 ≤ i → i < 2944 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_90 (fun _ h1 h2 => treeBlockF_at nb_15_91 h1 h2)
theorem nj_15_92 : ∀ i, 0 ≤ i → i < 2976 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_91 (fun _ h1 h2 => treeBlockF_at nb_15_92 h1 h2)
theorem nj_15_93 : ∀ i, 0 ≤ i → i < 3008 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_92 (fun _ h1 h2 => treeBlockF_at nb_15_93 h1 h2)
theorem nj_15_94 : ∀ i, 0 ≤ i → i < 3040 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_93 (fun _ h1 h2 => treeBlockF_at nb_15_94 h1 h2)
theorem nj_15_95 : ∀ i, 0 ≤ i → i < 3072 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_94 (fun _ h1 h2 => treeBlockF_at nb_15_95 h1 h2)
theorem nj_15_96 : ∀ i, 0 ≤ i → i < 3104 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_95 (fun _ h1 h2 => treeBlockF_at nb_15_96 h1 h2)
theorem nj_15_97 : ∀ i, 0 ≤ i → i < 3136 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_96 (fun _ h1 h2 => treeBlockF_at nb_15_97 h1 h2)
theorem nj_15_98 : ∀ i, 0 ≤ i → i < 3168 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_97 (fun _ h1 h2 => treeBlockF_at nb_15_98 h1 h2)
theorem nj_15_99 : ∀ i, 0 ≤ i → i < 3200 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_98 (fun _ h1 h2 => treeBlockF_at nb_15_99 h1 h2)
theorem nj_15_100 : ∀ i, 0 ≤ i → i < 3232 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_99 (fun _ h1 h2 => treeBlockF_at nb_15_100 h1 h2)
theorem nj_15_101 : ∀ i, 0 ≤ i → i < 3264 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_100 (fun _ h1 h2 => treeBlockF_at nb_15_101 h1 h2)
theorem nj_15_102 : ∀ i, 0 ≤ i → i < 3296 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_101 (fun _ h1 h2 => treeBlockF_at nb_15_102 h1 h2)
theorem nj_15_103 : ∀ i, 0 ≤ i → i < 3328 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_102 (fun _ h1 h2 => treeBlockF_at nb_15_103 h1 h2)
theorem nj_15_104 : ∀ i, 0 ≤ i → i < 3360 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_103 (fun _ h1 h2 => treeBlockF_at nb_15_104 h1 h2)
theorem nj_15_105 : ∀ i, 0 ≤ i → i < 3392 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_104 (fun _ h1 h2 => treeBlockF_at nb_15_105 h1 h2)
theorem nj_15_106 : ∀ i, 0 ≤ i → i < 3424 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_105 (fun _ h1 h2 => treeBlockF_at nb_15_106 h1 h2)
theorem nj_15_107 : ∀ i, 0 ≤ i → i < 3449 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := block_join nj_15_106 (fun _ h1 h2 => treeBlockF_at nb_15_107 h1 h2)
theorem nc_15 : ∀ i, 0 ≤ i → i < 3449 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 3449 (dagTraceF m_15 s_15 9 f_15) cur_15) i = true := nj_15_107
theorem lb_15 : LowerBin m_15 s_15 g_15 10 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def g_16 : Nat := 0x1517157f157fffff
def ep_16 : Nat := 0x68ea80000000680000ea800002006a006a0000040604080408000010121020102000001514154015400000
theorem epk_16 : ep_16 = edgePack fullMask g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_15, s_15, 10, g_15)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_15
theorem sub_16 : ∀ b ∈ bds_16, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x7f 1 1 1 1 6 63 7 127
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 fullMask g_16 ep_16 0 bds_16 (dagTraceF fullMask rootStock 9 f_16) (cur_16 0) rootStock 9 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 fullMask g_16 ep_16 bds_16 0 (dagTraceF fullMask rootStock 9 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin fullMask rootStock g_16 10 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def wg : List Gate := [⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [1, 2]⟩, ⟨GateOp.and, [5, 6]⟩, ⟨GateOp.or, [0, 7]⟩, ⟨GateOp.and, [8, 4]⟩, ⟨GateOp.or, [5, 4]⟩, ⟨GateOp.and, [0, 7]⟩, ⟨GateOp.or, [12, 10]⟩, ⟨GateOp.or, [13, 3]⟩, ⟨GateOp.and, [9, 11]⟩, ⟨GateOp.and, [14, 15]⟩]
theorem wfits : Monotone2 ⟨wg, 16⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 16⟩ (List.ofFn x) = Nat.testBit (3941132928 * 2 ^ 32 + 3934257152) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (3941132928 * 2 ^ 32 + 3934257152)) (11 - 1) := by
  rw [show canon fullMask (3941132928 * 2 ^ 32 + 3934257152) = g_16 by decide]
  exact lb_16

end PEqualNP.Outside.L_meta_93333

theorem PEqualNP.Outside.L_meta_93333 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132928 * 2 ^ 32 + 3934257152) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132928 * 2 ^ 32 + 3934257152) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_93333.table2_from_lowerBin (3941132928 * 2 ^ 32 + 3934257152) 11 PEqualNP.Outside.L_meta_93333.root_lb PEqualNP.Outside.L_meta_93333.wg 16 rfl PEqualNP.Outside.L_meta_93333.wfits PEqualNP.Outside.L_meta_93333.weval
