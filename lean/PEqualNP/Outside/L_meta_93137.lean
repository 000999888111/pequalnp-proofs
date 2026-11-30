import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_93137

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
    (Bool.rec
      (Bool.rec true false (dagPartF st.2.1 goal (Nat.xor mask goal)))
      true (knownClosesTopF bounds st))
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
  have hkt : knownClosesTopF bounds st = false := by
    cases h : knownClosesTopF bounds st
    · rfl
    · have hk1 := knownClosesTopF_imp hgoals h
      have hk0 := knownCloses_sound hknown hsub nd hk hlive
      rw [hk0] at hk1; exact Bool.noConfusion hk1
  have hdp : dagPartF st.2.1 goal (Nat.xor mask goal) = true := by
    have heq : dagPartF st.2.1 goal (Nat.xor mask goal) = dagPart st.2.1 goal (mask ^^^ goal) :=
      dagPartF_eq st.2.1 goal (mask ^^^ goal)
    rw [heq]; exact dagPart_live hgm hlive
  rw [hsp, hkt, hdp]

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

def m_0 : Nat := 0xa000a000a000a
def s_0 : List Nat := [0x2000200020002, 0xa0000000a, 0xa000a]
def g_0 : Nat := 0x20002000a
def ep_0 : Nat := 0x2000800000002000000080000000000000000000000000000000000000002000200000000000000000000
theorem epk_0 : ep_0 = edgePack 0xa000a000a000a g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0xa000a000a000a &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_1 : Nat := 0x222200002222
def s_1 : List Nat := [0x20200000202, 0x2200000022, 0x2222]
def g_1 : Nat := 0x200000222
def ep_1 : Nat := 0x22000000000000000000000000200000020000000020000020000000000000000000000000000000000
theorem epk_1 : ep_1 = edgePack 0x222200002222 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0x222200002222 &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0xa0a00000a0a
def s_2 : List Nat := [0x20200000202, 0xa0000000a, 0xa0a]
def g_2 : Nat := 0x20000020a
def ep_2 : Nat := 0x20800000000000000000000000200000008000000000000000000000002000002000000000000000000
theorem epk_2 : ep_2 = edgePack 0xa0a00000a0a g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0xa0a00000a0a &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_3 : Nat := 0xaa000000aa
def s_3 : List Nat := [0x2200000022, 0xa0000000a, 0xaa]
def g_3 : Nat := 0x20000002a
def ep_3 : Nat := 0x2800000000000000000000000000000000000000020000000800000002000000200000000000000000
theorem epk_3 : ep_3 = edgePack 0xaa000000aa g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0xaa000000aa &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_4 : Nat := 0xcc000000cc
def s_4 : List Nat := [0x4400000044, 0xc0000000c, 0xcc]
def g_4 : Nat := 0x40000004c
def ep_4 : Nat := 0x4800000000000000000000000000000000000000040000000800000000000000000000000400000040
theorem epk_4 : ep_4 = edgePack 0xcc000000cc g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xcc000000cc &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_5 : Nat := 0xf0000000f0
def s_5 : List Nat := [0x5000000050, 0x3000000030, 0xf0]
def g_5 : Nat := 0x1000000070
def ep_5 : Nat := 0x6000000000000000000000000000000000000000000000000000000010000000200000001000000040
theorem epk_5 : ep_5 = edgePack 0xf0000000f0 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0xf0000000f0 &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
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

def m_6 : Nat := 0xf0000000f00000
def s_6 : List Nat := [0x50000000500000, 0x30000000300000, 0xf00000]
def g_6 : Nat := 0x10000000700000
def ep_6 : Nat := 0x60000000000000000000000000000000000000000000000000000000100000002000000010000000400000
theorem epk_6 : ep_6 = edgePack 0xf0000000f00000 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_6 : KnownBin bds_6 := by intro b hb; simp [bds_6] at hb
theorem sub_6 : ∀ b ∈ bds_6, 0xf0000000f00000 &&& b.1 = b.1 := by intro b hb; simp [bds_6] at hb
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

def m_7 : Nat := 0xc0c0c0c
def s_7 : List Nat := [0x4040404, 0xc000c, 0xc0c]
def g_7 : Nat := 0x4040c
def ep_7 : Nat := 0x4080000000000040008000000000000000000000000000000000000000000040400
theorem epk_7 : ep_7 = edgePack 0xc0c0c0c g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_7 : KnownBin bds_7 := by intro b hb; simp [bds_7] at hb
theorem sub_7 : ∀ b ∈ bds_7, 0xc0c0c0c &&& b.1 = b.1 := by intro b hb; simp [bds_7] at hb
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

def m_8 : Nat := 0x55005500
def s_8 : List Nat := [0x11001100, 0x5000500, 0x5500]
def g_8 : Nat := 0x1001500
def ep_8 : Nat := 0x14000000000000000000000000000100040000000000010010000000000000000000
theorem epk_8 : ep_8 = edgePack 0x55005500 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_8 : KnownBin bds_8 := by intro b hb; simp [bds_8] at hb
theorem sub_8 : ∀ b ∈ bds_8, 0x55005500 &&& b.1 = b.1 := by intro b hb; simp [bds_8] at hb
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

def m_9 : Nat := 0x5500550000000000
def s_9 : List Nat := [0x1100110000000000, 0x500050000000000, 0x550000000000]
def g_9 : Nat := 0x100150000000000
def ep_9 : Nat := 0x1400000000000000000000000000010004000000000001001000000000000000000000000000
theorem epk_9 : ep_9 = edgePack 0x5500550000000000 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_9 : KnownBin bds_9 := by intro b hb; simp [bds_9] at hb
theorem sub_9 : ∀ b ∈ bds_9, 0x5500550000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_9] at hb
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

def m_10 : Nat := 0xaaaa
def s_10 : List Nat := [0x2222, 0xa0a, 0xaa]
def g_10 : Nat := 0x22a
def ep_10 : Nat := 0x28000000000000020800000000000002200000000000000000
theorem epk_10 : ep_10 = edgePack 0xaaaa g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_10 : KnownBin bds_10 := by intro b hb; simp [bds_10] at hb
theorem sub_10 : ∀ b ∈ bds_10, 0xaaaa &&& b.1 = b.1 := by intro b hb; simp [bds_10] at hb
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_10] at hb
def cur_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_10 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 1 bds_10 (dagTraceF m_10 s_10 3 f_10) (cur_10 0) s_10 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10 : treeBlockF 0 1 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 1 (dagTraceF m_10 s_10 3 f_10) cur_10) = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 1 (dagTraceF m_10 s_10 3 f_10) cur_10) i = true := fun _ h1 h2 => treeBlockF_at nb_10 h1 h2
theorem lb_10 : LowerBin m_10 s_10 g_10 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0x5555000000000000
def s_11 : List Nat := [0x1111000000000000, 0x505000000000000, 0x55000000000000]
def g_11 : Nat := 0x115000000000000
def ep_11 : Nat := 0x14000000000000010400000000000001100000000000000000000000000000
theorem epk_11 : ep_11 = edgePack 0x5555000000000000 g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_11 : KnownBin bds_11 := by intro b hb; simp [bds_11] at hb
theorem sub_11 : ∀ b ∈ bds_11, 0x5555000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_11] at hb
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_11] at hb
def cur_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_11 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 1 bds_11 (dagTraceF m_11 s_11 3 f_11) (cur_11 0) s_11 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11 : treeBlockF 0 1 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1 (dagTraceF m_11 s_11 3 f_11) cur_11) = true := by decide +kernel
theorem nc_11 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1 (dagTraceF m_11 s_11 3 f_11) cur_11) i = true := fun _ h1 h2 => treeBlockF_at nb_11 h1 h2
theorem lb_11 : LowerBin m_11 s_11 g_11 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0xcccc
def s_12 : List Nat := [0x4444, 0xc0c, 0xcc]
def g_12 : Nat := 0x44c
def ep_12 : Nat := 0x48000000000000040800000000000000000000000000000440
theorem epk_12 : ep_12 = edgePack 0xcccc g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_12 : KnownBin bds_12 := by intro b hb; simp [bds_12] at hb
theorem sub_12 : ∀ b ∈ bds_12, 0xcccc &&& b.1 = b.1 := by intro b hb; simp [bds_12] at hb
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_12] at hb
def cur_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_12 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 1 bds_12 (dagTraceF m_12 s_12 3 f_12) (cur_12 0) s_12 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12 : treeBlockF 0 1 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1 (dagTraceF m_12 s_12 3 f_12) cur_12) = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1 (dagTraceF m_12 s_12 3 f_12) cur_12) i = true := fun _ h1 h2 => treeBlockF_at nb_12 h1 h2
theorem lb_12 : LowerBin m_12 s_12 g_12 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xf0f0
def s_13 : List Nat := [0x5050, 0x3030, 0xf0]
def g_13 : Nat := 0x1070
def ep_13 : Nat := 0x60000000000000000000000000000010200000000000001040
theorem epk_13 : ep_13 = edgePack 0xf0f0 g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_13 : KnownBin bds_13 := by intro b hb; simp [bds_13] at hb
theorem sub_13 : ∀ b ∈ bds_13, 0xf0f0 &&& b.1 = b.1 := by intro b hb; simp [bds_13] at hb
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_13] at hb
def cur_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_13 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 1 bds_13 (dagTraceF m_13 s_13 3 f_13) (cur_13 0) s_13 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13 : treeBlockF 0 1 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1 (dagTraceF m_13 s_13 3 f_13) cur_13) = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1 (dagTraceF m_13 s_13 3 f_13) cur_13) i = true := fun _ h1 h2 => treeBlockF_at nb_13 h1 h2
theorem lb_13 : LowerBin m_13 s_13 g_13 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0xff00
def s_14 : List Nat := [0x5500, 0x3300, 0xf00]
def g_14 : Nat := 0x1700
def ep_14 : Nat := 0x60000000000000012000000000000001400
theorem epk_14 : ep_14 = edgePack 0xff00 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_14 : KnownBin bds_14 := by intro b hb; simp [bds_14] at hb
theorem sub_14 : ∀ b ∈ bds_14, 0xff00 &&& b.1 = b.1 := by intro b hb; simp [bds_14] at hb
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_14] at hb
def cur_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_14 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 1 bds_14 (dagTraceF m_14 s_14 3 f_14) (cur_14 0) s_14 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14 : treeBlockF 0 1 (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 1 (dagTraceF m_14 s_14 3 f_14) cur_14) = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 1 (dagTraceF m_14 s_14 3 f_14) cur_14) i = true := fun _ h1 h2 => treeBlockF_at nb_14 h1 h2
theorem lb_14 : LowerBin m_14 s_14 g_14 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xff00000000
def s_15 : List Nat := [0x5500000000, 0x3300000000, 0xf00000000]
def g_15 : Nat := 0x1700000000
def ep_15 : Nat := 0x60000000000000012000000000000001400000000
theorem epk_15 : ep_15 = edgePack 0xff00000000 g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_15 : KnownBin bds_15 := by intro b hb; simp [bds_15] at hb
theorem sub_15 : ∀ b ∈ bds_15, 0xff00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_15] at hb
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_15] at hb
def cur_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_15 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 1 bds_15 (dagTraceF m_15 s_15 3 f_15) (cur_15 0) s_15 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15 : treeBlockF 0 1 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 1 (dagTraceF m_15 s_15 3 f_15) cur_15) = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 1 (dagTraceF m_15 s_15 3 f_15) cur_15) i = true := fun _ h1 h2 => treeBlockF_at nb_15 h1 h2
theorem lb_15 : LowerBin m_15 s_15 g_15 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0x2222222222222222
def s_16 : List Nat := [0x202020202020202, 0x22002200220022, 0x222200002222, 0x22222222]
def g_16 : Nat := 0x202220222
def ep_16 : Nat := 0x222022000000002000000000000000200200020000000020200020000000000000000000000000000000000
theorem epk_16 : ep_16 = edgePack 0x2222222222222222 g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_16 : ∀ b ∈ bds_16, 0x2222222222222222 &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := fun _ => []
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 4 f_16) (cur_16 0) s_16 4 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 4 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xa0a0a0a0a0a0a0a
def s_17 : List Nat := [0x202020202020202, 0xa000a000a000a, 0xa0a00000a0a, 0xa0a0a0a]
def g_17 : Nat := 0x20202020a
def ep_17 : Nat := 0x202020800000002000000080000000200000008000000000000000000000002020202000000000000000000
theorem epk_17 : ep_17 = edgePack 0xa0a0a0a0a0a0a0a g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_2, s_2, 4, g_2)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_0
  · exact lb_2
theorem sub_17 : ∀ b ∈ bds_17, 0xa0a0a0a0a0a0a0a &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := fun _ => []
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 4 f_17) (cur_17 0) s_17 4 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 4 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xc0c0c0c0c0c0c0c
def s_18 : List Nat := [0x404040404040404, 0xc000c000c000c, 0xc0c00000c0c, 0xc0c0c0c]
def g_18 : Nat := 0x404040004040c
def ep_18 : Nat := 0x800000400000004080004000000040008000000000000000000000000000000000004040400040400
theorem epk_18 : ep_18 = edgePack 0xc0c0c0c0c0c0c0c g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 4, g_7)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_7
theorem sub_18 : ∀ b ∈ bds_18, 0xc0c0c0c0c0c0c0c &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := fun _ => []
def f_18 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 0 bds_18 (dagTraceF m_18 s_18 4 f_18) (cur_18 0) s_18 4 = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_18 g_18 ep_18 bds_18 0 (dagTraceF m_18 s_18 4 f_18) cur_18 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_18 : LowerBin m_18 s_18 g_18 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xaa00aa00aa00aa
def s_19 : List Nat := [0x22002200220022, 0xa000a000a000a, 0xaa000000aa, 0xaa00aa]
def g_19 : Nat := 0x20022002a
def ep_19 : Nat := 0x22002800000002000000080000000000000000000000020000000800000002002200200000000000000000
theorem epk_19 : ep_19 = edgePack 0xaa00aa00aa00aa g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_3, s_3, 4, g_3)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_0
  · exact lb_3
theorem sub_19 : ∀ b ∈ bds_19, 0xaa00aa00aa00aa &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_19 : Nat → List (Nat × Nat) := fun _ => []
def f_19 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 0 bds_19 (dagTraceF m_19 s_19 4 f_19) (cur_19 0) s_19 4 = true := by decide +kernel
theorem nc_19 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_19 g_19 ep_19 bds_19 0 (dagTraceF m_19 s_19 4 f_19) cur_19 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_19 : LowerBin m_19 s_19 g_19 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0xcc00cc00cc00cc
def s_20 : List Nat := [0x44004400440044, 0xc000c000c000c, 0xcc000000cc, 0xcc00cc]
def g_20 : Nat := 0x400040044004c
def ep_20 : Nat := 0x40004800000000000000080000000000000000000400040000000800000000000000000004000400440040
theorem epk_20 : ep_20 = edgePack 0xcc00cc00cc00cc g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_20 : ∀ b ∈ bds_20, 0xcc00cc00cc00cc &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := fun _ => []
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 0 bds_20 (dagTraceF m_20 s_20 4 f_20) (cur_20 0) s_20 4 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_20 g_20 ep_20 bds_20 0 (dagTraceF m_20 s_20 4 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin m_20 s_20 g_20 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xf000f000f000f
def s_21 : List Nat := [0x5000500050005, 0x3000300030003, 0xf0000000f, 0xf000f]
def g_21 : Nat := 0x500070007000f
def ep_21 : Nat := 0x2000800000002000000080000000000000000000000000000000000000002000200000005000400040000
theorem epk_21 : ep_21 = edgePack 0xf000f000f000f g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_21 : ∀ b ∈ bds_21, 0xf000f000f000f &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_21 : Nat → List (Nat × Nat) := fun _ => []
def f_21 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 0 bds_21 (dagTraceF m_21 s_21 4 f_21) (cur_21 0) s_21 4 = true := by decide +kernel
theorem nc_21 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_21 g_21 ep_21 bds_21 0 (dagTraceF m_21 s_21 4 f_21) cur_21 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_21 : LowerBin m_21 s_21 g_21 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0xaaaa0000aaaa
def s_22 : List Nat := [0x222200002222, 0xa0a00000a0a, 0xaa000000aa, 0xaaaa]
def g_22 : Nat := 0x20000022a
def ep_22 : Nat := 0x22800000000000000000000000200000028000000020000020800000002000002200000000000000000
theorem epk_22 : ep_22 = edgePack 0xaaaa0000aaaa g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1), (m_2, s_2, 4, g_2), (m_3, s_3, 4, g_3), (m_10, s_10, 4, g_10)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_1
  · exact lb_2
  · exact lb_3
  · exact lb_10
theorem sub_22 : ∀ b ∈ bds_22, 0xaaaa0000aaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_22_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x945282053e2784f01e030c5c4b09602b1560ac150aa03d8708d11a0322640c09803005c4b81702c22b00c801 0x7c0c0705236850a4280a73c509506260210e0eba064382a101150a0074d0b2601d246da0b49043a9a1d3e4c99074b8a2441c4d641f200c9805c282250a0074d092601d2451a0220b16684aa310ea7265083a7a1d2e20912413900841c3d3c1704088b2801d24249807490b4804a30181e06130d48462320ea7145083a7c41320e968e1385084203e0819070b6846721337091870fd70661c2f38118707c1026000f 11 2047 4 15 10 1023 17 131071
def cc_22_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb85c1b4c1603005411080040000 0x4e506326351297890b610560621c2da41487095004312409da0c28ca627cf13268209a084383b28190e0a8a04624811340 9 511 4 15 10 1023 17 131071
def cur_22 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_22_1 (Nat.sub p 32)) (cc_22_0 p) (Nat.blt p 32)
def f_22 : Nat → Nat × Nat := unpackForestF 0xa529a42906339741953e9419053377428b407642754e7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c423c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 43 bds_22 (dagTraceF m_22 s_22 6 f_22) (cur_22 0) s_22 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_0 : treeBlockF 0 32 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 43 (dagTraceF m_22 s_22 6 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_1 : treeBlockF 32 43 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 43 (dagTraceF m_22 s_22 6 f_22) cur_22) = true := by decide +kernel
theorem nj_22_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 43 (dagTraceF m_22 s_22 6 f_22) cur_22) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_22_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_22_1 h1 h2)
theorem nc_22 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 43 (dagTraceF m_22 s_22 6 f_22) cur_22) i = true := nj_22_1
theorem lb_22 : LowerBin m_22 s_22 g_22 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0x5555000055550000
def s_23 : List Nat := [0x1111000011110000, 0x505000005050000, 0x55000000550000, 0x55550000]
def g_23 : Nat := 0x115000001550000
def ep_23 : Nat := 0x40000000000000000000000014000000540000010400000100000001100000010000000000000000000000
theorem epk_23 : ep_23 = edgePack 0x5555000055550000 g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_11, s_11, 4, g_11)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_11
theorem sub_23 : ∀ b ∈ bds_23, 0x5555000055550000 &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_23 : Nat → List (Nat × Nat) := fun _ => []
def f_23 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 0 bds_23 (dagTraceF m_23 s_23 4 f_23) (cur_23 0) s_23 4 = true := by decide +kernel
theorem nc_23 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_23 g_23 ep_23 bds_23 0 (dagTraceF m_23 s_23 4 f_23) cur_23 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_23 : LowerBin m_23 s_23 g_23 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0x333300003333
def s_24 : List Nat := [0x111100001111, 0x30300000303, 0x3300000033, 0x3333]
def g_24 : Nat := 0x111300001333
def ep_24 : Nat := 0x22000000000000000000000000200000020000000020000020000000000000000000000111000001000
theorem epk_24 : ep_24 = edgePack 0x333300003333 g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_24 : ∀ b ∈ bds_24, 0x333300003333 &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_24 : Nat → List (Nat × Nat) := fun _ => []
def f_24 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 0 bds_24 (dagTraceF m_24 s_24 4 f_24) (cur_24 0) s_24 4 = true := by decide +kernel
theorem nc_24 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_24 g_24 ep_24 bds_24 0 (dagTraceF m_24 s_24 4 f_24) cur_24 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_24 : LowerBin m_24 s_24 g_24 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0xcccc0000cccc
def s_25 : List Nat := [0x444400004444, 0xc0c00000c0c, 0xcc000000cc, 0xcccc]
def g_25 : Nat := 0x4040000044c
def ep_25 : Nat := 0x4800000000000000000000000000000048000004040000040800000000000000000000040400000440
theorem epk_25 : ep_25 = edgePack 0xcccc0000cccc g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4), (m_12, s_12, 4, g_12)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_4
  · exact lb_12
theorem sub_25 : ∀ b ∈ bds_25, 0xcccc0000cccc &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_25 : Nat → List (Nat × Nat) := fun _ => []
def f_25 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 0 bds_25 (dagTraceF m_25 s_25 4 f_25) (cur_25 0) s_25 4 = true := by decide +kernel
theorem nc_25 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_25 g_25 ep_25 bds_25 0 (dagTraceF m_25 s_25 4 f_25) cur_25 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_25 : LowerBin m_25 s_25 g_25 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0xf0f00000f0f
def s_26 : List Nat := [0x50500000505, 0x30300000303, 0xf0000000f, 0xf0f]
def g_26 : Nat := 0x5070000070f
def ep_26 : Nat := 0x20800000000000000000000000200000008000000000000000000000002000002000000050400000400
theorem epk_26 : ep_26 = edgePack 0xf0f00000f0f g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_26 : ∀ b ∈ bds_26, 0xf0f00000f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_26 : Nat → List (Nat × Nat) := fun _ => []
def f_26 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 0 bds_26 (dagTraceF m_26 s_26 4 f_26) (cur_26 0) s_26 4 = true := by decide +kernel
theorem nc_26 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_26 g_26 ep_26 bds_26 0 (dagTraceF m_26 s_26 4 f_26) cur_26 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_26 : LowerBin m_26 s_26 g_26 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xf0f00000f0f0
def s_27 : List Nat := [0x505000005050, 0x303000003030, 0xf0000000f0, 0xf0f0]
def g_27 : Nat := 0x101000001070
def ep_27 : Nat := 0x6000000000000000000000000000000060000000000000000000001010000010200000101000001040
theorem epk_27 : ep_27 = edgePack 0xf0f00000f0f0 g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5), (m_13, s_13, 4, g_13)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_5
  · exact lb_13
theorem sub_27 : ∀ b ∈ bds_27, 0xf0f00000f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_27 : Nat → List (Nat × Nat) := fun _ => []
def f_27 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 0 bds_27 (dagTraceF m_27 s_27 4 f_27) (cur_27 0) s_27 4 = true := by decide +kernel
theorem nc_27 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_27 g_27 ep_27 bds_27 0 (dagTraceF m_27 s_27 4 f_27) cur_27 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_27 : LowerBin m_27 s_27 g_27 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xf0f00000f0f00000
def s_28 : List Nat := [0x5050000050500000, 0x3030000030300000, 0xf0000000f00000, 0xf0f00000]
def g_28 : Nat := 0x10000000700000
def ep_28 : Nat := 0x60000000000000000000000010000000700000000000000000000000100000002000000010000000400000
theorem epk_28 : ep_28 = edgePack 0xf0f00000f0f00000 g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_28 : ∀ b ∈ bds_28, 0xf0f00000f0f00000 &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_28 : Nat → List (Nat × Nat) := fun _ => []
def f_28 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 0 bds_28 (dagTraceF m_28 s_28 4 f_28) (cur_28 0) s_28 4 = true := by decide +kernel
theorem nc_28 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_28 g_28 ep_28 bds_28 0 (dagTraceF m_28 s_28 4 f_28) cur_28 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_28 : LowerBin m_28 s_28 g_28 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0xff000000ff
def s_29 : List Nat := [0x5500000055, 0x3300000033, 0xf0000000f, 0xff]
def g_29 : Nat := 0x170000007f
def ep_29 : Nat := 0x6800000000000000000000000000000000000000060000000800000012000000200000001400000040
theorem epk_29 : ep_29 = edgePack 0xff000000ff g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3), (m_4, s_4, 4, g_4), (m_5, s_5, 4, g_5), (m_15, s_15, 4, g_15)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_3
  · exact lb_4
  · exact lb_5
  · exact lb_15
theorem sub_29 : ∀ b ∈ bds_29, 0xff000000ff &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_29_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x943282054007c4f81e130c600c0178ad25a0ac9582a13d8780f01d13a0740e09a2304600b89702c22b00c801 0x3e4d236950b4681233c519d07a1c39201a870c5104a30150e2020090388028140fa736935448ad23564a696515826a1c390e151e0983834201654a60710100681c300c0a204d16694a3464d23078f9227a4135449287128f08c1c290e0d04058c4984b480e200a0d038601824141a06090d4945a46291d108d8728c31360e9707128408c1c3a081b07066846f21377093870ed706e1c2b38138706c102e000f 11 2047 4 15 10 1023 17 131071
def cc_29_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0601d4e068b407430180480200 0xa8a6c2516626b0125a42687125408a1c41681aa6095f2493a4d8522cc8d5e24d284d0e24961143882c0351c0ac41303880f934 9 511 4 15 10 1023 17 131071
def cur_29 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_29_1 (Nat.sub p 32)) (cc_29_0 p) (Nat.blt p 32)
def f_29 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 43 bds_29 (dagTraceF m_29 s_29 6 f_29) (cur_29 0) s_29 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_0 : treeBlockF 0 32 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 43 (dagTraceF m_29 s_29 6 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_1 : treeBlockF 32 43 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 43 (dagTraceF m_29 s_29 6 f_29) cur_29) = true := by decide +kernel
theorem nj_29_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 43 (dagTraceF m_29 s_29 6 f_29) cur_29) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_29_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_29_1 h1 h2)
theorem nc_29 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 43 (dagTraceF m_29 s_29 6 f_29) cur_29) i = true := nj_29_1
theorem lb_29 : LowerBin m_29 s_29 g_29 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def m_30 : Nat := 0xff000000ff00
def s_30 : List Nat := [0x550000005500, 0x330000003300, 0xf0000000f00, 0xff00]
def g_30 : Nat := 0x150000001700
def ep_30 : Nat := 0x20000000000000000000000000000000000000004000000060000001000000012000000150000001400
theorem epk_30 : ep_30 = edgePack 0xff000000ff00 g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_14, s_14, 4, g_14)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_14
theorem sub_30 : ∀ b ∈ bds_30, 0xff000000ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_30 : Nat → List (Nat × Nat) := fun _ => []
def f_30 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 m_30 g_30 ep_30 0 bds_30 (dagTraceF m_30 s_30 4 f_30) (cur_30 0) s_30 4 = true := by decide +kernel
theorem nc_30 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_30 g_30 ep_30 bds_30 0 (dagTraceF m_30 s_30 4 f_30) cur_30 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_30 : LowerBin m_30 s_30 g_30 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def m_31 : Nat := 0xff000000ff0000
def s_31 : List Nat := [0x55000000550000, 0x33000000330000, 0xf0000000f0000, 0xff0000]
def g_31 : Nat := 0x15000000770000
def ep_31 : Nat := 0x62000000000000000000000000000000000000000400000000000000100000002200000015000000440000
theorem epk_31 : ep_31 = edgePack 0xff000000ff0000 g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_31 : KnownBin bds_31 := by
  intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_31 : ∀ b ∈ bds_31, 0xff000000ff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_31 : Nat → List (Nat × Nat) := fun _ => []
def f_31 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV4 m_31 g_31 ep_31 0 bds_31 (dagTraceF m_31 s_31 4 f_31) (cur_31 0) s_31 4 = true := by decide +kernel
theorem nc_31 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_31 g_31 ep_31 bds_31 0 (dagTraceF m_31 s_31 4 f_31) cur_31 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_31 : LowerBin m_31 s_31 g_31 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_31 kn_31 sub_31 gl_31 rc_31 nc_31

def m_32 : Nat := 0x55555555
def s_32 : List Nat := [0x11111111, 0x5050505, 0x550055, 0x5555]
def g_32 : Nat := 0x1551555
def ep_32 : Nat := 0x14000000000000540040000000000100040000000000010010000000000000000000
theorem epk_32 : ep_32 = edgePack 0x55555555 g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 4, g_8)]
theorem kn_32 : KnownBin bds_32 := by
  intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_8
theorem sub_32 : ∀ b ∈ bds_32, 0x55555555 &&& b.1 = b.1 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_32 : ∀ b ∈ bds_32, canon b.1 g_32 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_32 : Nat → List (Nat × Nat) := fun _ => []
def f_32 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_32 : dagCheckRootsV4 m_32 g_32 ep_32 0 bds_32 (dagTraceF m_32 s_32 4 f_32) (cur_32 0) s_32 4 = true := by decide +kernel
theorem nc_32 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_32 g_32 ep_32 bds_32 0 (dagTraceF m_32 s_32 4 f_32) cur_32 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_32 : LowerBin m_32 s_32 g_32 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_32 kn_32 sub_32 gl_32 rc_32 nc_32

def m_33 : Nat := 0xaaaaaaaa
def s_33 : List Nat := [0x22222222, 0xa0a0a0a, 0xaa00aa, 0xaaaa]
def g_33 : Nat := 0x222022a
def ep_33 : Nat := 0x80000000000200028000000000200020800000000022202200000000000000000
theorem epk_33 : ep_33 = edgePack 0xaaaaaaaa g_33 := by decide +kernel
def bds_33 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 4, g_10)]
theorem kn_33 : KnownBin bds_33 := by
  intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_10
theorem sub_33 : ∀ b ∈ bds_33, 0xaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_33 : ∀ b ∈ bds_33, canon b.1 g_33 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_33 : Nat → List (Nat × Nat) := fun _ => []
def f_33 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_33 : dagCheckRootsV4 m_33 g_33 ep_33 0 bds_33 (dagTraceF m_33 s_33 4 f_33) (cur_33 0) s_33 4 = true := by decide +kernel
theorem nc_33 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_33 g_33 ep_33 bds_33 0 (dagTraceF m_33 s_33 4 f_33) cur_33 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_33 : LowerBin m_33 s_33 g_33 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_33 kn_33 sub_33 gl_33 rc_33 nc_33

def m_34 : Nat := 0x5555555500000000
def s_34 : List Nat := [0x1111111100000000, 0x505050500000000, 0x55005500000000, 0x555500000000]
def g_34 : Nat := 0x115151500000000
def ep_34 : Nat := 0x1400000000000014000000000000010404040000000001101010000000000000000000000000
theorem epk_34 : ep_34 = edgePack 0x5555555500000000 g_34 := by decide +kernel
def bds_34 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 4, g_9), (m_11, s_11, 4, g_11)]
theorem kn_34 : KnownBin bds_34 := by
  intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_9
  · exact lb_11
theorem sub_34 : ∀ b ∈ bds_34, 0x5555555500000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_34 : ∀ b ∈ bds_34, canon b.1 g_34 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_34 : Nat → List (Nat × Nat) := fun _ => []
def f_34 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_34 : dagCheckRootsV4 m_34 g_34 ep_34 0 bds_34 (dagTraceF m_34 s_34 4 f_34) (cur_34 0) s_34 4 = true := by decide +kernel
theorem nc_34 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_34 g_34 ep_34 bds_34 0 (dagTraceF m_34 s_34 4 f_34) cur_34 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_34 : LowerBin m_34 s_34 g_34 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_34 kn_34 sub_34 gl_34 rc_34 nc_34

def m_35 : Nat := 0xcccccccc
def s_35 : List Nat := [0x44444444, 0xc0c0c0c, 0xcc00cc, 0xcccc]
def g_35 : Nat := 0x44044c
def ep_35 : Nat := 0x4080000000000440048000000000000040800000000000000000000000000440440
theorem epk_35 : ep_35 = edgePack 0xcccccccc g_35 := by decide +kernel
def bds_35 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 4, g_7), (m_12, s_12, 4, g_12)]
theorem kn_35 : KnownBin bds_35 := by
  intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_7
  · exact lb_12
theorem sub_35 : ∀ b ∈ bds_35, 0xcccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_35 : ∀ b ∈ bds_35, canon b.1 g_35 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_35 : Nat → List (Nat × Nat) := fun _ => []
def f_35 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_35 : dagCheckRootsV4 m_35 g_35 ep_35 0 bds_35 (dagTraceF m_35 s_35 4 f_35) (cur_35 0) s_35 4 = true := by decide +kernel
theorem nc_35 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_35 g_35 ep_35 bds_35 0 (dagTraceF m_35 s_35 4 f_35) cur_35 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_35 : LowerBin m_35 s_35 g_35 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_35 kn_35 sub_35 gl_35 rc_35 nc_35

def m_36 : Nat := 0x3333333300000000
def s_36 : List Nat := [0x1111111100000000, 0x303030300000000, 0x33003300000000, 0x333300000000]
def g_36 : Nat := 0x111111300000000
def ep_36 : Nat := 0x1002000000000010000200000000010000020000000000000000000000000111111000000000
theorem epk_36 : ep_36 = edgePack 0x3333333300000000 g_36 := by decide +kernel
def bds_36 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_36 : KnownBin bds_36 := by intro b hb; simp [bds_36] at hb
theorem sub_36 : ∀ b ∈ bds_36, 0x3333333300000000 &&& b.1 = b.1 := by intro b hb; simp [bds_36] at hb
theorem gl_36 : ∀ b ∈ bds_36, canon b.1 g_36 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_36] at hb
def cc_36_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_36_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_36_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_36 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_36_2 (Nat.sub p 64)) (cc_36_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_36_0 p) (Nat.blt p 32)
def f_36 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_36 : dagCheckRootsV4 m_36 g_36 ep_36 64 bds_36 (dagTraceF m_36 s_36 5 f_36) (cur_36 0) s_36 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_0 : treeBlockF 0 32 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 64 (dagTraceF m_36 s_36 5 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_1 : treeBlockF 32 64 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 64 (dagTraceF m_36 s_36 5 f_36) cur_36) = true := by decide +kernel
theorem nj_36_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 64 (dagTraceF m_36 s_36 5 f_36) cur_36) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_36_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_36_1 h1 h2)
theorem nc_36 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 64 (dagTraceF m_36 s_36 5 f_36) cur_36) i = true := nj_36_1
theorem lb_36 : LowerBin m_36 s_36 g_36 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_36 kn_36 sub_36 gl_36 rc_36 nc_36

def m_37 : Nat := 0xf0f0f0f
def s_37 : List Nat := [0x5050505, 0x3030303, 0xf000f, 0xf0f]
def g_37 : Nat := 0x307070f
def ep_37 : Nat := 0x4080000000000040008000000000000000000000000030202000000000000040400
theorem epk_37 : ep_37 = edgePack 0xf0f0f0f g_37 := by decide +kernel
def bds_37 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 4, g_7)]
theorem kn_37 : KnownBin bds_37 := by
  intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_7
theorem sub_37 : ∀ b ∈ bds_37, 0xf0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_37 : ∀ b ∈ bds_37, canon b.1 g_37 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_37 : Nat → List (Nat × Nat) := fun _ => []
def f_37 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_37 : dagCheckRootsV4 m_37 g_37 ep_37 0 bds_37 (dagTraceF m_37 s_37 4 f_37) (cur_37 0) s_37 4 = true := by decide +kernel
theorem nc_37 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_37 g_37 ep_37 bds_37 0 (dagTraceF m_37 s_37 4 f_37) cur_37 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_37 : LowerBin m_37 s_37 g_37 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_37 kn_37 sub_37 gl_37 rc_37 nc_37

def m_38 : Nat := 0xf0f0f0f0
def s_38 : List Nat := [0x50505050, 0x30303030, 0xf000f0, 0xf0f0]
def g_38 : Nat := 0x701070
def ep_38 : Nat := 0x10000000000000700060000000000000000000000000002010200000000000401040
theorem epk_38 : ep_38 = edgePack 0xf0f0f0f0 g_38 := by decide +kernel
def bds_38 : List (Nat × List Nat × Nat × Nat) := [(m_13, s_13, 4, g_13)]
theorem kn_38 : KnownBin bds_38 := by
  intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_13
theorem sub_38 : ∀ b ∈ bds_38, 0xf0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_38 : ∀ b ∈ bds_38, canon b.1 g_38 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_38 : Nat → List (Nat × Nat) := fun _ => []
def f_38 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_38 : dagCheckRootsV4 m_38 g_38 ep_38 0 bds_38 (dagTraceF m_38 s_38 4 f_38) (cur_38 0) s_38 4 = true := by decide +kernel
theorem nc_38 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_38 g_38 ep_38 bds_38 0 (dagTraceF m_38 s_38 4 f_38) cur_38 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_38 : LowerBin m_38 s_38 g_38 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_38 kn_38 sub_38 gl_38 rc_38 nc_38

def m_39 : Nat := 0xf0f0f0f00000000
def s_39 : List Nat := [0x505050500000000, 0x303030300000000, 0xf000f00000000, 0xf0f00000000]
def g_39 : Nat := 0x105050700000000
def ep_39 : Nat := 0x402000000000004000200000000000000000000000001000002000000000105050400000000
theorem epk_39 : ep_39 = edgePack 0xf0f0f0f00000000 g_39 := by decide +kernel
def bds_39 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_39 : KnownBin bds_39 := by intro b hb; simp [bds_39] at hb
theorem sub_39 : ∀ b ∈ bds_39, 0xf0f0f0f00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_39] at hb
theorem gl_39 : ∀ b ∈ bds_39, canon b.1 g_39 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_39] at hb
def cc_39_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_39_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_39_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_39 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_39_2 (Nat.sub p 64)) (cc_39_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_39_0 p) (Nat.blt p 32)
def f_39 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_39 : dagCheckRootsV4 m_39 g_39 ep_39 64 bds_39 (dagTraceF m_39 s_39 5 f_39) (cur_39 0) s_39 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_0 : treeBlockF 0 32 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 64 (dagTraceF m_39 s_39 5 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_1 : treeBlockF 32 64 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 64 (dagTraceF m_39 s_39 5 f_39) cur_39) = true := by decide +kernel
theorem nj_39_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 64 (dagTraceF m_39 s_39 5 f_39) cur_39) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_39_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_39_1 h1 h2)
theorem nc_39 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 64 (dagTraceF m_39 s_39 5 f_39) cur_39) i = true := nj_39_1
theorem lb_39 : LowerBin m_39 s_39 g_39 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_39 kn_39 sub_39 gl_39 rc_39 nc_39

def m_40 : Nat := 0xff00ff00
def s_40 : List Nat := [0x55005500, 0x33003300, 0xf000f00, 0xff00]
def g_40 : Nat := 0x3001700
def ep_40 : Nat := 0x14000000000000000000000000000300060000000000030012000000000000001400
theorem epk_40 : ep_40 = edgePack 0xff00ff00 g_40 := by decide +kernel
def bds_40 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 4, g_8), (m_14, s_14, 4, g_14)]
theorem kn_40 : KnownBin bds_40 := by
  intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_8
  · exact lb_14
theorem sub_40 : ∀ b ∈ bds_40, 0xff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_40 : ∀ b ∈ bds_40, canon b.1 g_40 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_40 : Nat → List (Nat × Nat) := fun _ => []
def f_40 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_40 : dagCheckRootsV4 m_40 g_40 ep_40 0 bds_40 (dagTraceF m_40 s_40 4 f_40) (cur_40 0) s_40 4 = true := by decide +kernel
theorem nc_40 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_40 g_40 ep_40 bds_40 0 (dagTraceF m_40 s_40 4 f_40) cur_40 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_40 : LowerBin m_40 s_40 g_40 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_40 kn_40 sub_40 gl_40 rc_40 nc_40

def m_41 : Nat := 0xff00ff00000000
def s_41 : List Nat := [0x55005500000000, 0x33003300000000, 0xf000f00000000, 0xff00000000]
def g_41 : Nat := 0x15001700000000
def ep_41 : Nat := 0x2000000000000000000000000000400060000000000100012000000000015001400000000
theorem epk_41 : ep_41 = edgePack 0xff00ff00000000 g_41 := by decide +kernel
def bds_41 : List (Nat × List Nat × Nat × Nat) := [(m_15, s_15, 4, g_15)]
theorem kn_41 : KnownBin bds_41 := by
  intro b hb; simp only [bds_41, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_15
theorem sub_41 : ∀ b ∈ bds_41, 0xff00ff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_41, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_41 : ∀ b ∈ bds_41, canon b.1 g_41 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_41, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_41 : Nat → List (Nat × Nat) := fun _ => []
def f_41 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_41 : dagCheckRootsV4 m_41 g_41 ep_41 0 bds_41 (dagTraceF m_41 s_41 4 f_41) (cur_41 0) s_41 4 = true := by decide +kernel
theorem nc_41 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_41 g_41 ep_41 bds_41 0 (dagTraceF m_41 s_41 4 f_41) cur_41 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_41 : LowerBin m_41 s_41 g_41 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_41 kn_41 sub_41 gl_41 rc_41 nc_41

def m_42 : Nat := 0xff00ff0000000000
def s_42 : List Nat := [0x5500550000000000, 0x3300330000000000, 0xf000f0000000000, 0xff0000000000]
def g_42 : Nat := 0x100150000000000
def ep_42 : Nat := 0x1400000000000000000000000000010004000000000001001000000000000100150000000000
theorem epk_42 : ep_42 = edgePack 0xff00ff0000000000 g_42 := by decide +kernel
def bds_42 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 4, g_9)]
theorem kn_42 : KnownBin bds_42 := by
  intro b hb; simp only [bds_42, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_9
theorem sub_42 : ∀ b ∈ bds_42, 0xff00ff0000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_42, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_42 : ∀ b ∈ bds_42, canon b.1 g_42 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_42, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_42 : Nat → List (Nat × Nat) := fun _ => []
def f_42 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_42 : dagCheckRootsV4 m_42 g_42 ep_42 0 bds_42 (dagTraceF m_42 s_42 4 f_42) (cur_42 0) s_42 4 = true := by decide +kernel
theorem nc_42 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_42 g_42 ep_42 bds_42 0 (dagTraceF m_42 s_42 4 f_42) cur_42 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_42 : LowerBin m_42 s_42 g_42 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_42 kn_42 sub_42 gl_42 rc_42 nc_42

def m_43 : Nat := 0xffff
def s_43 : List Nat := [0x5555, 0x3333, 0xf0f, 0xff]
def g_43 : Nat := 0x177f
def ep_43 : Nat := 0x68000000000000060800000000000012200000000000001440
theorem epk_43 : ep_43 = edgePack 0xffff g_43 := by decide +kernel
def bds_43 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 4, g_10), (m_12, s_12, 4, g_12), (m_13, s_13, 4, g_13), (m_14, s_14, 4, g_14)]
theorem kn_43 : KnownBin bds_43 := by
  intro b hb; simp only [bds_43, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_10
  · exact lb_12
  · exact lb_13
  · exact lb_14
theorem sub_43 : ∀ b ∈ bds_43, 0xffff &&& b.1 = b.1 := by intro b hb; simp only [bds_43, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_43 : ∀ b ∈ bds_43, canon b.1 g_43 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_43, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_43_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x943282054007c4f81e130c600c0178ad25a0ac9582a13d8780f01d13a0740e09a2304600b89702c22b00c801 0x3e4d236950b4681233c519d07a1c39201a870c5104a30150e2020090388028140fa736935448ad23564a696515826a1c390e151e0983834201654a60710100681c300c0a204d16694a3464d23078f9227a4135449287128f08c1c290e0d04058c4984b480e200a0d038601824141a06090d4945a46291d108d8728c31360e9707128408c1c3a081b07066846f21377093870ed706e1c2b38138706c102e000f 11 2047 4 15 10 1023 17 131071
def cc_43_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0601d4e068b407430180480200 0xa8a6c2516626b0125a42687125408a1c41681aa6095f2493a4d8522cc8d5e24d284d0e24961143882c0351c0ac41303880f934 9 511 4 15 10 1023 17 131071
def cur_43 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_43_1 (Nat.sub p 32)) (cc_43_0 p) (Nat.blt p 32)
def f_43 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_43 : dagCheckRootsV4 m_43 g_43 ep_43 43 bds_43 (dagTraceF m_43 s_43 6 f_43) (cur_43 0) s_43 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_0 : treeBlockF 0 32 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 43 (dagTraceF m_43 s_43 6 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_1 : treeBlockF 32 43 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 43 (dagTraceF m_43 s_43 6 f_43) cur_43) = true := by decide +kernel
theorem nj_43_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 43 (dagTraceF m_43 s_43 6 f_43) cur_43) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_43_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_43_1 h1 h2)
theorem nc_43 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 43 (dagTraceF m_43 s_43 6 f_43) cur_43) i = true := nj_43_1
theorem lb_43 : LowerBin m_43 s_43 g_43 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_43 kn_43 sub_43 gl_43 rc_43 nc_43

def m_44 : Nat := 0xffff00000000
def s_44 : List Nat := [0x555500000000, 0x333300000000, 0xf0f00000000, 0xff00000000]
def g_44 : Nat := 0x151700000000
def ep_44 : Nat := 0x200000000000004060000000000001012000000000000151400000000
theorem epk_44 : ep_44 = edgePack 0xffff00000000 g_44 := by decide +kernel
def bds_44 : List (Nat × List Nat × Nat × Nat) := [(m_15, s_15, 4, g_15)]
theorem kn_44 : KnownBin bds_44 := by
  intro b hb; simp only [bds_44, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_15
theorem sub_44 : ∀ b ∈ bds_44, 0xffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_44, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_44 : ∀ b ∈ bds_44, canon b.1 g_44 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_44, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_44 : Nat → List (Nat × Nat) := fun _ => []
def f_44 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_44 : dagCheckRootsV4 m_44 g_44 ep_44 0 bds_44 (dagTraceF m_44 s_44 4 f_44) (cur_44 0) s_44 4 = true := by decide +kernel
theorem nc_44 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_44 g_44 ep_44 bds_44 0 (dagTraceF m_44 s_44 4 f_44) cur_44 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_44 : LowerBin m_44 s_44 g_44 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_44 kn_44 sub_44 gl_44 rc_44 nc_44

def m_45 : Nat := 0xffff000000000000
def s_45 : List Nat := [0x5555000000000000, 0x3333000000000000, 0xf0f000000000000, 0xff000000000000]
def g_45 : Nat := 0x115000000000000
def ep_45 : Nat := 0x14000000000000010400000000000001100000000000000115000000000000
theorem epk_45 : ep_45 = edgePack 0xffff000000000000 g_45 := by decide +kernel
def bds_45 : List (Nat × List Nat × Nat × Nat) := [(m_11, s_11, 4, g_11)]
theorem kn_45 : KnownBin bds_45 := by
  intro b hb; simp only [bds_45, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_11
theorem sub_45 : ∀ b ∈ bds_45, 0xffff000000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_45, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_45 : ∀ b ∈ bds_45, canon b.1 g_45 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_45, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_45 : Nat → List (Nat × Nat) := fun _ => []
def f_45 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_45 : dagCheckRootsV4 m_45 g_45 ep_45 0 bds_45 (dagTraceF m_45 s_45 4 f_45) (cur_45 0) s_45 4 = true := by decide +kernel
theorem nc_45 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_45 g_45 ep_45 bds_45 0 (dagTraceF m_45 s_45 4 f_45) cur_45 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_45 : LowerBin m_45 s_45 g_45 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_45 kn_45 sub_45 gl_45 rc_45 nc_45

def m_46 : Nat := 0x5555555555555555
def s_46 : List Nat := [0x1111111111111111, 0x505050505050505, 0x55005500550055, 0x555500005555, 0x55555555]
def g_46 : Nat := 0x115151501551555
def ep_46 : Nat := 0x40004000001400000014000014000000540040010404040100040001101010010010000000000000000000
theorem epk_46 : ep_46 = edgePack 0x5555555555555555 g_46 := by decide +kernel
def bds_46 : List (Nat × List Nat × Nat × Nat) := [(m_23, s_23, 5, g_23), (m_32, s_32, 5, g_32), (m_8, s_8, 4, g_8), (m_34, s_34, 5, g_34)]
theorem kn_46 : KnownBin bds_46 := by
  intro b hb; simp only [bds_46, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_23
  · exact lb_32
  · exact lb_8
  · exact lb_34
theorem sub_46 : ∀ b ∈ bds_46, 0x5555555555555555 &&& b.1 = b.1 := by intro b hb; simp only [bds_46, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_46 : ∀ b ∈ bds_46, canon b.1 g_46 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_46, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_46 : Nat → List (Nat × Nat) := unpackCursorV4 0x9991907b6a686160593c0e01 0x384838386340815c385852343134534433446454423421343838a34f934b73471343384a383a001f 8 255 3 7 11 2047 16 65535
def f_46 : Nat → Nat × Nat := unpackForestF 0x2d3c5a5c15c168e51515a21234368844d05a1801f 4 11
set_option maxHeartbeats 0 in
theorem rc_46 : dagCheckRootsV4 m_46 g_46 ep_46 11 bds_46 (dagTraceF m_46 s_46 6 f_46) (cur_46 0) s_46 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_46 : treeBlockF 0 11 (dagCheckNodeV4 m_46 g_46 ep_46 bds_46 11 (dagTraceF m_46 s_46 6 f_46) cur_46) = true := by decide +kernel
theorem nc_46 : ∀ i, 0 ≤ i → i < 11 → (dagCheckNodeV4 m_46 g_46 ep_46 bds_46 11 (dagTraceF m_46 s_46 6 f_46) cur_46) i = true := fun _ h1 h2 => treeBlockF_at nb_46 h1 h2
theorem lb_46 : LowerBin m_46 s_46 g_46 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_46 kn_46 sub_46 gl_46 rc_46 nc_46

def m_47 : Nat := 0xaaaaaaaaaaaaaaaa
def s_47 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_47 : Nat := 0x20222022a
def ep_47 : Nat := 0x222022800000002000000080000000200200028000000020200020800000002022202200000000000000000
theorem epk_47 : ep_47 = edgePack 0xaaaaaaaaaaaaaaaa g_47 := by decide +kernel
def bds_47 : List (Nat × List Nat × Nat × Nat) := [(m_22, s_22, 7, g_22), (m_17, s_17, 5, g_17), (m_19, s_19, 5, g_19)]
theorem kn_47 : KnownBin bds_47 := by
  intro b hb; simp only [bds_47, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_22
  · exact lb_17
  · exact lb_19
theorem sub_47 : ∀ b ∈ bds_47, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_47, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_47 : ∀ b ∈ bds_47, canon b.1 g_47 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_47, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_47 : Nat → List (Nat × Nat) := fun _ => []
def f_47 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_47 : dagCheckRootsV4 m_47 g_47 ep_47 0 bds_47 (dagTraceF m_47 s_47 7 f_47) (cur_47 0) s_47 7 = true := by decide +kernel
theorem nc_47 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_47 g_47 ep_47 bds_47 0 (dagTraceF m_47 s_47 7 f_47) cur_47 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_47 : LowerBin m_47 s_47 g_47 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_47 kn_47 sub_47 gl_47 rc_47 nc_47

def m_48 : Nat := 0x3333333333333333
def s_48 : List Nat := [0x1111111111111111, 0x303030303030303, 0x33003300330033, 0x333300003333, 0x33333333]
def g_48 : Nat := 0x111111303331333
def ep_48 : Nat := 0x222022000001002000010000010000200300020010000020300020000000000000000000111111000001000
theorem epk_48 : ep_48 = edgePack 0x3333333333333333 g_48 := by decide +kernel
def bds_48 : List (Nat × List Nat × Nat × Nat) := [(m_36, s_36, 6, g_36), (m_24, s_24, 5, g_24), (m_16, s_16, 5, g_16)]
theorem kn_48 : KnownBin bds_48 := by
  intro b hb; simp only [bds_48, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_36
  · exact lb_24
  · exact lb_16
theorem sub_48 : ∀ b ∈ bds_48, 0x3333333333333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_48, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_48 : ∀ b ∈ bds_48, canon b.1 g_48 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_48, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_48 : Nat → List (Nat × Nat) := fun _ => []
def f_48 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_48 : dagCheckRootsV4 m_48 g_48 ep_48 0 bds_48 (dagTraceF m_48 s_48 6 f_48) (cur_48 0) s_48 6 = true := by decide +kernel
theorem nc_48 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_48 g_48 ep_48 bds_48 0 (dagTraceF m_48 s_48 6 f_48) cur_48 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_48 : LowerBin m_48 s_48 g_48 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_48 kn_48 sub_48 gl_48 rc_48 nc_48

def m_49 : Nat := 0xcccccccccccccccc
def s_49 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_49 : Nat := 0x404040044044c
def ep_49 : Nat := 0x40004800000400000004080004000000440048000404040000040800000000000000000004040400440440
theorem epk_49 : ep_49 = edgePack 0xcccccccccccccccc g_49 := by decide +kernel
def bds_49 : List (Nat × List Nat × Nat × Nat) := [(m_18, s_18, 5, g_18), (m_20, s_20, 5, g_20), (m_25, s_25, 5, g_25), (m_35, s_35, 5, g_35)]
theorem kn_49 : KnownBin bds_49 := by
  intro b hb; simp only [bds_49, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_18
  · exact lb_20
  · exact lb_25
  · exact lb_35
theorem sub_49 : ∀ b ∈ bds_49, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_49, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_49 : ∀ b ∈ bds_49, canon b.1 g_49 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_49, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_49 : Nat → List (Nat × Nat) := unpackCursorV4 0xc1 0x3cff2fc7f0c1f 4 15 3 7 7 127 10 1023
def f_49 : Nat → Nat × Nat := unpackForestF 0x1f 1 5
set_option maxHeartbeats 0 in
theorem rc_49 : dagCheckRootsV4 m_49 g_49 ep_49 1 bds_49 (dagTraceF m_49 s_49 6 f_49) (cur_49 0) s_49 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_49 : treeBlockF 0 1 (dagCheckNodeV4 m_49 g_49 ep_49 bds_49 1 (dagTraceF m_49 s_49 6 f_49) cur_49) = true := by decide +kernel
theorem nc_49 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_49 g_49 ep_49 bds_49 1 (dagTraceF m_49 s_49 6 f_49) cur_49) i = true := fun _ h1 h2 => treeBlockF_at nb_49 h1 h2
theorem lb_49 : LowerBin m_49 s_49 g_49 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_49 kn_49 sub_49 gl_49 rc_49 nc_49

def m_50 : Nat := 0xf0f0f0f0f0f0f0f
def s_50 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_50 : Nat := 0x10505070307070f
def ep_50 : Nat := 0x202020800000402000004080004000200040008000000000000000001000002030202000105050400040400
theorem epk_50 : ep_50 = edgePack 0xf0f0f0f0f0f0f0f g_50 := by decide +kernel
def bds_50 : List (Nat × List Nat × Nat × Nat) := [(m_39, s_39, 6, g_39), (m_18, s_18, 5, g_18), (m_21, s_21, 5, g_21), (m_26, s_26, 5, g_26), (m_17, s_17, 5, g_17), (m_0, s_0, 4, g_0), (m_37, s_37, 5, g_37), (m_2, s_2, 4, g_2), (m_7, s_7, 4, g_7)]
theorem kn_50 : KnownBin bds_50 := by
  intro b hb; simp only [bds_50, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_39
  · exact lb_18
  · exact lb_21
  · exact lb_26
  · exact lb_17
  · exact lb_0
  · exact lb_37
  · exact lb_2
  · exact lb_7
theorem sub_50 : ∀ b ∈ bds_50, 0xf0f0f0f0f0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_50, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_50 : ∀ b ∈ bds_50, canon b.1 g_50 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_50, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_50_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x96832d02580cb0095832b02560465276d8e1319c9b2456402c801862b0035e86bc055882ac15580aa055402a805500a9052e919722a2223c40310001 0x124901d25001a05008b4a022d181e25a07095808a4e0229081b23e0688c80495e064568181560125480894a0225180692e01a4b40685601a13805c5f02316c08c5701714c05b5b016d4c08b4b022d2808b46022d0c05a5f01297806a5b01a96806a5709495805a5301294806a4f01a92c06a4a01a91c08a4601a90c0595f09056c2115701654c0894f02252c0894702250c2013f07c4cc0692f00e4b40692b05c4a40692700e4940692301a4840685601a13808b4a01697805a5202292808a460125780595a016558049520225280894601615805c5f01716c05c5701714c05b5a012d4808b4a0229280595f01656c0595701654c0894f02252c0894702250c0393d0544c40585602c5300813c0164e00593401a4c00a23c00e9b0122600445b0069600244f00624c01a4b00681400ed100524c01a0500392401b17806c5d022d7408b550209640d25100e5740794901e5040893a01e4d80385601a1180684401a0f8038160128d00a15001a0500b35a024d5808b4e022d0804a5e0209680725601294808a4a02291806a3e01a8f40894a022518061390144c40685601a13807c5f02316c08c5701f14c07b5f04cd6c1035701ed4c08b4f022d2c08b47022d0c03a5f01e96c03a5701e94c03a4f02292c08a4a00e91c08a4602290c03a3f03c8ec03a370388cc0695f0125780695b01a56806957030558069530125480694f01a52c0694a01a51c0894601a50c0693f0104f80693b01a4dc0693301a4c80685601a1380382600e05807b5e01ed4808b4a022d1808a4a00e91803a3d00e8d40495e01e568079560125480894a0225180393e00e4f40685601f17c07c5b01f15c07c5301ed7c07b5b01ed5c07b53022d3c08b4b022d1c08b4300e97c03a5e00e96c07a5a00e95c03a5600e94c04a5200e93c03a4b02292803a4700e91803a4300e8fc03a3e00e8ec03a3700e8cc0223200e57c0395b00e55c0395300e53c0394b0225280394700e5180394300e4fc0393b00e4dc0393301a1580382e00e07a5034f928d2e413478ecd0e3824f8dc92e2424786890e1623f7e48edf62377c08cded14f79852dc61476f050db813f6304ed831375cc4cd6912f5784ad5c1273a848ce904f35c128cb0472901186a03f09c0dc1602f05009c0301f00405c0001f 15 32767 6 63 11 2047 22 4194303
def cc_50_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x83020428005c4f7005c006b15a816a01984660194164057865c097005b056815a01641560d5804f1c9a926005cf11183c20f002070410004 0xf894034a806928864bd00948452508a466e474c88d824af3f15a7a2ac12549e09f2a1320d25c1a4b4342b06a34746a0e49701d2c06a54074a01a4901d2e372506c2b81a55168902d1200d6b0d0d4199280395c642a0c048178a62d1405e248b051160922d234092b8ac551811a2e15c0d2b01a55150a8291440d0281b17c262f06c5bca8b41b15c362b06c53098a422d7c45abe325fc44b77895ec92986a4f0d4961a924352386a43a0482228ec451bce15f9a2b72455e20a98694f0729a1a52c34a4869470728a1a50dd8a08893b1126ee04bda895b1127502461a158362f05c5d116ba22d542d2485a4111474168d81cae99159072aa985442c23068440d07c788e01d1a0693c322701e4d034981d138072688cd81113603a68074c81a980e094039240d4786c4e01c9a06824344700e8d01c9e06814 14 16383 6 63 11 2047 19 524287
def cc_50_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e48e08c18c08a17897617607607037007006a36814714603873043003003002462402022001c208a061060060003000 0x1b1b30a306016cbe2c15c8c2b12055350ba4b812960352a04a50b84896c4a2d092068240d0895cd10351a561340d4a00e57298a80693cb06bd54d4845a508b46094bd5096a912b04a520d47c1a8f5d09eb31350725b444a41c92aa1210d0ac0f1727a2c06c54078a00e53218a0068540f2b81a56034aa3f1500d8d80f1a01e324c460964d9289801c9e4213007299045001d2e40250902b81256034aa049508e289184f2289a068140d08908912091a06924 12 4095 5 31 11 2047 19 524287
def cc_50_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a09a09a084b8408407a57a07a07437216c36a16a06a06816806806615682f42e02a22a028110c100084004000000000 0x8125a7f2567923e712320495e7e15a7d156049527c13e6d1320685603a487a24479148039440682477348761440681470130743486f1200683c03a34702380684c723487124803a446f2346e1546d1486c1440681c04b5ea13569f25f9e25b9a257952538e2398c15f8b15b87157821537b139039357812f7512b731276b123068560682e0681e69128039246713c08c5d08c5506b5606b5568239542310393d66139039353f13106856068546445806c54582400685405a5c06a5805a5454250 12 4095 5 31 11 2047 20 1048575
def cc_50_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xc9320c8311b16c0b02c0b02669826094650942506358054d0540100388771c0701c0700581004001 0x251a448a4805c880d0b24d1c4eb6c92471385b26cb00346c994a80992261224b928962480d0924ca84a35a926ac0997a452d4825604ca4ee4e5c89881d2d8f25207495b4908345603eb91ad501a2a40a4803c88fc5201ea20341c80270074d229b601f64894d910981fc9c01d34068d90c55012a44294484279064d01a0a40250 10 1023 4 15 10 1023 19 524287
def cc_50_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x9d6274085621407f19ec47909dc27605d417501cc2700dc006f05b816e01b805d457405b096c05b016c05614d610f983810d0408b0200002 0x375908ea20fd3423a281d5d06ab40d5580eaa83d4a07a8c0f4f8229903d2eb7244071780e2e81c4e04884110e8221b5f82eb30440d0781a0e8475e08ea40fd3423a28355a06aac0f5281ea301d3d03a6a0f4bad8910445e068b40d15822290244e078940f118122101c360386b7a0baa81102e3407a680b492ec2e54054a7068074901a2a580440384807492bc2203454ae0895a11013a00244cb40680b490122e01c2c0382807052c526d424504a9c0f508169f58132af2540b498122702c420787d5c0cab41503c260383a07054160a0244cab0880dd62a5a80274ca86894e91017a6dd34505cbd72948132702642b84740b8d81eaf5b95204a9c0950ad89d03d3603a5a0749416925a85e068b40d15acc290244e0589a09130162502c46b208b5811012215503aa606c070b80e168464f06c960d91c23218263fca47a118ef251be223504c660b53c1aa582d47c2286094fc169d82d3704a660b4bf009582d2708a460f13c1a2583447be086090fc1e1d83c37048660f0bef01583c27088460f07c160d82c17a50260991012a248a59a34a207575f8ac81d55a22a20d1581a23034440685c0d07a81aa03454 14 16383 6 63 10 1023 19 524287
def cc_50_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa835502aa05540aa03405235340598080ef49de037526d06d905b00b6006b04d50592624f639c0586cae095032982500c5728ac00b2a160000b0000 0x3a34db04c04b5e04b52de34a05b4604a5e04a52dd24a07a4603a3d03a3505a340495e0595a0595604952dc14ada1460393e0393d0585606a4f06a4b06a4706a4304a3f04a3d04a3b04a3708a3504a330594f0594b05947059430493f0493b04937049330592f0592b05927059230684f0684b06847068430483f0483b04837048330782f0782b07827078230581f0581b058170581304b4fe834be734704b4304a4f05a4b05a4704a4305a3fe523b05a37e32330494f0794b07947049430793fe113b07937df1330792f0592b05927d9123d804605b5a05b5605b4e08b4208a4a08a4605a3e06a3d05939d21310392dd612903925ce121058560684e058260482407a5a07a5607a4e08a4207a3ed12320395e0894a08946d413ece1320692e0692d068560684e03826068160481403a3403934068140681404844cf1440481405924d236003a6cd126005a34d016c0696806964ce1600495ccd1540681c0681406b5f08b5d06b5b06b5706b5506b5304b4f08b4d08b4b08b4708b4504b4305a5f06a5b06a5905a5706a53d525104a4f05a4b05a4704a4305a3f08a3b05a3708a330695f0395d0695b06959069570395506953d31510494f0794b07947049430793f0893b07937089330792f0592b05927cc1230485e0484e0683e068360682e058260681e0681604b4f08b4e04b4d08a4f06a4704a3704a3608a350594f0594b05947059430493f0493b04937049330592b059270784f0684b06847078430483f0483b04837048330782b078270581f0581b058170581306c5504a5e04a5d08a4e08a4204a3e04a3d04a3c04a3205959059510493d0593905935049310592d059250385d0785903855078510483d0783907835048310782d078250593405a5405a34049340783407954079340483406b4708b4304a4f04a4e04a4d08a3f08a3e06a3708a320594fc814b05947c71430593f0693b05937089330592d0892b05927059250784fc604b07847c50430783f0683b06837088330782d0882b07827078250781f0581b05817ba01306b5908b5105b4d08b4506a5a05a5605a4a05a4605a3e08a32049420893a089360592e0692d05829b90210381dc301903815b301108b5e08b5205b4d08b4506a5a05a5605a4a05a460895e0695a06956089520494e0594a059460494205829b80210381dc101903815aa011 15 32767 6 63 11 2047 20 1048575
def cc_50_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xc60b180c213041c103001be0af80be02f80bd06f40bc06e82b222c80b106b44ad02ac271e90313820a1028006cd1b00546150018f0600006 0x7d0a23cc051fc468f91547e8a63c8051f4268fa1247d91a3e4511e6268f31247a11a3c8511fe688fc25402cb63e0591ee298f613c7a8963c4051de278ee344028a60684f00d048ec3440340e01717eae8b75245702e2981ed780b6b605b5303da9544d2e9c6954c346a51a180e97c0b4bc07a5b01d2b81694c0b4a403a4fa4925d109280748f402469f12180e8fc0747a03a359d11a01657c092bd3915b9a8ad4d055e5c2ac05953024a94a053e442971a14a890a3c04519e02860393f01c9f00e4f40b0bed905a6602ba94158d609e280470f81f8380bc0704eed01f0340ebac05c0d02a04b5f025ae812d6c096ae08b55025a9812d3c0969a04b4b025a3822d140968604a5f0252d81295c094a604a4f025258169240948e04a43025208168fc0b47605a3702d1981257c092b604957024a981253c0729a0494b03ca481251c0728a04943024a081e4fc0f2760793703c998164bc0b2560592702c918121580908cd80440262f012d580b48a05a3903ca281e4e40726a04856025af012d740969c04b4202d2c8169440b47a05a3501cae81e564072aa0795103c9e81e4d40908c0884402dad016d58094bc05a5a02d2b0129480b272de13101c96b984a40724adc12102c2b0129780b4ac05a3e7209480e4940b0ac07a5a03d2b00e9340748a07a3e6e9190125780f2b407956024a900e5180728ae213e6e09901e1580748a0495e03cab3804f80f25c07856 14 16383 6 63 11 2047 21 2097151
def cc_50_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e08c18c08a16ee6e06e06e06e06646606415485214c34c04c04c04444024003e13e03e03c13c03c03c03820b70a0005 0x41c512142880495e908ad480558092a51f146858a2c784fa3a27b1c12e8d896b70169540ac0681d0340ac5c9222c470fe1308a026450490076b11934801d2a4609222a4690b1487e0a044c1700d07803a500342e2a0110096a10e250868a829c1120e2790a12c8509441c4f2060a80684c0262f44516a208ac04c52879ad430d5a1669cf534d01d2480e90612473082318309cc144c5b40b4a60568202701a1340d09806845810211b80f45206afe24402cae3ec55200278f4014 12 4095 5 31 11 2047 21 2097151
def cc_50_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x95162ca8b021466c659476405900630531742290414004f433b08e421494500140050014004820b1c2c00a0424108041c102140800104001 0x7688f724c9f91e414551ea25004a4e025210165280b28d2b13d8b09ac5c4b65424a0584a02c23012938094851723a9e11b0161280b08c05b4f02da5816d1c0b68604a429e91d01653c0b2960594a02ca38165180b2872913f9309dc544ddfe2673b12d02c278161280b08e058463781f8c00dddc03eec01702da20169b2664c803a4c03ca60164f00925803a3403426012d78096a53834a02da3012978094a53724a03d2300e8f40746a05a3402cab4cc556422953614602c9f01e4f40b25c0592d02c2d0161580d03a0681501db001ed40074d805a5002d1a0125b2662b00595001c9e2c81500b468b105402d1a01e4d00b248039245782200e9415a0893345e02e2ecc8d76206aa05b4d989a2812978074b207a5201d2880e9400949c05a49025210169066047405a36024af00e574072aa05952024a701e52409284059419789d01e4d80725a0392502c9201a1740d0aa0584d02c250161199a08aac044959244a88e25a6b003b489612c00e91252469251588f8a249c4f1fa28907144850a2498d124a4b90b254920a648c4f1560880684c 14 16383 6 63 11 2047 21 2097151
def cc_50_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xb5f52461bd0a18504282102f697723a89d02e426472f95782bc049aa480e607013231618b005802c016006283001800c00030000 0x1717c0b8b605c5702e29816d4ace69403a5f02d2d816968074ae05a5602d2980e93eca49603a47b192180e8f4092bc05956b00a357c4b80b0be0585a02c2b816158ea09e350470781780e09c0d02a05b5a0252f0169680b4ac04a5202cad00e5580729a0394501c98cf44c00725a0392502c2d0161580d05a0682502e2f81716c0b8ae05c5302dad012d4aba69405a5a01caf80e56c0b2b40395701cab00e54c0729e0394b01ca380e50c0727a039219d09001617c0b0b40585702c2b1cc13c6208e0683d01c0f80e05c074680683c02daa56cd200f4a95a24801d220168d21e2a959148ac0a2012d10074690e14401c9a0129121a288bb044024a201a052ac6c005b4401d365549800f48805a34aa0b64845a2202c953160024ae4c455218288ba0549191c00e8d2122a80393c7a89800e8d0096bc04b5202d2f01694a904954324601d1ed408ea9e46c03a3501d1a4e056a602ad2d14d8c8a280e4f40726ade05a5c02b01a0740d02a04c5202dad016d5a9669a05a5e02d2900e9368e4754223602cad01655a9a29a0585a02c2b01a0740d02a03a34a59a63d88e007469081547a89c00e4d0076a803b4c01da24909320c2a8f512003daf01ed4a90695473460252f0129480748c03a45a311ed148d66e2b52f156960a6c605140727c0393d6e82d2d81580d03a0681501e2f0131480f6b407b5601da74fcd340f4bc07a5201d2500e91a864754223603cad01e5580729d4114d01c9700e4b40f0b40785601c2700e1080d03a06815 13 8191 5 31 11 2047 21 2097151
def cc_50_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xf11bb83ee03712dc03700db076c0db032d0b94a7da9f02646990250594025007e59f416d40db73600a8c2a00984260088422008801240012 0xe9b3004c17f16c024ae5f0552f027804a4401c9201a092ee4b37d25103d26df0914072ba0795901caa81e5440f2920794101c9a81a1740d0aa0784d03c2501e1181108a08844bc8a85e8d6af06ac04a5ebb92d5d8958094a5641397b898c704a5ea242e005a0442b0220f41106a0682d0341281e968074ac03a4501d1f4fc8c8092bc0795a03cab0125480728b1e13e7a89901e1680f0ac0882d01c1281a0740d02a07b5fc11addf8d5c0f6a603a5f03d2d80e95c0f4a603a4501d1fd8c8ec0746f3e233024af5ec55aea27d7412e03c2fb7c168110ae088560441f8220dc1105e038270340adb8d5296698f523801d185c84a0072496d35401d1e4788d2e0250039240262f01f1680f8ac04c5203dad01ed580769c03b4d03d2d01e959ea4931e241b711cdb48c40727a0393501c9480e4840f0b4078560342681a1140728807b5a03dab00e9680f4ad3f23e01d1e812578092a40394601ca280e49ad624a0785a03c2b00e0b40d04a05c5f03e2d81f15c0b8a605b5b03dad01ed580b6a77134bb79a180e97c094bc03a5b01d2d00e95c0f4ac03a5301d2900e93c0749603a4a01d23db09180748603a3faf91f00e8f4072be0395e01cad80e55c072a60595201ca780e52ed42940394701ca300e50c072720393301c9881617c0f0b40785703c2b1e013c7008e2003f01c1780e0b40704e0682501c0f80e05c096bc04b5202d2d0169580747a03a3502cab5a04da9625c0585a02c2b01a056c44a93f23cb30a63d44a0076a961254b20a6470490098bc05c5a02e2b0131480b6b405b5602cad016559ea2931c141b109cd844c40b0b4058560342681a1140b6a54b34a01d2f01694a7e49403a4601d1e8125780b2b405956024a93d452a3e28c0393d02c2d0161580d03a06815 14 16383 6 63 11 2047 21 2097151
def cc_50_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xe24b784dd07740dc07700dc03700dc03292c907240c417004c002fc1bf02ec484ddc927105c406a1da806a0188842801bc030c0c0000c000 0xd0a2f01f174076ba03b5503da6e80d172e4b39f25101cae80e5540f2920794101c9e80e4d40d0ba0685503c2501e11a8c48003a3cca0a4474500094699b150ce1ad668d5b32695983460252f65c96b2c4ac04a5201d2500e919ea47d1d23db309cc904c5c40b4bd0560341681a097202699424cb10aa64c4f1ea2580881401d265148c23c2998f130c809e4749331e48906154c709e01f17f6e8ae07b5fdb1adec8d5c0f6a7b134bd81a380e97c0f4b7af25a01d2bea49580f4a603a4d01d2380e9140747f6a23eb291d80e8de924674423203caf81257b4e2b7a415ad10abe785580f2a60495201ca380e5180728b9d13fca89f6484ef2226f8d1338d09901e17dc20b4088575e02b02211c1107e08837044178220b40704e088250440f81a0741102e0681503daf01ed4b14695873460252f01e9680f4ac04a527a92547c9180747c03a3d01c9e80e4d40f0b4078560341681a094072698a35001d2c3d4942862618912801c92022170078b91f450c392000e5730c2a1421200442e0221300d69e06b4b035a501ad1c0f68c06b4303d2781e91c0d47e06a3703ca781e52c0f28e079430349f81a4ec0d26e069330449582249c0709e0384b01c2380e10c0706e0383301c1580e09c0703e0381b01c0b80e04c078be03c5e01e2d81f168078ae03c5601e298131480f6be07b5a03dab81ed580769e03b4eba1a681e97c0f4b607a5703d2980e93c0749603a4901d2380e90f164838823bc291b80e57c072b60795a01cab80e558072a60393b01c9c80e4c40725e0392e01c9580e49c072474012203c2f81e1680f0ae0785601c2780e1380d09b8404c01c2380e11407084088370441782209c0703e0881d01c0b80e056f42997713c02c9a604910092b97913c 14 16383 6 63 11 2047 21 2097151
def cc_50_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x969683a65fc855944b94460b379d328a2e882e012e002e002b06280624871b921b011b001b00168916800e110e000b060b000b00040e03810086008000800001 0x12d3c0969604b47025a180e53c092960494a01ca3812518092860393f03c9d80e4dc0f2660484f0242501211c0908c8303f2281b81e07c0702e04b4f025a5812d1c0968604a4f0252581291c0948605a3f02d1d8168dc0b4660394f024a580e51c092860393f03c9d80e4dc0f2660392f02c9580e49c0b2460384f0242381210c0d07e0683b0341b81a0cc0b05e0582b02c1381608c0d03e038170340981317c098b604c5702629812d7c096b604b57025a9816d3c0b69605b4702da180e97c074ba04a5b0252d00e95c094ac03a5501d2781e92c0748e07a4301d1f8168f80b47603a3702d198168c8072be0395e01cae81253c0929bc514c024a58125280928fc4146024a2f00510092860493f02c9f0124f77e2780493b0249b8124d77c26804933024990124bc0f25c0492d0242f812168090ae048564102791011c0b07e0583703c1780e09c0903e0481d0240d01205c0902c06815de80a01ed780f6b407b5603da90129780f4b407a560252900e4f4072720393501c9880e4b40724a0785a03c2b0220f41106a0682d0341281e93c0f49607a4703d2180e53c072960394701ca180e4bc072560392701c9181e13c0f0940784703c230220bc1104e0381f01c0b8169180729e0394b01ca380e50c0b09e0584a02c238161180703e0381703e2b012d780f6ac07a5f03d2d81e95c0f4a7bb239dd11c6e48d0072be0395b01cab80e54c072920393501c9780e4ac0724e0392303c2f81e1680f0ae078560341a8220bc1104e0381f01c0b80e9b3504c00396c03cb400e590092c00495cd00aa00e510110a807a4c01d1e4dc8c3382999713c02c9c0164d2422619b23c01d366d49800f479b416cd98b06684f2904818e23801d1a66453007278f513001d2e64c9428e4600395c7a8a86604f0110b804a5e03d2ee8c954094a403a4601d2280e558072aa0794d03ca281e4fa6e2640492d0249281e1680f0ac0681d0340a8164935a47bac235024a70125080726c0393502c9301e1280f08c03c5e03e2e80e978074b203a52d7128eac940072bdaa15d024a70125080726c039350342e80e1540f0940784603d36684990074a807954d409e0124b00749a03a4503cab6845540f28c07945d309f4844c80f25da512d03c2d01e1580d03a0681501d2200e993464b00496cd08ac01e5400728803924 16 65535 7 127 11 2047 21 2097151
def cc_50_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x88008604850285008481848084018106800280006c286b026b006a816a806a0166086600638563806380638063015f873e433414251e25002500240211260022 0xee11800e51358271de04ced922764093b6469d9234ee1a2012973b44a9c912801c927600903a25003924025a781ed2c0f68e04b430252781e92c0f48e04a43f011ff7c8efba46fd723301ca780e538072960394701ca18125080727e0393bd589d00e4dc0726c0393301c9780e4ac0b2540392701c9300e48c0909e0784a03c2381e1191007e4a037eb017f5409c0703e03817e809c00e4d007249d0250e99b07489b0074d003a64e89300164e39e25003924e69a201297007469c912801c92724943986c1cb26c01d32012973944a9c812801c9200f17c078bc07c5d01daff90d74076b603b5701daa80ed4c0969e07b4b03da3812d0c074be03a5ef192e00e96c074b203a5701d2980e94bc24a3d42500252781692c0b48e04a4302d1ff388ec0b46fc723301caf80e578072ba0394f01ca700e52c0729203943024a100e5040727e0393bd489d00e4dc0726c0393301c9780e4ac0b2540392701c9300e48c070be0685d01c2b80e1540909e0784a03c2381e1190e07e490371081781609c0703e038170252781292c0948e04a4301ca781252c0728e0494301c978164ac0724e05923024278121280908e0484602c1781609c0f03e0381701e2f00f148096bc04b5a025ab012d480969c04b4d02d248169040b47a05a3902d1a8168c4092b40495603ca481e5040727a0793901c9a81e4c40b25c059220242d0121580d09a068454301e91c0d407299c214001da7812d2c0968e04b430252781292c0948e04a4302d1f8168ec0b46e05a3301ca781252c0929403947024a301250c0727e0793b01c9b81e4cc0725e0592e02c9580e49c0b24605922024278121280908e04846e181ff040dc0b05e0582703c0f80e05c0969e04b4b025a3812d0c0949e04a4b0252380e90c0b47e05a3b02d1b8168cc0729e0494b01ca381250c0727e0793b01c9b81e4cc0725e0592b01c9381648c0909e0484a024238121190807e4603702c1781609c0f03e03817 16 65535 7 127 11 2047 21 2097151
def cc_50_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xe910e704e700e681e405cd2ec60ebc14ae9bad82a5119d8f9d8095908b1580166d264d404c814c804888488048804684273f27001f101514138302a201030002 0x7b0969cf256638929892465c88f923232012579eb15a7fc558049523d44b91b12d398168c105601a074068154708f14f14000e4b1fb1207f04b11b2387ec8d1091546645300393c01717e15457016d6e1435a838d5805b5301697c04a5e83096e0925a81c95e0325601694c04a5201657dea15b73855c059536c452d881475c44fd671395444cd4e1318084bc0392d8004adfe1297f449c039257e848d1a12101617ce505a02215cc005602211c0883f0220f4088350220bc0682d02209c0682502207c0881701697805a5264c929862460125780595a016558049523d45291f1460161680585601a07406815016d3c05b4b016d2805b47016d1805b4301693c05a4701a8fc06a3701613c0584b01611c0584301a0fc0683b01a0dc068330220ac0882701716804c52016d7c05b5a016d5c05b567ccd3405a5a01657c0595b01655c0595300e535f81416c04ed851375304840585f016168058570161580684d7dc130088370220b40881f02205c0494401a05005a5901694405a490169040395d7a0564039557d45440594d7285140685d01a1540584d0161280584602211408844016d6804a5e01696805a560129494b13100e4b51c12900e494f5121016168058560220f40682d01a095e925a7209597023e3d88c80495e7a0569f21560125491e13e3d44c8e405a0221580882d0220940681d01a05405b5b016d4c04a5e7d0959f323e01657de715b71c55c059535bc4fd4a1337c44a40392501617ce305a02215c088560220fc0682502207c0881701316404c5100ed7803b5d012d3804b4201696405a510168f405a3500e574039550125280394600e4f40393500e4b80592201a1740685501212804846012d3c04b47012d0c04a4f01292c04a4701290c06a3f01a8ec06a3701a8cc0494f01252c0494701250c0593f0164ec059370164cc0592f0164ac0592701648c0384f00e12c0384700e10c0383f00e0ec0383700e0bc0382b00e09c0382300e07c0381b00e05c0381300f17c04c5e00f17404b5f012d6c04b57012d4c03b4f00ed3403b4b00ed1def34500ed0c04a5f01296c04a5701294c03a4f00e92c05a4900e91c03a4300e90405a3f0168ec05a370168cc0395b0125680395900e55c0395600e54c0395100e51c0394600e5140393f00e4ec0393700e4cc0392f00e4b80392b00e49c039230164880485f012168048570121580384f00e1340384a00e11c0384601a115ee0442300fc4e0370160bc0582700e07c0381701249005a487b08e003a344e05000793c7ac4e0079344844c1e923800e8d1e813801e4d004c5f01f16c07c5701314c04b5f016d6c05b57012d4c05b4f7a8d2c05b4779cd0c03a5f01297803a5d00e95c03a5501294c04a5200e93c07a4b6bc92803a4701e91807a4300e8fc05a3b0168e803a370168d807a3300e55c0395600e5540794f01e52da414a01e51c0794601e50c0793f01e4f80593b0164dc079334d44c80492f0124b80492d01217c0785a01e15c0785622c13c4d0470900fc0583701e0bc0382701e07c0681d01e05c0681501f16807c5601ed6807b5600ed1803b45794925d124100e5340394500e4f40393501e1680785601a1340684501293c05a4b01691c04a4300e53c0394b00e51c0394300e4bc0392b00e49c0392301213c0584a01611c058462240bc4b02700e07c0381700e901cd23001a13004b5e016d6805b56012d4805b4e74cd2805b46730d0805a5a016959d124a78891803a3e00e8f40395e012549ae14a00e5180393d00e4e40593800e4d40393400e4c40392d00e4980392500e4900585a0161582303d0160d40682d01a095ad1480164e0039347404a003924 16 65535 7 127 11 2047 22 4194303
def cc_50_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x92bd0b69daf33de48fc8338f251b8b2e2456188c81180218643008600ec8181630005628ac015801d383a006440c80190032002ce028c04040020000 0x4b4b012d1c04b4301292c04a4a01291804a430168ec05a3301253c0494b01251c0494301e4fc0793b01e4dc079330164bc0592901648c0792101213c0484a01211c048468840fe1f0370160bc0781f01e05c04b4f012d2c04b47012d0c04a4b01290c05a3b0168cc0494f01252c0494701e4fc0793b01e4dc079330164bc0592301213c0484a01211c0484625c0fc5b0370160bc0781f01e05c04b4f012d2c04b47012d0c04a4b01292804a4601290c05a3b0168cc0394b00e51c0394300e4fc0393b00e4dc0393300e4bc0392900e48c0392101213c0484a01211c048462580fc5a0370160bc0381f00e05c04b4f012d2c04b47012d0c04a4b01290c05a3b0168cc0494701250c0693f01a4ec0693701a4cc0592f01648c0484f01212c0484701210c0783f01e0ec0783701e0cc0582f01608c0681f01a06c0681701a04c04c5f01316c04c5701314c04b5b012d6804b56016d2c05b4301293c04a4d88c93004a4b01292804a4788891804a4587891004a430128fc05a3e0128f40495f01256c0495701254c0794f01e52c0794701e50c0593f0164e40593301e4c40492f00e4b40492b0124a8079298744a00492701249803925870490049230124840485f012168048570121589504f16411c0583f0120bc0482d0120a8048270120980682586c0900781f01e05c05a5e01696805a560169480495e016568059560125480585a0161580882d0220940681d01a0540594f01652c0594701650c0584f016128058470161180881f02205c05b4600e93c03a4b00e91c03a4301613c0584a01611c0584600e0bc0382701715804b5e016d580595f01656c0595701654e191398604e00393585c4d00585f016168058570161580683502207c08817834d8005a6801298004a5c81495008854012d7805b5d820d5404b5201693405a450128f404a3500e4f4039350164a5381210161680585601a0b40582500e8f003a3401e4d004a4e01290a1113d8404d40392d01e4940584a01611805c5d84c97404a4e01290a1215183c5400392d00e4940685d01612805846016db2063640169520d24c0128f005a5681895405a4601691405a3e82c8f40392d8284a4039254844840585a0161580682d01a096083580129b2062580169420645e01717405b4d814d1405a490169040395d7ac564039558105440685d01a1540584a0161196e254628930f523c8044e003934022091fc1245409020123c46c8c003934 15 32767 6 63 11 2047 22 4194303
def cc_50_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xb8295b5688bc95f8aa0fe5dc4e2b755680a1311aa22c239327008de09bc035886908d201a0134006704c42984130804a5c58f074f00b801000200001 0x1293c04a4b01291c04a4301253c0494b01251c049430164bc0592b01649c0592301213c0484a01211c048460160bc0582701e07c07817012d1803a4f00e92c03a4700e90c0494f01252c0494701250c0392f00e4ac0392700e48c0484f012128048470121180382f00e09c0581f01605c04a4f01291c04a4301253c0494b01251c049430164bc0592b01649c0592301213c0484b01211c0484301a0bc0682b01a09c0682301607c0581b01605c0581301315804b5e01297c04a5b01295c04a530168e6402388fc8d00495f01256c0495701254c079398f84e0039358f44d00592f0164ac0592701648c0485f01216804857012158068358f00d00582f01609c0781f01e05c04c5901314404b4e012d0804a4a00e5740795900e5540795101e4f40793501e4840685d01a1540484a01211804b4f012d1c04b4301293c04a4b01291c04a4301a8fc06a3b01a8dc06a3301213c0484b01211c0484301a0fc0683b01a0dc0683301e0bc0782b01e09c0782301317804b5f012d6c04b57012d4e3a3450129680495f01256c0495701254c0794900e5140793f01e4ec0793701e4cc0792101217c0485a01215c0485601a1163904427c0fc6303701e07c0781701317c05c5b01715c04c53012d7804b53012d4805b4b850d2805b46016d0c05a4f01692e0924a01691c05a4601690c04a3f0128f804a3d01257c0595b01655c0495301e53db614b01e51d821430164fc0793d0164d4059330164bc0392d0164ac0592901649c0392501648d3512101217c0585a01615c0585627813c620470160fc0582f01a0b4058270160941301f01e05c05c5a01715805b5a016d580394d8d8524039456cc5040585a0161580684d01a11403b4f00ed2c03b4700ed0c03a4f00e92c03a4700e90c04a3f0168ec05a370128cc0384f00e11c0483f0160e8058370160d89c02f18009d8113001a13004b52848d2804a5e01696805a5601294807a4e6d492807a4660090803a3d01e8f00395e0165680595600e549b314a8cc5180393d016168058560480b40782501a0740681584492007a3866c4f003a488408e22d1308bc1322c1448a80522c1348a84d22d2440125722b1545e44f2290140284f004b4f016d2c05b47012d0c04a4283c8e80494f01652c0594701250e3113f8c04ee2e1378a04cc0792d01213c0584a01611c0584626c0fc5f03789c07e260170171763535d012d3c05b4b016d1c04b4301290a0e23a00e5763415c8c85462515001253c0594b01651c0494301e4fdb213b01e4dd7e13301e4b40685d01213c0584a01611c058462680fc5e03704007c0781701292c04a4301253c0494b01251c049430164bc0592301213c0484a01211c048460160bc0781f01e05c04b5e012d6804b56012d4804b4e012d3404a5a01295805a4901690405a390168c40394d01e5240394501e5040793d01e4e40793501e4c40592901e4840485a0121580684d01a1149903d1700d620240 15 32767 6 63 11 2047 22 4194303
def cc_50_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x11e79cfbb5916b00c6418c02d124c3893151c2a3803d287418dc31b802bae1fe016a000b 0x12d1c04b4301293c04a4701a8fc06a3701253c0494b01251c049430164fc0593b0164dc059330164ac0592701213c0484b01211c0484301a0fc0683b01a0dc0683301e0ac0782701607c0581b01605c05813012d6804b57012d5804b47012d1a4f34501297c04a5b01295c04a5301293c04a4b01692404a4701290c04a410168ec05a3701257c0495b01255c0495301253c0394d01252c0794901251c0394501250c0494101e4ec079370164bc0592b01649c0592301217c0485d01216804857012158088553281500484f0121340484a01211c0484601a116510440220dc0582f01609c0781f01e05c04b5e012d3805a5901694405a3500e5740795900e5540795101e4d40685d01a1540484d0121280484602211408844016d6805b5601696805a560164e55b13100e4b64e12900e49559121016168058560220f40583501a0b40682501e96807a5600e91407a3e5688c80395e01e5680795600e548039459304f95913201e168078560220b40782501a0740681501317a4f35601297c05a5b01695c04a530169164d23901257c0795b01e55c0495301e5164b13900e4d40792f0164ac0592755c48c0485f3a016808857022158068350220bc0582702207c07817016db20b36081495005a443201520b368016d9005b44012910c7054016d6805b56834d2805b4601292804a4601691404a440168fa0b23d0164e55613100e4b64712900e495531210161680585601a0b40682501e9b1a526000e591a015401e510c60546949a007a6401e9100396c012510c505401e96807a5600e935a824a01e91803a4501e8f95523200e5780395200e5340494a012518079450125124313e54c4c80792e6944b40785a01e1580681d01a05404b5f012d7804b5d012d3c04b4e012d0805a5f92496e0925901695e4825391894404a4f01692c05a4701290c05a3d8548ec05a370168d40795f00e5764515b6905640795700e556441539085440494f01e52c0794701250c0793d6dc4ec0793701e4d40792f0164ac0592754848c0885f01a1740885701a1540484f022134e704a02211cc9046022114c40440220dc0882f01609c0881f01e05c04a4f01292c04a4701290c0494f01252c0494701250c0592f0164ac0592701648c0484f012128048470121180582f01609c0781f01e05c04b4601253c0494b01251c0494301213c0484a01211c0484601e07c07817 15 32767 6 63 11 2047 22 4194303
def cur_50 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_50_18 (Nat.sub p 576)) (cc_50_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_50_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_50_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_50_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_50_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_50_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_50_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_50_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_50_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_50_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_50_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_50_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_50_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_50_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_50_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_50_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_50_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_50_0 p) (Nat.blt p 32)
def f_50 : Nat → Nat × Nat := unpackForestF 0x25108800b4f92dab49c4a64b4732613e92c9c802d2e424b72125391c94c84946422b72115390c9f4845440168f1e2388f11a4784e23c2691e034005a1c72d163908800a4f00525c6c526256bb1295c8cca344a5462627f1313b8bc2644c4de29489161348a4aa4544d229029131338980fc4c05e252a000a4786d2643691a1f07f1024087c1bc369121b2510d92486c1200290e172730b93885c9a0028fdfa8aefd35a83d2ec1e5461027b0813583ca83f4d5a0d498fd25b8291ec144a5fa4b5043587e92bc0917a0468b021517e92b3f44be01478fd12b7fcab3f44a5fa24efe12c7ed1a3f448c01476fb9417dc260028ddf52a2f8a567c51f3e4559f125200a337b9a2bdc1100129ef5a387ac9c3ced2de8470f413879da180252de5492e3b5d71d2e3c4919c74a2eaa3f7551dbbc131d546eec34476d1a3b0951d9468ec02475519baa0bdd504ee3a5073db039e9b1cf4c0e825073c9438e8edcd688e436072136390951c94a0e412871d1980251dbd298de9467041fb84501c106ede9446f49e37a4d1bd028009436e51cb728e1b94680093f6362bb1ad6db34c0d996c6ccb031ad5d8d696c6b476352d354945ac47ad62356a9283545758d4acd413c634adb4a4f9a525ac695a68d2c31a55d9f8bccfb4567d28b1a5598d27ecb35a66ca832cd5996694cb3466592d32c9598d27cc9a4c64c9e31a4ed8d26ec813c6392231c4f18d2660093b61120b12d4189250c223b6192030c5418446ec204c0049bae8d6d81488bfa605fcb62e8d5d7c4a2be2455d0ab2ecd69792a0bb3565d92d2ec9597427cba12e00499ae44a16a696b81285a9a1ada8e56d462b52465ac92ad45280125eb413657da52cc5315f496b214c57d21ac24e561262af94657c970024ad5d69400927561a42b092158290ac1443ae2daa6d81534c0a996c54cb01d715ceb696a7a3a53d1b1d6d294d29a75b4652da61d6d0ceb496a2b4a515a328a8f54546a75a4a5051d2828d94129a75a464fd1e1d690d3b4749e2364ec969d68d0eb2b69b34a4d92526c518eb2b4759574be2f25ed752f68a97a3a4bc9d1d6559296b094a584a9242548e1294687594f49c9e246d11234b89194c48c9e1d652d1b2b48d95646ca32364f91b27a8d92e46c969d65291369089a484592422c8e1134688a12444c2e1d651d028b481456409ad21a9410d2a081356409a72144a1024728123141c9e2044e5022628104e40c2a204108eb28c8013c3c5a21fa8d0fd29878a543e51a1f4490f9288789643c4a61e24f0f1258792343cc921e4510f1028759433bc9e1dcd10eb03e763443ac0b80248c0109e6c34b361a39cc4a4d847672129361199c44f8d82767013e360999b4d28da4946d14a36c261b4518d82466c046004251ac4a4cc4a26a13e330a899ad80cd4c06696c33ca219a580cd2a8661230042394a8f4a546e6294b314a198a12cc508652a3530c0c94a50cc10325292b2fc1714a10cbd05c5282b2ec2e14cd14a64a45323a298a914c4e8a60bc5a0342982914c114ad49a569322b49515a0c8ad054530442ac2214c0e8a76a053b4429d2214c0d8a502600846289289445446b6ac503541ad2f8d696c9b6d84d96c26cb00d695c964a84b2442589412c4906b4a647b5a24ca811ed588f4b447a5623c948d68e48d6a83595f1acad910db0884d8442601acab906550832884193c20c9a0d654c7c4b4402501f12b0f85687c2ac3e13e1ac9c8f2910792903592f1d9a40ec5106b2563a3481ac938d8d206c490382381b11a0d85506c290361441ac918020fc692503323919c9e0cc4e4288b4324580a12f85096c5f8c02f96c17cb005095c5a4b82d244168940b4490284a628b5e159a20ac4d0516a428a5a14ca80a2958512521424113e2c05057c282b62546012936094980282ae2295c114a208a4f045268141530f12f082910414681e2520f0ad07c9403c2ac1e13e0a0a0872d40394b81412f0d92806c57028256193500c9280645402824e14a340bc920525702b468161240acaa05254029288141230041b84c544174ac0b95b089b00449b0172ae0b93f05c998309681d4a00c2560611f0308c8182b40c15605c948020bc1526200827011ad822980112d8023570111d8088cc0d4a202156015ad014540056ac02a5a0152b00a4e4052620213e0040f8048c80102e0001f 10 11
set_option maxHeartbeats 0 in
theorem rc_50 : dagCheckRootsV4 m_50 g_50 ep_50 594 bds_50 (dagTraceF m_50 s_50 8 f_50) (cur_50 0) s_50 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_50_0 : treeBlockF 0 32 (dagCheckNodeV4 m_50 g_50 ep_50 bds_50 594 (dagTraceF m_50 s_50 8 f_50) cur_50) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_50_1 : treeBlockF 32 64 (dagCheckNodeV4 m_50 g_50 ep_50 bds_50 594 (dagTraceF m_50 s_50 8 f_50) cur_50) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_50_2 : treeBlockF 64 96 (dagCheckNodeV4 m_50 g_50 ep_50 bds_50 594 (dagTraceF m_50 s_50 8 f_50) cur_50) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_50_3 : treeBlockF 96 128 (dagCheckNodeV4 m_50 g_50 ep_50 bds_50 594 (dagTraceF m_50 s_50 8 f_50) cur_50) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_50_4 : treeBlockF 128 160 (dagCheckNodeV4 m_50 g_50 ep_50 bds_50 594 (dagTraceF m_50 s_50 8 f_50) cur_50) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_50_5 : treeBlockF 160 192 (dagCheckNodeV4 m_50 g_50 ep_50 bds_50 594 (dagTraceF m_50 s_50 8 f_50) cur_50) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_50_6 : treeBlockF 192 224 (dagCheckNodeV4 m_50 g_50 ep_50 bds_50 594 (dagTraceF m_50 s_50 8 f_50) cur_50) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_50_7 : treeBlockF 224 256 (dagCheckNodeV4 m_50 g_50 ep_50 bds_50 594 (dagTraceF m_50 s_50 8 f_50) cur_50) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_50_8 : treeBlockF 256 288 (dagCheckNodeV4 m_50 g_50 ep_50 bds_50 594 (dagTraceF m_50 s_50 8 f_50) cur_50) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_50_9 : treeBlockF 288 320 (dagCheckNodeV4 m_50 g_50 ep_50 bds_50 594 (dagTraceF m_50 s_50 8 f_50) cur_50) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_50_10 : treeBlockF 320 352 (dagCheckNodeV4 m_50 g_50 ep_50 bds_50 594 (dagTraceF m_50 s_50 8 f_50) cur_50) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_50_11 : treeBlockF 352 384 (dagCheckNodeV4 m_50 g_50 ep_50 bds_50 594 (dagTraceF m_50 s_50 8 f_50) cur_50) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_50_12 : treeBlockF 384 416 (dagCheckNodeV4 m_50 g_50 ep_50 bds_50 594 (dagTraceF m_50 s_50 8 f_50) cur_50) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_50_13 : treeBlockF 416 448 (dagCheckNodeV4 m_50 g_50 ep_50 bds_50 594 (dagTraceF m_50 s_50 8 f_50) cur_50) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_50_14 : treeBlockF 448 480 (dagCheckNodeV4 m_50 g_50 ep_50 bds_50 594 (dagTraceF m_50 s_50 8 f_50) cur_50) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_50_15 : treeBlockF 480 512 (dagCheckNodeV4 m_50 g_50 ep_50 bds_50 594 (dagTraceF m_50 s_50 8 f_50) cur_50) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_50_16 : treeBlockF 512 544 (dagCheckNodeV4 m_50 g_50 ep_50 bds_50 594 (dagTraceF m_50 s_50 8 f_50) cur_50) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_50_17 : treeBlockF 544 576 (dagCheckNodeV4 m_50 g_50 ep_50 bds_50 594 (dagTraceF m_50 s_50 8 f_50) cur_50) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_50_18 : treeBlockF 576 594 (dagCheckNodeV4 m_50 g_50 ep_50 bds_50 594 (dagTraceF m_50 s_50 8 f_50) cur_50) = true := by decide +kernel
theorem nj_50_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_50 g_50 ep_50 bds_50 594 (dagTraceF m_50 s_50 8 f_50) cur_50) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_50_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_50_1 h1 h2)
theorem nj_50_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_50 g_50 ep_50 bds_50 594 (dagTraceF m_50 s_50 8 f_50) cur_50) i = true := block_join nj_50_1 (fun _ h1 h2 => treeBlockF_at nb_50_2 h1 h2)
theorem nj_50_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_50 g_50 ep_50 bds_50 594 (dagTraceF m_50 s_50 8 f_50) cur_50) i = true := block_join nj_50_2 (fun _ h1 h2 => treeBlockF_at nb_50_3 h1 h2)
theorem nj_50_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_50 g_50 ep_50 bds_50 594 (dagTraceF m_50 s_50 8 f_50) cur_50) i = true := block_join nj_50_3 (fun _ h1 h2 => treeBlockF_at nb_50_4 h1 h2)
theorem nj_50_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_50 g_50 ep_50 bds_50 594 (dagTraceF m_50 s_50 8 f_50) cur_50) i = true := block_join nj_50_4 (fun _ h1 h2 => treeBlockF_at nb_50_5 h1 h2)
theorem nj_50_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_50 g_50 ep_50 bds_50 594 (dagTraceF m_50 s_50 8 f_50) cur_50) i = true := block_join nj_50_5 (fun _ h1 h2 => treeBlockF_at nb_50_6 h1 h2)
theorem nj_50_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_50 g_50 ep_50 bds_50 594 (dagTraceF m_50 s_50 8 f_50) cur_50) i = true := block_join nj_50_6 (fun _ h1 h2 => treeBlockF_at nb_50_7 h1 h2)
theorem nj_50_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_50 g_50 ep_50 bds_50 594 (dagTraceF m_50 s_50 8 f_50) cur_50) i = true := block_join nj_50_7 (fun _ h1 h2 => treeBlockF_at nb_50_8 h1 h2)
theorem nj_50_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_50 g_50 ep_50 bds_50 594 (dagTraceF m_50 s_50 8 f_50) cur_50) i = true := block_join nj_50_8 (fun _ h1 h2 => treeBlockF_at nb_50_9 h1 h2)
theorem nj_50_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_50 g_50 ep_50 bds_50 594 (dagTraceF m_50 s_50 8 f_50) cur_50) i = true := block_join nj_50_9 (fun _ h1 h2 => treeBlockF_at nb_50_10 h1 h2)
theorem nj_50_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_50 g_50 ep_50 bds_50 594 (dagTraceF m_50 s_50 8 f_50) cur_50) i = true := block_join nj_50_10 (fun _ h1 h2 => treeBlockF_at nb_50_11 h1 h2)
theorem nj_50_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_50 g_50 ep_50 bds_50 594 (dagTraceF m_50 s_50 8 f_50) cur_50) i = true := block_join nj_50_11 (fun _ h1 h2 => treeBlockF_at nb_50_12 h1 h2)
theorem nj_50_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_50 g_50 ep_50 bds_50 594 (dagTraceF m_50 s_50 8 f_50) cur_50) i = true := block_join nj_50_12 (fun _ h1 h2 => treeBlockF_at nb_50_13 h1 h2)
theorem nj_50_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_50 g_50 ep_50 bds_50 594 (dagTraceF m_50 s_50 8 f_50) cur_50) i = true := block_join nj_50_13 (fun _ h1 h2 => treeBlockF_at nb_50_14 h1 h2)
theorem nj_50_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_50 g_50 ep_50 bds_50 594 (dagTraceF m_50 s_50 8 f_50) cur_50) i = true := block_join nj_50_14 (fun _ h1 h2 => treeBlockF_at nb_50_15 h1 h2)
theorem nj_50_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_50 g_50 ep_50 bds_50 594 (dagTraceF m_50 s_50 8 f_50) cur_50) i = true := block_join nj_50_15 (fun _ h1 h2 => treeBlockF_at nb_50_16 h1 h2)
theorem nj_50_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_50 g_50 ep_50 bds_50 594 (dagTraceF m_50 s_50 8 f_50) cur_50) i = true := block_join nj_50_16 (fun _ h1 h2 => treeBlockF_at nb_50_17 h1 h2)
theorem nj_50_18 : ∀ i, 0 ≤ i → i < 594 → (dagCheckNodeV4 m_50 g_50 ep_50 bds_50 594 (dagTraceF m_50 s_50 8 f_50) cur_50) i = true := block_join nj_50_17 (fun _ h1 h2 => treeBlockF_at nb_50_18 h1 h2)
theorem nc_50 : ∀ i, 0 ≤ i → i < 594 → (dagCheckNodeV4 m_50 g_50 ep_50 bds_50 594 (dagTraceF m_50 s_50 8 f_50) cur_50) i = true := nj_50_18
theorem lb_50 : LowerBin m_50 s_50 g_50 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_50 kn_50 sub_50 gl_50 rc_50 nc_50

def m_51 : Nat := 0xf0f0f0f0f0f0f0f0
def s_51 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_51 : Nat := 0x10101000701070
def ep_51 : Nat := 0x60006000001000000010000010000000700060000000000000000000101010002010200010101000401040
theorem epk_51 : ep_51 = edgePack 0xf0f0f0f0f0f0f0f0 g_51 := by decide +kernel
def bds_51 : List (Nat × List Nat × Nat × Nat) := [(m_27, s_27, 5, g_27), (m_38, s_38, 5, g_38), (m_5, s_5, 4, g_5), (m_28, s_28, 5, g_28)]
theorem kn_51 : KnownBin bds_51 := by
  intro b hb; simp only [bds_51, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_27
  · exact lb_38
  · exact lb_5
  · exact lb_28
theorem sub_51 : ∀ b ∈ bds_51, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_51, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_51 : ∀ b ∈ bds_51, canon b.1 g_51 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_51, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_51 : Nat → List (Nat × Nat) := unpackCursorV4 0x9991898164606052503b0e01 0x3948393853404340334082503950705052404040345439302038a34f934b6347134339423932001f 8 255 3 7 11 2047 16 65535
def f_51 : Nat → Nat × Nat := unpackForestF 0xb4f2d2fa50e140b47890204051510382d0c01f 3 11
set_option maxHeartbeats 0 in
theorem rc_51 : dagCheckRootsV4 m_51 g_51 ep_51 11 bds_51 (dagTraceF m_51 s_51 6 f_51) (cur_51 0) s_51 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_51 : treeBlockF 0 11 (dagCheckNodeV4 m_51 g_51 ep_51 bds_51 11 (dagTraceF m_51 s_51 6 f_51) cur_51) = true := by decide +kernel
theorem nc_51 : ∀ i, 0 ≤ i → i < 11 → (dagCheckNodeV4 m_51 g_51 ep_51 bds_51 11 (dagTraceF m_51 s_51 6 f_51) cur_51) i = true := fun _ h1 h2 => treeBlockF_at nb_51 h1 h2
theorem lb_51 : LowerBin m_51 s_51 g_51 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_51 kn_51 sub_51 gl_51 rc_51 nc_51

def m_52 : Nat := 0xff00ff00ff00ff
def s_52 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_52 : Nat := 0x1500170077007f
def ep_52 : Nat := 0x62006800000002000000080000000000000000000400060000000800100012002200200015001400440040
theorem epk_52 : ep_52 = edgePack 0xff00ff00ff00ff g_52 := by decide +kernel
def bds_52 : List (Nat × List Nat × Nat × Nat) := [(m_29, s_29, 7, g_29), (m_20, s_20, 5, g_20), (m_21, s_21, 5, g_21)]
theorem kn_52 : KnownBin bds_52 := by
  intro b hb; simp only [bds_52, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_29
  · exact lb_20
  · exact lb_21
theorem sub_52 : ∀ b ∈ bds_52, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_52, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_52 : ∀ b ∈ bds_52, canon b.1 g_52 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_52, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_52 : Nat → List (Nat × Nat) := fun _ => []
def f_52 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_52 : dagCheckRootsV4 m_52 g_52 ep_52 0 bds_52 (dagTraceF m_52 s_52 7 f_52) (cur_52 0) s_52 7 = true := by decide +kernel
theorem nc_52 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_52 g_52 ep_52 bds_52 0 (dagTraceF m_52 s_52 7 f_52) cur_52 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_52 : LowerBin m_52 s_52 g_52 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_52 kn_52 sub_52 gl_52 rc_52 nc_52

def m_53 : Nat := 0xff00ff00ff00ff00
def s_53 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_53 : Nat := 0x100150003001700
def ep_53 : Nat := 0x200020000001400000014000000000000000000010004000300060001001000030012000100150000001400
theorem epk_53 : ep_53 = edgePack 0xff00ff00ff00ff00 g_53 := by decide +kernel
def bds_53 : List (Nat × List Nat × Nat × Nat) := [(m_30, s_30, 5, g_30), (m_40, s_40, 5, g_40), (m_8, s_8, 4, g_8), (m_42, s_42, 5, g_42)]
theorem kn_53 : KnownBin bds_53 := by
  intro b hb; simp only [bds_53, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_30
  · exact lb_40
  · exact lb_8
  · exact lb_42
theorem sub_53 : ∀ b ∈ bds_53, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_53, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_53 : ∀ b ∈ bds_53, canon b.1 g_53 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_53, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_53 : Nat → List (Nat × Nat) := unpackCursorV4 0x9991898164606052503b0e01 0x3838382852404230845032307140384053404130334421283820a23f923b6237123338323822001f 8 255 3 7 11 2047 16 65535
def f_53 : Nat → Nat × Nat := unpackForestF 0xa3f28efc50e500a378d021304d1112828cc01f 3 11
set_option maxHeartbeats 0 in
theorem rc_53 : dagCheckRootsV4 m_53 g_53 ep_53 11 bds_53 (dagTraceF m_53 s_53 6 f_53) (cur_53 0) s_53 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_53 : treeBlockF 0 11 (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 11 (dagTraceF m_53 s_53 6 f_53) cur_53) = true := by decide +kernel
theorem nc_53 : ∀ i, 0 ≤ i → i < 11 → (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 11 (dagTraceF m_53 s_53 6 f_53) cur_53) i = true := fun _ h1 h2 => treeBlockF_at nb_53 h1 h2
theorem lb_53 : LowerBin m_53 s_53 g_53 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_53 kn_53 sub_53 gl_53 rc_53 nc_53

def m_54 : Nat := 0xffff0000ffff
def s_54 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_54 : Nat := 0x15170000177f
def ep_54 : Nat := 0x26800000000000000000000000200000068000004060000060800001012000012200000151400001440
theorem epk_54 : ep_54 = edgePack 0xffff0000ffff g_54 := by decide +kernel
def bds_54 : List (Nat × List Nat × Nat × Nat) := [(m_22, s_22, 7, g_22), (m_29, s_29, 7, g_29), (m_43, s_43, 7, g_43), (m_26, s_26, 5, g_26), (m_27, s_27, 5, g_27), (m_24, s_24, 5, g_24), (m_30, s_30, 5, g_30), (m_25, s_25, 5, g_25), (m_44, s_44, 5, g_44), (m_1, s_1, 4, g_1), (m_2, s_2, 4, g_2), (m_15, s_15, 4, g_15), (m_4, s_4, 4, g_4), (m_5, s_5, 4, g_5), (m_12, s_12, 4, g_12), (m_13, s_13, 4, g_13), (m_14, s_14, 4, g_14), (m_3, s_3, 4, g_3), (m_10, s_10, 4, g_10)]
theorem kn_54 : KnownBin bds_54 := by
  intro b hb; simp only [bds_54, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_22
  · exact lb_29
  · exact lb_43
  · exact lb_26
  · exact lb_27
  · exact lb_24
  · exact lb_30
  · exact lb_25
  · exact lb_44
  · exact lb_1
  · exact lb_2
  · exact lb_15
  · exact lb_4
  · exact lb_5
  · exact lb_12
  · exact lb_13
  · exact lb_14
  · exact lb_3
  · exact lb_10
theorem sub_54 : ∀ b ∈ bds_54, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_54, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_54 : ∀ b ∈ bds_54, canon b.1 g_54 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_54, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_54_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x9f0335266a04c449317230e2c6bca47318d2517ca27614b0e9601261a4c0441687050429e0a3c007800f001d043886662cbc415881b4014880298001 0x6c50012da01f35800e9b00da600789500695801a4800885802208006a400128c0069400221001c35801ed4003b4c036d2003b44012d001b25403692003a4401a4800882001ad0006a400328c003b5c012d6003b54032d4005b48032d0003a5c0369401924401a50006920022100088200ad1a8284660331782745a0911580cc5208cda822366084d682035601ad3806b4d01a9a806a5201a8c806a300225a8089520224c80893001a1a81d0660681780685a060158068520361380684d0121300d83e00e0e80683900e0e00683201a0c40683002ad6803b5600ed3807b4202a9680aa5600e91803a4500e8f80da3d02a5680a85a02ad2c0ab4700e92c03a4700e8fc03a3b00e8dc03a3301252c0694a01a51c0a94601a4fc0493b01a4dc0493300e4bc0392e01a4b40a84a02ad2c0ab4700e92c03a4700e8fc03a3b00e8dc03a3302a5280484b0221280884702a1180883f0120ec088370120cc0382f00e0b80882d02b16c0ac5700ed6c0ab5a00ed5c03b5600ed3c03b4e00ed2c05b4a00ed1c03b4600ed0c07b4200e96c0aa5a00e95c03a5600e93c03a4b05892803a4700e91803a4300e8fc03a3e00e8f40a95a00e4881512002a168038220500800d06401e1700585401e1300484802611004840044150080440160d01036c012d8006a600225800f06c0121a0058640121800c05401e13005844012d7004c5002097004a5001a5400885001317805b5d01ed6405b5501ed440d349030d1404a5901292404a4502097004a5001a540088500128e0069380220e00a34f024d2c07347018d0c04a4b01291c04a430128fc04a3b0128dc04a3301ed2c07b4701292c04a470128fc04a3b0128dc04a33016d2c05b4701292c04a470128fc04a3b0128dc04a3304916c0e457012d6c04b57012d3c04b4b012d1c04b430121740485b0121680485702c158048550141500484f01e1380484d0101300484b012128048470161180484500c110048430121080483f0120f80483d0120b40481d62516d7e4575e8d6d6f35759cd3d5e34b51cd1d303434949691b2424448c90415a3c8508e013201a16cd405a33c15c8905620013c7004e01a12c6f04a18811c5e04601a10c4d0420f40fc2d03e01a0ec2c03a05c0dc1303601a0cc02032fb8d2fd5347f4092fb7247ea48ff9523bdfc8df53233d0452f3313bbac4cedb12ba3848e7204b96c0ee030337a80ad8d02300404c0001f 15 32767 6 63 11 2047 22 4194303
def cc_54_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc22e7a49e02549940624b890224081220407e0df417c05ec16c3dac162251db2a749842600980230c6c81b006c019085050e182450024000 0x4035c096a0fcd10652e04a58074a812940652605a440d280221006e354c4661b8b52d1586db54a366196bc36d6a49ab0cb520d69c1ad34353506a52094841a90044b5089520928422500343545066820bc1a169f02b068520d0941a12434240d846090841a10424200d8360d06a0e0d199aa04b48786881e9702d2a07a4c0949026910252004a58096d0d0d9191a23a26c094d016990253007a4c0b4881a580443004c5e706bad0d55b92f04a5d09492128e82d1b1125c0d2a022140251804a5009478d5169a22b3335a646ac12d3825a684a5a5e4acc4938252687a3e09472128c8251884a300f4a0131782dae87b590b6aa1ed44252c84a4909474bc8d9da2db9457096b612d6825abb63560969e12d2c25a504b476068c12d0c252d84a5a094aeb8958252787a4e0949612928252385a460948612908251f84a3e0947a2b16c562b83b5b076ae0ed3c1da583b47076861a9681d190895a072640e16c1c2d03857150ac0e13c3c270384b070940e11c2c2303843070840e0dc1c1b038350705a0e0743518089303e0c8120f152360cc60520d81a8e0449c1c05c0b0a8120f0341c0d8340b060995a1282e06a301126012130341c068300d4c0225801c34068603c0a8120f0351c08938090981a0e0341806b50196801a94044a8038580d0a06c130c8220483c 14 16383 6 63 11 2047 19 524287
def cc_54_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x998648792023c38f0210b8305f857429d007401d007011b43622d6885220ca02c189082010608180054313083850d043400d001090400004 0x2e2d89c5a0b8ae171582dad89b5a0b6ae16d582da785b4e0b69a2696c4d2b85a4f0749a1692c252485a470748a1690c252085a3fc247a168ec2d1b85a350b466265682c9960130130b4160caf81858064090980e110241e0683815068120c2982a5c044070696d1b03e3006a60112c1681b01c34038640d0c15c150241e03834074b81314299ae07b500d2a022140362f07b590f6921ed141d2e84a59074aa12946c124d7245a66b81ed4034a8088500f4981a4a0441407b4b0f68e1ed0ea927d424ba448f4490c3d1f87a3b0f46e1e8cc3da587b47094961291c251f84a3b0946e128cc3da587b47074960e91c1d1f83a3b0746e0e8cc3e2d87c57ba6b764d5c3da787b4b0f68e1ed0c342e8685b0d0b41a15eb02b06855a00a81a13c3c270684d0d07e120f8341ecf03c0d0760e0e8341b838360d06b380d03419848320d05a1a0743530089600d0d01a182382a03834196801a94044a8068580d0a110131f822038340d4c0225801c32460540d4a022541282e05858070a81a142102605844098a01a540442806950110a120db025b047354074c918950251844354096910cd103d2e422540749812921292204a4009680128c034a008840 14 16383 6 63 11 2047 19 524287
def cc_54_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xfe03d88ed27b40e4278c1d82f600d50f501d307481d10708fa76e29d861218086020c37e15e067021ac5622588061056093490a0c1450014 0x3e2f7f35e0f6ba1ed27f12ef62550747a0e8d43e2f06b590f6920e974252c83a55094a21e8f7a91af3354096900ed103d2e7b2540f49812920552204a400d6901f1a3b2327936c076d00ed903db072244094700e8d034b008860b86b81a540442804a5009478128c03d287745aec8ac1ed6ba9ab7434e0f69bcc96b912b07a4e0f49a1e8f8251c87a3209462128c03e2d87c5a0f8aff51583dad87b5a0f6aff0d5835a786b4e0d69be896fc12b87a4f0f49a1e92c3d23f12450f4861e8fc1d1e87a3b094721e8dc1d1a87a33094621716c2e2b89b5b136ae16d3c2da585b470b6861a9682d210895a0b2841616c2c2d05857130ac1611c2c23058450b07e120f82c1d8383a0b06e0e0d82c19848320b05a16074352008940ca0c81e13369b60db60d80d81a90044a00785c0d0901a1003530089600b0d01a183202a0784c0d490225201c2604848190880e102001e038340d490225203c2e068480d0801b1406da006a50112a01616034280784c7e078640d0362807c68ca8b016db065b0643540d2b01a4c0442c08830dcad5ad59b5235694660d8bc1b17741ae8db59486aa36d4739a6e63450d4d41a908352006a32112d42250844a0089320d0d58c198642f0685d0f0b8321382c25068490b0901a1083420868407c07c1a0e8c01b06832138b4171584dad09b560b69c32d34252484a410b46c168d44cad0985a0b69616d1c4d2589a470b47e168ec2d1b85a330d2961a52834a3899460b27e164f8349e8692f0d2561a49c34918984a0b69616d1c4d2589a470b47e168ec2d1b85a33132941e12c4425088471308c160fc2c1f0883d1105e1e0ac441387823 14 16383 6 63 11 2047 19 524287
def cc_54_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c066c19a0638c8e02206850e14084061008305dcc7605c457101c407005b436d01a445f292174218f843620b882e00ac329089050090000 0x4a4803b5c04c5005c6c07c6004b6803b649f3549e26c04a689d26404a609c25406928088289745406b5404b44952549224003a3406c500695008850973409534003c6c9a46803c64994609845407b6805b649635404a6803a6494254912308f23403b5c9235004a588e2548c2448f24003b5004a508e23404c508c234069500885005c6c07c6003b6c04b60913449026c04a688d26404a608b25406c5ece35f05b5dcc35b07b59c935705b55c235307b51ba345b925f03a5db725b04a59b425703a55ad25304a51a5245a023f9b23b932378a23306a60089600686806860830540584406a600896005864820540cb4006a50089500685806850058444403c1b03406a50089502505c0385803854048504303c0383406c50069500885006950088508446c07c608345405b64823540cd6a885660cc6a8746606c5e06c5d0cb5d863550cb4d0db49853450cb4106a6a06a5206a5006a320896a0795208950089320686a810660685a06859068580c8560685206851068500c84606845058444103e0683a1a03606832 14 16383 6 63 11 2047 20 1048575
def cc_54_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xb20b01b00ae18d18258017847807426866616606036005e15834694604604604414214204011f11e01c11a118100c000 0xbc050bc15007c5e06c5907c5206c5106c50c134e07b49bf34207b41be25d98255a423d96235bd15206950bb0520885004c6c06c58b826803a64ab254b2244b836c04b6003a644625403a5cb325004d6c1f46cb636cb536003a5cb12508f234b3350b225caf2348f24004a58af254aa24404b68b1364a935403a6c06a54b024cae2440692808828aa234a7050a715004c5e06c5904c5206c5104c50ac35d98355ab24e04a49a924204a419f23a94236a815206950a60520885004b4803a5c03c5007c6805c64a4454a336c03b68a236403b60a135403a6c04a600693808838 12 4095 5 31 11 2047 20 1048575
def cc_54_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x89444820510018003b29d04e80730b7155eea454b3a314fce49b1f28f0468834018109184802210e187003421430148080040001 0x6a48089480785c058540384c06848df0440384006a38089380484c038440483c06838dd0340483003844db568d8340da05c0385803854068500784c058440483c038340483cd7034d7344d84540483c06838d603404830de34fdc34bd9347d5343068550684f0784e0684b0584a068470584606843068420683f0483e0683b0383a068370383606833048320682d0681d06a5808958068588404c0584406d6006a600896006868068608304c6404406a5808958048584803c0383406d6006a600896006868068604703c1e03406d6ed346d0cc696b4650cc61d2455d136d0db69283650db61d035506a5806a4206a3208958089420893206859068588104e0684a63046068424503e0683a1d0360683207c6c06c58cd36805b64c1354c8344cd46c07c6005b648235405b5cc735007d6c6546c05b5cc6350cb26cca2608f234c835cc7250c42348f24007b58c4354c034407c68c6464bf45405b6c06b54c5238c32340693808838c0234 13 8191 5 31 11 2047 20 1048575
def cc_54_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc4b643d903448c047000bc12ec1bb02e42b60e9908099ec57a05e807809b8a5c49643590144840450003c10ec13b00e42360c9900098000 0xf49c06a4207d1f01a8c81b27c089320349681a4a80d24c0892508c9201a1540d09a0584a02c2301a114130880581a03da83d8551ea288fc14a7b0a301a0f40d06a0682d0341281a0740d02a06a5a7e92b01e9380d4840895a7a0ab0124f8092640692d0349501a4981124afb1240342681a1140d07a068350262801ed41f20b80983405ca201e9000926004a507b0aa3d45100f8bc07b490252c812945f048af715a03c993d0488110ba08855044228220f40b074058360441a8260d00f8b60cc57819adbfcd5c0f69e0cb4b065a381ed0dfc4b407a427d11901e56c112b408957798ab0224fc1b27c0793b0449b81e4cc112640892d0342d82215c0f09e0884d034258161281108e058460442297c1101107e0683b0441b81a0cc0d0360581a0352001e5700f298049400541a00e170074b8e7044781b6012d800d4c0ef16c024b039855019298ee06c0343002a0d01d49c06a420251f0128c81929c089420349681a4a80d24c0892508c9201a1540d07a0383a01c1b01a0d4150680381a02528390551c6288ea14a720a301a0f40d06a0682d0341281a0740d02a06a5a7592b0128f8094640895a710ab01e5380f2840692d0349501a4981124ae91240342681a1140d07a0683502628012941ce0b80a82405ca201e8c00928007b50720aa38c510098bc07b5903da8b98d1409492e515a71099012488110ba08855044228220b407054038260441282a091e28b6ed457025ad836d5c1b69e04b4b06da3812d0dd84b4e82420251901256c112b408957708ab02253c1929c0494b044a381250c112840892d0342d82215c1109e0684b0442381a10c0907e0883d0341d80e0e81106e038360441a8500d00d0360381a 14 16383 6 63 11 2047 21 2097151
def cc_54_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xf913e01e8430a6bd16f01bc02e82b02ac00ac12ac19b41d667501bc66f01a4667097895d057405c055864448c9212803450c043000a0800a 0x4c5003da847c170130680e9440362f01ed24094b204a518f122c745680f264eb1220342e81a1540d08a0683d02c1d0160d80d06a0983403e2d83b15e486b72035703da783ad2c1d68e07b430352d81a9680d4af1c2560351f83e8f80d47606a370351981a8ca0c2b4079427409901a4a80d0b6068570342781a1340d0960584a034238161180d08a600440341f81a0ec0d06e06833034158160a80f4b807a4c02520022500150680385c01d2e454512326d804b608c136012982284a80ea4c044b045c1b00d0c00a834026280129422a0b80a82407ca20131780f6b207b518a1a2812926262b4fd1320249101a1740d0aa068450341680e0a80704c068250541246916e2c8ae04b5b07dab83ed3c096960fb47025a181296c0d4b406a578912b01a93c1d49c04a4b0352381290c0d4850515a7d0a10124c80d2540685b0342b81a13c0d09606847034218120fc0d07a0683b01c1d01a0dc0706c068350a81a01a0ac0705406a48044a404a510130a8068488802201a8e011270129340542201a0e21c0680585401c1a4315a21468006a50094ae022540070b00385402c2200e0d212069093448522a01a8c009278049300341c4200d01f47c06a3203ca701e5081b27c089320349681a4a80d24c089250949201a1540d09a0584a02c2301a114130880582a0752701a9081929c089420249f0124c80d25a0692a0349302249425248068550341e80e0e80706c068350541a00e0aa1e69f0d34b859a3c1cd0e0c48505232044a78325381129608947044a18225081127e0d93e0449d8224dc1126608932044968221541109e0684b0442502211c1308c068430441f81a0ec11074088370541b01a0cc0d4600494c0249e0124c0130a80584c02dae3e4112048d807c60035304045b00f2c0f815406c9e4001b00d0c009844 14 16383 6 63 11 2047 21 2097151
def cc_54_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xa60e980a5067489c066829a026809a0268092224809105f1551ad4404b192c045190c23a24e413900e0132184a00d143010c002820028000 0x13d05c4702a2301127a4693e34403530022582780d8068684683201a181160a80483c9d22a0120f2664948e2469c11f4dc8ca5029536132848254d40ca666880cb4d065a5032d181b68b343449912d2349580749c05a4a02d2300e9080947c03a3a01d1b0128ca4e2b407942024994201680f084048320662e833168198ac0dc559fa2a032daa766cc0cb5e065ae836d381969b2626a03d290129080946406a30838b501e5480928404932044983541a9140cc0785e02c2d0161580f0a40484e01c2500e118090840483e0641e8120f019074068390341c0320da7206b310340241901a0c40906006a4808d22022520130a8068489782201a8e023468089380542201a0e25a0680585401c1a4ad5a25268011a5c03528022540070b00385402c2200e0d2500692834494a2a0128f009460089300341c49c0d25c69f2c34b951a3c98d0c0d49e0ea4e0352581a91c0d48606a420351f83e8f80d47606a370351981a8c9fc284ec1320349501a1540d09e0684b0342501a11c1308c068430341f81a0ec0d074068370541b01a0cc0949804a3c025180224c0130a80584c02dae47c512468d807c609113601a9823c4a80fa3c044b04841b00d0c009844 14 16383 6 63 11 2047 21 2097151
def cc_54_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xbdc2c0db00294b9e1e74195223878d061487f19f427719c467005c007001c007001c0062398415a1c8f723008421f087421b086c0180c018 0xdc6ab2a330331781b8ba0dc5506629036daac86cd6335606daa832d381969b2c26a075290129081b47406a38868b5032548092840d93a0449c3701a9360cc0785e02c2d0161580f0a40484e06c26812130070940384610822858110090840483e06c1e8120f01b074068390341c0360dac406b5f0340241901a0c4090612b268035204305a011280db0683b82e016151340980684804c2201a1006a0780383403530022582b80d80386801c3201a181300a87604c02c220d00f0070680cb40a702e00e1500f098098441981e00e0d0094a00db60ac8360161912c0a94d04c01c220c80f0070680cb40a602e00e150e6098058440241e02a0d00f4a00cb60ab03600e191280a94b04c01c221c80f00b06944340a98a800e160070a80584401c1a0161100706943340a992800e160070a80584401c1a01b1700969807b4001d2601290284460038544d22d53d15a9c6b54d356025a681ad240968a06b41a612d52c9580749a04a4901d228129068246140340a48320941700f098048440241e00e0d2baad55b566ad2355611981b8bc0dc5dab9b5554d98196bc0cb5d065a7036d24196840db419f9a04a89aaa84a406a500752103e8ca162d552152044a80325081b264d906a4983354417aa00bb4a05c01c2d01a164070b0038561202a80e152900a4068510342801e1390c09a7104c02c25016118cc08a0584403c210120f89607a3003c01c1d00e0d84006a03834024194e00f28c068038449b01a00e1126a0693823c025185041500907937034065ad4f8d5a8a69c0cb4d9492d510908094650a15aa18a10124c9b00b491056a102700e1280708d400420241f0320f4090780c83a0641b4e80d66806804832 14 16383 6 63 11 2047 21 2097151
def cc_54_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x82550401f453e4168d0d005866af855e82b8156c12d415612ac014e29f6a3e807814de49b8137006e00b890b30160027143c484cb090212002400012 0x19adc0cc59c39b6836da6b66ca0db61b69a6d60d170c4c406a60075214588cb082c408960064a13b44cb060dd8206dc08360161a80d0d20586802c331ac1940b0c97f0620343081a181a40aaba05403c27220134fa0980584a02c231a41140b088078421c81f02a0e81506c0e03203528022542fa0b80585802c2a01a140f6098058440241e02a0d0090780dc6506e2d55d1581b6ca0cb5e06dad5f0d58196a524252025210128c80d46103152024a10124c8112607a05e04c2d026158ba0a40484e06c2681213007094038461182282a110090840483e06c1e8120f015074068390341c02a0daf606a0a8340241901a0c40906003b4c0352c48c900112b102140560320161700d0b17905402c28016120b60803803c01c1a5d8580070d0038645402a00e0d14e0a97626001c3400e1914c0a803834036b6013170070c805b5d03dac816d540f6a204a59b311d5588da422650003214836012152e2098098440241e0375baf08da0cc69ada328331841b6b36534aaa9a35dc9880d4c12024207d195d4588112c0ff14206c995d01bae60db7206c01c3501a1a4070d0038661403280e192e00c406861034303401554a0a87804e04c25026118b20840483e2601e8d80f007074038361101a80e0d0090656e06c02c32290150070996a044035340225a0150d8068685103201a181420a80784c04c2200e130198b56a456b49ad288d580969c05b4a02da3012d08194940ca4601d1e8128e40746a04a31978ad01e50a200b407842066b55b5598198d56c4660662f033174196b40db59065ab032d441968d633459713501e9481949406a4807d1943c5a80f2a40c94a044a40364c9bc0d4a006603c2f0321740f0b80585a02c2b19c154c20a80785201c27032134070980c84a0342481a1201908d6b045b402200e1080d082038400241f00e0e80706c04832b303600e1913e0a80483cb081a01a9a0112d00986c034342741900d0c09c0540241e02a0d01968006a50044a8094170070b0038540342801e1300b0880483c01c1a0120f01b6b56135606da6836d16c04b49d2560352700e9280748c06a420251f00e8e80746c04a32968ad0124ca1c0b404832 15 32767 6 63 11 2047 21 2097151
def cc_54_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xab89540e9c35380a683481658e43dd8216f441ca7b0e25f0abe016c427983ec25d80ba014ca29022aa0520870d0b8a160422283c2070205240a00005 0xedb0214c003960cf83601e1700909004840025b0022580090d004860cd02a01e130098a007c68cda2c016db01d6c19a354d02b567959b3a8d59c4660262f013174076ba04b49025a082e964174a20493a044910121ab320cc0e85e0242e81e1701d09c0484a0242481212009084048410242002e0b8090440481d02e2d8271680b8ae05c5602dad826d680b6ae05b56025a7812d380969a04a5b04d2b81693c0749a05a3f0251d8128e40946604a3104cad81652c0b29205943034a08164ec0b2660d92b024918131780f6b207b4903da28129640949204a45034ac81a544172920881203da581ed1c0f68604a4b0252381290c0947e04a3b0251b82e52c172860793b03c998124ac092460881203da581ed1c0949604a470251f8128ec0946e0694b034a381a4fc0d27606933024978124ac0924607c5b03e2b812d6c096ae04b4f025a5812d1c174b607a4b03d218128ec09466089220242e81216c090b404857cb02b0121572a0a80484f03c270121340907e0483e0241e8120bc0d05c0482dca01601209409046048220240e81a9200f2980694804ca201a503226d804b600353402e5b00b2d005964034b0022183248b790457025ad836d5c1b69e04b4b06da3812d0c0d4b406a4a0251901a56c0d2b40695705cab01a53c0f29c0694b02ca501a51c0b28c06943034a10124b4158b60ac5701dad80ed5c0769e03b4b01da380ed0c154b60ba4b05d2180e8ec074660395b01cab80e53c072960394701ca180e4bc1725c0392301c9101216c090b4048570542b01213c0909604847024218120bc09047e845beda2b812d6fb26afd734f025a5f58d1c09687d325be8925f3090c1b47604a33c709d380488090b7cb05ae402bebc15b5009fa204e02425e8412b3008f9704602421e4c1081705f8f02e0241180808b1c03a06a40044a001e170130a98c04c01c2400e1100d0803c03c01c1a01e13019aca0cc65065aed68d541969a0db49c59a2832d040f4a407a42035204688c80f2a407942044a03c44c80f0bc0c85d03c2e0161680b0ac6a05504c2a01e1480f09c0c84d03c260261280d0920684804c2362811413088078420342081a1007607c0a83a0541b0480c8074b806a688c9180225a1e02600386c03434620190070c0be0543f0260161100707010030c28b00161a00b0c8bd05402c222f01530a4c00586802c322ec1500b08806d6c03e2e0161900d6b203a5d0252c80e954094a36e23dac91ac5c489dc0446c06c03c2a01e133000780a834 15 32767 6 63 11 2047 21 2097151
def cc_54_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xcd46683341981cc06602e676c3b50da06b11580a91d2927130797d33c15e00ec2750b815538a804c421290807671df016c004000 0x7c68e02326f11500b6d804b540251c6fc4e01107004c5c03e2f0131640f8a404c51026286f4d380f693bc34203da0eec978094b3ba252025288129401547a0aa35dc82902a0a9cc02406a6005caa3940800d4d004c5002e3601f1800d4d00c96c02cb40325900b2c1b515402ca800e141c802004c5003da0012941c602005c6c03e3001a983662d806968d90b201a583622a8e20200262f71cd7c0b6bbc535b03dacf0cd5c0b6abbe35303da8ee0d14094920aa3f0251d82a8dc09467b715b034aced854c0d2a3b413bd809982a4ac092460a82a70809012d80112c004868024306ac1500b08803b6c025b00225800b0c9aa05402628012940094a1ac46c03e306ad1500b6c9aa354076b56b95981d8d5ad4660262f013174096b204b5101da282e924174820493a044910121ab520cc0485a0242c8121601d0ac04852024288121401d08c0484502c2202e0b8090440481d03e2f69cd780f6ba07b490252c8129440746a0c81203e2f012d640f69203a5d0252c80e954094a206959034a883204b488d807c60095b600eda0076c807b6001d1a01f16c0f8b407c57d322b01ed6c0f6b407b57d29ab012d3c0969c04b4d0252de8c95c0949604a4903d2381290c0948207a3701d1a83256c0f2960794303c9d81a4e40f266069310649581248c1902405c5b02e2b812d6c096ae04b4f025a3812d0c134b605a4b02d218128ec094660485b0242d01215c130ac0484702c230121140907e0483e0241e8120bc0d05c0482302411012077360c80784c 13 8191 5 31 11 2047 21 2097151
def cc_54_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xad0b5a02ac24aeb928d0f5a085ba5b64c0c901843a8df4e8c7e7cfc01d493a026d1ca0e8d5b19062a202aa840507820b101210087010002000010000 0x12d64074aa06959034a8bbc04b3e0d80785403c267740b01dadc0ec59f39b700edb7ca6d804b6901db2f90d88096c204b60055a682ad14214d210a61f08b102258015274ed122f003777c1b7bc0d80586a024348121a00b0cd9e06502c32770188090c204860e482aee01500f09dae04dd30260161280b08d9c04502c2201e10b2005c0e0220540e816170090b012854024286901300b08803d6eed23680f1a4078ca0ec6101dac812d280768c03a6906d3080e4e81b2440386e0243684a1b34609c0484a04c230121081b05c0482201c0e82b168158ac0ab5a055ab012d280749203a410349c81a4c4070540d812056b502b598078d40ac660262f00f174096b403b5901dab00ed440768c03b4506d2480e904072740d9220243502a198090b4058560242900e1180908bd804406c170120880703a0ad6a01eb302b1a8158cc03c5e0262e812da8076cc03b5e01dae80ed380769204b4201da0812d00074b20da5101d1c8128c4072740d9220243502a198070bc0485d0742e01e138090940484206c170120880703bd505c0242c016150090a00c84c02c2201a0b0216b40ab4a0752f04296ba84ac0ea520252700e9280748c04a42054a53b04c0190bc0985a04c2b02e1481707a0683c0341702e0b40d0580b82a024148120a02104c0b82508c1201a08809042048200540e8261b0090d00c864024306d41500d05810b6a075a90429aba44cc04a4e01d2500e918094840ea3d05ca502e1ab680cc0785e02c2d0161580f0a40b83d0341e0160b81705a0582c05c150120a4090500c82605c128320900b044048210241002e074076d804b60044b03ac483a00d804868d9032012183620a8ea0200752573856b642ac0494a01c9d02e0e9d20400eb5a0753573c9980949c03a4a01d230129081d47a0b94a7409802e1ab600cc0785e02c2d0161580f0a40682e05c1681a0b017054048290241403a0981704bcd02403411012084090400b81d025a7812d2c0968e04b4305d2582e90c0947604a330249d022488090aa0484f03c2701212c090940484702c2301210c090840483f0241f0120f40905e0682e024118120880903a04858d602601611009ac004b60044b00121a0090c1ab04ccd02202a07009addca46d07634e791941d8c3c9455025ac82e9a4174c20493a04491012164090b1a904e02425664118090840b82e024110120741503807c6c0262c718da00b6c9bd354e11a27191b00f8c005b64d51aa016d73826a007d6ccda36016d73806a00aa6ce20b0022183846b9c1150 15 32767 6 63 11 2047 21 2097151
def cc_54_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xe30ba87b482619ebf115f7e7b1491990091f0632340d67c16dd6d82e295c45368610fe399d823c0460447187460e8014241c303020582041c0410002 0x895003e1700385801615003850042d6803b4a03a97810a5a7f89580ea5201293803a4a00e91804a4202a5080c85e0261680985602a1480383101a0c00682e02a0b40682c02a0a80382900e0a01082602a0940f82401a0880382100e0800a81d0261b00386803219003860042da80eb520429a9fc26601293803a4a00e91804a4203a8f40b96a02e5080b86a7d81980785e0161680585601e1480582e02e0b40582c02e0a80382900e0a00c82602e0940c8240160880382100e0800b81d00edb004b600225a00f86c00e1a00f86400e181f505403ad680ea6a7e899804a4e00e92803a460129080ea3d02e5a80b94202e4a80892802e1a9f406601e1780585a0161580785201a0b80b82d01a0b00b82a00e0a40382803a0980b82503e0900682200e0840382002e07403b4f02ad2c03b4702ad0c0ba4b02e90c03a3b02a8cc0895502253c0394b02252808947026518039430224bc0b92e00e48c0892202213c0884b02211c088430220fc0483e0220f4038370220d4088330120c80882f02208c0881b01206803b4f00ed2c03b4700ed0c0ba4b02e90c03a3b00e8cc0385500e13c0784e00e12c0384a00e11c0584600e10c0384200e0dc0383600e0d40382f01a0b80382300e0880381d02a5b0059680325900596000f1400a96c01a5a00f96401a581f515402206003c5e02ad7c05b5d02ad6c07b5902ad5c05b5502ad4c07b5100e91403a3f02a8ec03a3702a8cc0a95b01a5640a95301a545f613b7d04cc0392b02a48c07c5e00ed6407b4900e97404a5900e95404a5100e8f403a3501a5640695101f16c07c5701ed6c07b5a01ed5df235600ed3c03b4e00ed340aa5b00e95c03a4f00e93407a4b00e91c03a4501e8ec04a3903256c0794b01e50c0793b01a4e40793301a4c40392b03248c05c5b01715c03b5b00ed5c03b4f00ed2c03b4302696c05a4b01690c03a3b00e8cc0895a00e16c0385a00e15c0985600e11c0584600e1140383700e0d80383500e0bc0682e00e08c0382200e07405c5b02716805c5701715805b5b016d5c03b4f00ed3803b4d02696c03a5701690c04a4100e8fc03a3d00e8dc03a350168cc0995b01652c0594901650c069410164ec0593300e4ac0f92302616807c5b01f15c03b5b00ed5c03b4b00ed1c03b4302a96c07a4b01e90c03a3b00e8cc0385b00e1680385702a1580384f01e1380384d00e0dc0383600e0d40382f01a0b80382300e0880381d01e530069480265100694000edb00db6001a9800b96c0165a00596401a581ed45b7b115c0ab5b00ed5c03b4f036d2c03b47036d0c03a3a01a56c0695a01a55c0b95601a53c0794e01a52c0594a01a51c0594601a50c0694200e4b40b85a02e0ca0245b7fd15c0ab5b00ed5c03b4f03ed2c03b4703ed0dfd25b7ec92df924300e8ec0fa337e05698e13200e16df705a02a15df305603e13df104e00e12df004a03e11def04600e10dee04202e0bdeb02e00e08c2c0226380740784c03b5940ec6502ad740ab5500ed3404b4900ed1404b410429240ea4102a4e8f112201e1780e85d01e1700585a0161599d0550261500785201e1380e84d01e1300984a01212404848026119e904502611007842012104048406480b81202202a07404d6c78c58005868016191bb0440160d0039523c0488038567981540583a0160d99102e0400880381d00edb1e21600121a0058646e8150058440160d003814016051e336c788d8005868016191b9054016110058140135b007c5c00e58005864 15 32767 6 63 11 2047 22 4194303
def cc_54_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xa98b5302a215401a58b2f725e04a07940120222c53e1e7b04f601e423bc3748ce901d00b8c563b8aa754a2a9404e908560c909120133c230c4408022 0x171b007c600225800386486c15004c5001ed4007b50874db004b60870d5003a6486c9500fc6a87d19807c5e01f1480fb6a878d9805b5601ed3807b4d02e8e40ba3101e5680892201e1aa1a06601e1280784901e1200f846012108078410121000f83601e0d40383402e0b80782201e0761836c012d8012a6c0129a003a6401298003a4401317807b5901ed461625e01297404a4900e8d80d81201317803b5d01ed6403b5501ed4404a590129240695901a5440d81201f16e17457012d6c04b5a012d5e15356012d3c07b4e012d1c04b43012d0804a5b01296804a5785095804a4700e91804a3f0128f804a3d03656c0c94b01e50c0493b0124cc0492b01a4a4049230124840d8128341900483c0171b010a600165821106c0121300783801e0c007c600225800386801e1820c0540120f007c50012da20d35800e9b00fa608309521246a84119805c5a83cdaa0e36601ed7807b5201ed3807b4d02e9240ba4101e5680892201e1aa0b06603e1380784d0121300f83e00e0e80783900e0e00783201e0c40783002e0b80782201e07407c5b02b15c03b5b02ad6803b5700ed5803b4b012d2803a5b02a96803a5700e95803a4f00e93803a4b00e90c07a4200e8fc03a3e00e8f40a95b03252c0794300e4ec0393900e4cc0693100e4ac0392301a8e00493c01a4e00a9340124c20746c01f18006a6802e5b00396800e5900696002218007c5b03315e0835b818d5c07b4f032d2c0cb4701ed0c06a5a01a90806a3a01a56c0695a01a55c0b95601a4fc0493e01a4ec0393a01a4dc0393601a4cc0493201a4b405c5b01715c09b5b026d5c05b4f016d2c05b47016d0c09a5b01692c05a4302e8ec0ba3301656c059570164fc0593b0164dc059330164bc0b92e01648c0592201e16c0785a01e15c0985601e0fc0783b01e0dc0783301e0bc0782301f16e5945795cd6e4a35701ed3e4834b91cd1c07b4391096c0ca4b01e90e4223b8f48ce0414a3c84880785b8f016a3905788015a1903f84c0f80783b7b80ea0a0378240d80783364c0c80b82f8140b80782313408a0401d03b5940ec6500ed7403b5500ed3404b4900ed1404b410429240ea4102a4c80785e0161680585601e1480784e02a1340784c0261280384900e1200984602a1140984401e1080384100e101ed02e02a0880a81d00edb00586801619003d6c03b5b80ec5902adb803b6d00edb004b6900ed9601362012d840fb6000ed3403b450429a410a6102a4ca0006e02a1b40f86c0161a80386900e1a00586602a1940586402a1880386100e1800784e0161280584601e109ec02e02a0880a81d 15 32767 6 63 11 2047 22 4194303
def cc_54_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xc53d47637714382436d5a0ace1632308968eb405a02c09600a084f0a7813c09e04f01e4ce4670137097a0bc05832820fa41b2006 0x3e8ea3f15a88c5580494a00e4e80b84a3ec0800fb4a03e9aa4026601e97805a5a01695807a5203e8f40b95a3e84c00b86a8841980484e00e128038460121080482e02e0b40482c02e0a80782901e0a00f82602e0963e024012088078210120800b81d01ed3c07b4b01ed1c07b4301e92c07a4302e8ec0ba3301e5280892201e1540784f01e1380784d01e0fc0483e01e0ec0383a01e0dc0383601e0cc0483201e0bc0682e01e08c0682201e074048588740f00383401f58007c600225800786801e1821c03c8300d00981c01f5b807c598ecdb40fb69840d940fb618e8d540ba6902e9840794a0224880785901e1621a03e01e0ea0b03601e0c80b82e01e0880781d02607004c6c01f1623726800e9922c2548cc9123736c012d8003a6486c95003a5c8c894004d6c8351b009b6c00e972312508d4580088608cc97232150012da2313648acd5003a6c01e95007a4c8c04a00882801ed7004c5e01f16404c5201f14404c508b8d7807b598b4d4807b5101ed422c24e0129262b24201290409a3a0268da2a0520260e8f801201a9800b9543dc08006a6800f14003b6c012d8006a680365b0039680365900396089855003950016140f601001314007b50012900f501000edb004b6001a9822416c0125a223164012582221543d008007c5e01ed263825f00e9763625b0129663425700e9562f2530129462924501e8fc09a3b0268dc07a338a056c0695989c54c069510264ec079338944ae211230260e8f301201f1800896001e1a00786087015003834 13 8191 5 31 11 2047 22 4194303
def cc_54_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xb8896a1ea4c4ca0960d165a2a0bca3760cec01c64b7466d84da05a63b4426784ca1594031844dd6902cead95602a804e1c5ef8a46053e0a000248001 0x493c01a4e00a9340124c005c6c03318006a6002e5b00396800e5900696002716c05c57978d6e5d357032d3c05b4b016d1c0cb430169280695b01a5680695702e5580693f0124f80693b00e4e80693700e4d8069330124c80592d02e1680b84202716c05c579c4d6e6e35703ad3c05b4b016d1c0eb439b096c05a4b03a90e6a23b9a08ce6715a8105080585b998168098579881580e83f9800f80583b7c00e80e83797c0d8058336840c80b82f9700b8058231bc08a0401d00e1b00486804a190038608600f0038340175b805c59968db405b69016d940fb6101ed3405b450169a40ca610165280c9220161b80786d04a1b21703e01e0e80a83601e0c80c82e01e0880581d0120f00fc6502716809c5603ed9407b5e016d6805b5601ed4810a3903e8c40995a40c4880484e03e1340484c00e1280384683c1140a8440121080483e03e0f40483c02a0e80783901e0e00a8369600d40a8340120c8078310120c20802e1740880981d01f1b25216000e1a0038648b8150038340165090212201611a5504500e0e80383681c0b85b02201607405c6c9445800386800e1922d05400e0d00383400e050038149491b25146000e1a0038648a81500383400e05007d6c0131700596000e19003b550129640695901a545010128441b0048540120f24c02c03f5ba5646e0171b65446c01f1a405c6594d18807c6101f1800fb59026d2809b460429a410a6194058808960026528ff12293c1ba4e06d9341b00386a01e1a40386800e19a1006500e1924b06201e184078608e8156290540120fa1f03d8540f00383a00e0da0e03500e0d0048328180b85902202607409b5a026d5805b4e016d0809a5a02695803a3a01a4a4069210161280c8120271a809c6601717807c5d01715405c52016da809b66016d5805b5501ed3805b4d0328e405a310165680c92201e1a80986600e128038460121080583601e0d6490340320b80782201607409d6a01759807c6a01719805c5e01717409b6a026d9805b5e01ed7405b4e016d2405b4201ed0407b400169640ca5101692407a410165280c92201e1a8098660161780785d03e1700483e00e0e8048320320b8078220160764604c00e1200384401e1000d83c00e0d00682c026d6810b4a01e97805a5a01695807a5203e93810a4a9149180fa42026568fe1300361380a84a02a1180b84202e0f40683c01a0b80b82d01a0b00b82a01e0a4078280420980b8250460900682201e084068200260740a86c01e1a00d86401e1822605401a0b010b6a03ed0810a6a90c99807a5e01696805a5601e9480fa3d02e5680b86a8941980484e00e128038460121080b83d01a0f00382e02e0b40382c02e0a80782901e0a00d82602e0940d82400e0880782100e0800b81d0171b007c60022580fd1209041b00786888c19007860888150fc020 15 32767 6 63 11 2047 22 4194303
def cc_54_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xde33b7176e06c07ccaf94171e2e3c0c40f88030435b55a73f307a5a1cb0185450515cef38c462bcbd213cf9f2231b25f10bc09606212c372c38d801c 0x4b4f012d2c04b47012d0c04a4f01e93804a4b01292804a4701691804a4301290804a3f0128f804a3d03652c0d9430124ec049330124ac0692901248c049210120e80d81201a9000c94c00e520039440165027c14c00e5200394401a5000f93c00e4d00881800ed3c03b4e00ed2c05b4a00ed1c03b4600ed0c07b4200e93c03a4b00e91c03a4300e8fc03a3e00e8f67d14b9ec50c0393b00e4e40393301a4c40392b00e48c0394c01a5200b94400e500088480124f00693802e4d0049300220e2775689d4d0006a5002e5700395800e550069509d515006a380124f00693802e4d0049309e4d3e7834b9d8d1e7434301a53c0794e01a52c0594a01a51c0594601a50c0694201a4fc0493e01a4ec0393a01a4dc0393601a4cc0493201a4b68d34fa30d2e8a347a20d0e8724ba1890e8523ba108ce6714a7e04e90412204a13e8304e02212e6604a04a11e7f04602210e3c04204a0fe7e03e0220edf703a04a0de7a0360220cdcb03202e0be7302e02208cd402203f19405c5a0171580fb6501ed7805b5a016d5807b520428e40fa310265480484e00e128038460121080483e0260f40483c0260e8058390160e00a8360260d40a8340120c8058310120c25e02e0260880981d0171b00386800e19005d6c03f5b809c6e0171b405c6c01f1a405c659c118807c6103b1800fb59016d2805b460429a410a6102650a6f06e0261b40e86c00e1a80586900e1a00386602619403864026188058610161800483e00e0e8038360120ca5d02e0260880981d0225000e84c00e1200384401610005b5a042d2807a5e01696805a5601e9480fa4e04292a6d24603e908099520361380984a02a118098420160c40683001a0b80982d01a0b00982a0160a4058280420980982503a09006822016084058200260740a86c0161a00d86401618010b6a03ed0810a6a9ac99807a5e01696805a5601e9480fa3d02e5a80b95202e1aa650660121380384a00e1180484200e0b80b82d00e0b00b82a0160a4058280360980b825036090038220160840382002e07405c6c01f1800896803a1b00586803a190058609901500fb4a03e9aa6926601e97805a5a01695807a5203e8f40b96a02e5480b92a0224a00b86a98c1980484e00e128038460121080482e02e0b40482c02e0a8058290160a00f82602e0940e824012088058210120800b81d026d3c05b4b016d1c09b4301692c09a4302e8ec0ba330225540893f0164ec0893a0224dc0a9360164cc0892f02e4b8059230224880884f01e1380884d01611c0884502210c078420220fc0883b0220dc088330220bc0882302206c0781a016d3c05b4b016d1c05b4301692c05a4302e8ec0ba3301615405847016118058450160fc0483e0160ec0383a0160dc038360160cc048320160bc0682e01608c058220160740996c00e5a00d96400e58004c500265b00496803a590049609905500881801717805b4502697c03a5d02696c04a5902695c03a5502694c04a510268fc05a3b0168dc09a3302656c0695902654c069510164ec099339944ae6312301317805b5d00ed6405b5500ed4404a5901292404a3a0168d80695901a54409c5b01715c04b5b012d5c04b4f012d2c04b4a012d1c05b4601296c04a5a01295e6125601293c03a4e0128fc04a3e0128f40d95b01652c0d9430124ec049330124ac0692901248c0492102716c05c5700ed6c0ab5a00ed5c03b5600ed0c04b4200e96c03a5700e92c05a4a00e91c03a4600e90c03a3f00e8f803a3d02a56c0594b03a50c0393b00e4e40393301a4c40392b00e48c0a85a 15 32767 6 63 11 2047 22 4194303
def cc_54_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x980396869680964195058e1c86dd840b80107c4f73e26ba16a456a40684862585a60512547e5450b3b2837102da6261e1e5f16de0f1f08d90785078005c70017 0x795c01252004940012d8006a600125a004960a6c5500794c01314007c68a7116005b6c032d829b354a855aa9f566a791aa9d46601317804c5d00ed7404b49012d0404a3a0125aa9a1660325780495d01e5700c94e0125280494901252004942012504049400124b40b85902e1440682103e0640481101716c09c5a01715c05c56016d6c09b5a016d5c05b56012d3c04b4e012d3404a5b02695c05a4f00e93405a3f0128ec04a390128cc04a3102616c0584b016124058430221040583b0160cc0f82b01208c04c5e01ed6407b4901ed1404a5901292404a450221640885103a1240681101ed2c07b4701ed0c04a4b01291c04a430128fc04a3b0128dc0e84b03a10c0783b01e0cc0482b01208c0681101ed2c07b4701292c04a470128fc04a3b0128dc0884b02211c0783f01e0ec078330120bc0482b01208c07c5b01f15c04b5b012d5c04b4f012d2c04b470125740495b01256804957a5c55804955a585500494f01e5380494d0124fc0493e0124f40492d03a16c0784b01e10c0483b0120cc0682101206c0481a02206695018012058048130120440ac5b02b15c03b5b00ed5c03b4f00ed2c03b4700ed0c03a5b00e95c03a4f00e92c03a4700e90c0495b0125680495702a5580494f01252c0494701250c0a85b03e12c0f84300e0ec0383300e0ac0d82900e08c0382101206c048130225200784c0221200984401e1029136c012d8006a600225a00f86c0161a0058640221829245ba4115c04b5b03ed5c0fb4f012d2c0fb47012d0c0895a0225280493202216c0885a02215c0f85602213c0784e02212c0584a02211c0584602210c07842012076d945bb3115c04b5bb28d5ec834f012d2ec7347012d0e9323a01256ec615ab0c55eb0156aa453ea314e01252ea214aa6451e9814601250e94142a4c4b68405b9a012e3d04303e0ec048334440840f81ba3c064048130080440ec5e02b17409b5a02ad6409b5602ad4409b46026d1410a4902a9040995a02a5280894800e4e90f12201e1780585a0161580785200e1380a84d00e1300a84a0221240884802a1181284504a11003842022104038400120f80383a00e0d8048329e40b8de0220271780ac5d02715409c52026d5809b5503ad3809b4d0428e409a310165680a94a0264e8089384344880785e0161680585601e1480484e00e128038460121080483e0260f40483c0260e8088390220e00983604a0d4128340120c8088310120c27802e3700880595a0265280393a4304880585a0161580384a00e0e8038369dc0b8db0220275a68b56802717809c5d026d780ab5d026d3809b49026d080ab41a24d0009a590429440395a0225600594a00e4e90b1220261781285d04a1700385a0221640385800e1580985500e150098520221440885001e1380584a016118078420120f80383a00e0d8048329d80b8d902202716409b4e03ad340394a03a4e90a1220261380384a00e118098420120f80e83a03a0d8048329d40b8d802202b17409c5a0271580ac55a251500ab5e02ad7409b4e026d3410a3903a8c40995a02a5280e93a0224e10712201e1780585a016158078520121380384a00e118048420120f80e83d0120f00e83a0220e40883803a0d81283504a0d0048320220c4048309d00b8d5022026d480fa4e0269280aa4602690809a3d0165680b94a0164880892001e1780585a016158078520361380b84a9f41180b8420160b80982d0160b00982a0220a4088280260980b8250320900582202208405820026d680fa4e02a9280aa4603a90809a3d0265680b94a4184c00b92a0224a00785e0161680585601e1480d84e02e12a7b04602e1080682e02e0b40682c02e0a8088290220a00e82602e0941282401a0880882101a0800ab4203a97809a5a0269580aa5202a8f40b95a00e528039220224800c85e02e16a8205602e1480484e00e128038460121080382e02a0b40382c02a0a8088290220a00a82602e0940d82400e0880882100e0800ab4a03a97809a5a0269580ea5202a8f40b95a02a5290513002e4a8089280321780b85aa001580b8520121380384a00e118048420120b80b82d0120b00b82a0220a40882803e0980b82504a090048220220840482001ed3c07b4e01ed3407a4f01e92c07a4701e90c07a3f00e8f407a3b0128e407a3700e8d407a330128c40794b01e50c0793b01a4e40793301a4c40c92b03248c0784a03204806a500365700395801655003950a04570049580165500495003a5300594402206005b4f016d3805b4d01693c03a4d01692c04a4901691c03a4501690c04a410168fc05a3b0168dc05a3301652c0594901650c069410164ec05933a084ae80123 16 65535 6 63 11 2047 22 4194303
def cc_54_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xc23e103081802c005c22e01700b70db82dc1493a11d0061f30267c2be01e84f21742ac71600a084652300fce43e06d8208100004 0x7d6ca711b005b5caecd400aa6c01a582bf060af4d72bc05001f1a2bb464add15005b6c012d5004a3801a4e2ba03801317007c5e01316407c5201314404c50ae0d3807b49adcd0807b41ad897804a59ad494804a510129400aa3d02a8d6b415202a4a9140110225811312003e1500896801317ac235f016d76c035b01ed66be357016d56b935301ed46b33450129240aa3f0128ec0aa370128cc0a92aac816c08859ac414c088519a40ee4003302a0ac0482344804404b6001a98004968012582ac15401651003b6c012d8006a60016592ab15401314004a50012942ad46c01f182ac454016d92ab3540335aaaf5660331aaae46601317804c5d012d6404b5100ed1404a3a0125aaaa166012568049590125600c956012548049510125400c946012514059440124b40b84902e1040682103e0640481101f17aa835e01ed7407b4901296404a5100e8d40e81101f17804b5901ed2403a5d01296403a55012944088590221440e811a951b007c60046db003b6800ed9007b6000e8d007c5b01f16807c57a9d15807b5b01ed6807b57a98d5804b4f012d3804b4d01296ea425701292c04a4901e91c04a4301290407a3700e8d40e85b01e12c0784301e0ec0883901e0cc0783103a0ac0482303a04405c5b01715c04b5b012d5c04b4f012d1c04b4301256c0495a01255c0995601251c059460125140493f0124f80493d0124b40985b01612c058430120ec0483301206c0881901204c04811a705900794c00edb003a60a805b00b860 13 8191 5 31 11 2047 22 4194303
def cc_54_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xb1895c1e88c49209183008df433e807892eb19d213a01708edf09ba136056c00d411535a8c646ac822cced91e01636290c4240315038a06040420002 0x784c0221200984401e10003b6c036d80089600421b00586801619008860b7916edd45702ad6c03b5700ed3c0db4b00ed1c0db430429680da3200e4e80885b022168088570421580884f01e1380884b016128088470161180884301e1080381dba916ee745702ad6c03b5700ed3c0db4b00ed1c0db43b9896a9323200e56ee515a02a55ee415603653ee214e00e52ee114a03651ee014600e50edf142a4c4b68505b9a812e4204300e0ec0d83303606edc01900e04c2c01101e5300cd650331940ab5d02ad5403b4d012d2403b45012d040aa3a01e5780c95d01e5700595a01655a9e1550265500795201e5380c94d01e5300994a0125240494802651ada145026510079420125040494002a4b40b84902e1051a021a48064120110135b2d42600165a005964ad85100593400e94803956b5c5540593a0164d80392d4640869101904004403b6cb4c98004968016592b51540165100593400e49005924b50db2d33600165a005964ad05500594401649004d6c01f17003a6001659004b5900e9540885902214518011a805b00795401e532ce0180335b80cc59b60db803b6db58db004b6900ed96d5362012d8404b6002ad340ab45b4898806a6002a8ead116eb405b6cf16c0165a8049690125a005966a7c59405964b3458804961012582c4155acc5500794eabc536a714c01652805946a745140594401e5080a92d02e1a40b861458086900190380440595c01256011954012542a514c01651003d6eb2d1b403c6900f1940cc6100ed6404b4a00ed1803a3a00e5b80496d0465b2a414e012528099460125080392d00e1a40b86103e0840f8190120440ac5a02b1580ab5a02ad5804b4a00e92403a4100e4a8088390220c40f81102b5a80ad6600f1a80ac6601317803c5d012d6803b5900ed5803b5100ed1803b4500e8e80496a02a5980495a0165580495200e51804945b245100392d02e1240384103e0840f8190120440ad6a00f5980ac6a02b19803c5e01317404b6a00ed9803b5e00ed7403b4e00ed2404b4200ed0404b4000e8e80496a02a5980395e0125740c95c01e5380494a0125080392d00e1640b85100e0e40483103e0840f81901204404b4f012d2c04b47012d0c04a3a0125540494f01e5380494b01252804947016518049430125080493f0124f80493d0124b40f84b03e10c0483b0120cc0682101206c0881901204c04811012562ad14c01651004d60012d8006a600125a004960ab05329b14402a4b004d6eb151b40cc69a7d1940cc61b1115404b590128e804959012562aa14e01252a9a1460125080492d02a4b00b86902e1840682103e0640481101f1b004c58b04da005b64ae0d52bd344b051b007c60016d92ab354016d72bc350 15 32767 6 63 11 2047 22 4194303
def cc_54_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xf901ea23c05709ee005c0037826e43d98db303640eb45c8b97476a70d385a70146225cc43a0783ced0dd80b2a254448f64f2b1b8b29b6377036e001b 0x1317807b5901ed46fe25e01297404a4900e8d80f81101317803b5d01ed6403b5501ed4404a59012924088590221440f81101f16eff457012d6c04b5a012d5efd356012d3c07b4e012d1c04b43012d0804a5b01296804a57bf095804a4700e91804a3f0128f804a3d03e16c0e84b01e10c0483b0120cc0482b0220a4048230120840f811bd45900493c0171b005a60be45b00b8600125300693801a4c007c6001a9800396801a582f41540124f006c50012da2f535800e9b00da60bd0952fa46abe119805c5abdcdaaf636601ed7807b5201ad3806b4d01a9680696abcc5980d94e01a5340494c0364f80393a01a4e40393801a4c80693101a4c00692d02e1240b84101a0840e81901a04407c5b02b15c03b5b02ad6803b5700ed5803b4b012d2803a5b02a96803a5700e95803a4f00e93803a4b00e90c07a4200e8fc03a3e00e8f40a85b03a12c0784300e0ec0383900e0cc0883100e0ac0382301716c05c57026d6c09b57016d3c05b4b016d1c05b4301696c05a570168fc05a3b0168dc05a3301a56c0695a01a55c0995601a4fc0693b01a4dc0693302616c0584b01610c0e83b03a0cc0582b0320a4058230160840681b01a04c089380120f00883802a0d004830bb91b007c6001a9800896803a1b00386800e1900886001f16c0ec57bbcd6eed35701ed3c0eb4b03ad1c07b43022568079420224e80885b0221680885703a1580883f0120f80883b00e0e80883700e0d8088330120c80681d01f16f31457cbcd6f2235701ed3f2034bc7cd1c07b43bc09280695bc7856b1b157c2055b0113fbec4f80693bb7c4eaf2137bc44d806933a504caf012da1816c0e84b01e10df903b7300cd1b02103a06eec01901a04c4d0110335940cc6500ed7403b5500ed3404b4900ed1404b4102a8c80795e0165680595601e5480794e02a5340794c0265280394900e5200994602a5140994401e5080394100e5000a92d02e1240b841b780640a81100edb00596801659003d6c0335b80cc5902adb803b6d00edb004b6900ed96e9362012d840db6000ed3403b4502a8cae816e02a5b40d96c0165a80396900e5a00596602a5940596402a5880396100e5800794e0165280594601e5080a92d02e1a40b861b740640a81100ed3c0ab4b00ed1c0ab4301a95406a4f00e92c06a4a01a91c09a4600e90c0694f01a52c0694701a50c0693f0124f80693d00e4dc0693501a4cc0493201a4ac0492a04212c1084300e0ec0a83301a0ac1082900e08c0682101a06c0681300ed3c03b4b00ed1c03b4300e5540394f01e5380394b00e528039470165180394300e5080393700e4d80393500e4b41084b04210c0383b00e0cc0381b0220640381300e04403c5e02ad7c05b5d02ad6c07b5902ad5c05b5502ad4c07b5100e91403a3f02a8ec03a3702a8cc0a85b0221640a8530221466b03b90c0cc0382b02a08c07c5e00ed6407b4900e97404a5900e95404a5100e8f403a350221640885101f16c07c5701ed6c07b5a01ed5ee335600ed3c03b4e00ed340aa5b00e95c03a4f00e93407a4b00e91c03a4501e8ec04a3903a16c0784b01e10c0783b0220e40783301e0c40382b03608c05c5b01715c03b5b00ed5c03b4f00ed2c03b4301a9680395b00e56803957026558039470165180394500e4dc0393600e4d40392d02616c0584b01610c0383b00e0cc0381b0220640381300e04405c5b02716805c5701715805b5b016d5c03b4f00ed3803b4d02696c03a5701690c04a4100e8fc03a3d00e8dc03a350168cc0995a02616c0584b016124058430221040583b0160cc0382b03608c07c5b01f15c03b5b00ed5c03b4b00ed1c03b4300e56c0395a00e55c0a95600e53c0794e00e5340393700e4d80393500e4b40a85b01e12c0784300e0ec0383300e06c0881900e04c03811 15 32767 6 63 11 2047 22 4194303
def cc_54_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4dd08e6510957f2bf05e88f02713b881c40de26f033a1982cc06603301980a73501a784db26062b29580a4450123283f01c0007 0x7b4f01ed2c07b4701ed0c06a4a01a5540694f01e5380694d01a4fc0493e01a4ec0393a01a4dc0393601a4cc0493201a4b40784b01e10c0e83b03a0cc0682101a06c0881901a04c068110125630513c00e4d006d6001f18006a6001a5a006960c104f2f41340264b006d6e01f1671d36d036da6f8365036d871c35501a9280695901a5630213e01a4eaf313601a4c80692d0264b00b86902e1840682103a064068110131b006c58c649a003a64c3895315244c64db004b6000e9930325400e973142500135b2f546c026db003a5cc4c94006960c5c1831525cc5014004b68c4cd930d35400e9b006a5401e93006928c480a007b5c01317806c5901314806c510131431035e01ed670f35201ed4407b50c3893804a49c3490804a410268e809a36c305480993a478044089604744800e8540225a006c5e01ed271a25f00e9771825b0129671625700e957112530129470b24501e8fc09a3b0268dc07a330264eb0a05b022167090530221440983b01e0cdfa02b73c08d1c01101f18006a6001a5a006960c10550039340171b007c6001a98003964c0c55004c5001ed4007b50c14db004b60c10d5003a64c0c9500dc6ac1d19807c5e01f1480db6ac18d9805b5601ad3806b4d01a9680696ac085980694a01a524069480365180494201a504049400364d80693500e4d00692d02e0e40b83101a0840e81901a0470036c012d8011a6c0129a003a6401298003a44 13 8191 5 31 11 2047 22 4194303
def cc_54_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xea83b38b2315e19b12d572e78dc81c8e09151dfac37606b8cc159800a7634b8c97011c4a20643048504fc39f023d047514ea01c4423563b2c40d8020 0x175b00dd6e0271b805c6d0171b007c690171973f46201f1840cc60036d6405b4a016d1809a42cf85b80996d0325b00396a0165a40396800e5980996500e59009962016584059600124f80393a00e4d8049320264b40b86902e1873501902604409b4f016d2c05b47026d0c06a5501a8fc05a3b01a8e806a3702a8d805a3301a53c0794e01a5340594701a5140694301a5080693f01a4ec0693701a4cc0692b01a4a80584b02610c1083b0420cc0682b0420a40582301a0840681b01a04c05b4f016d2c05b47016d0c0595501651c059460165140593f0124f80593b00e4e80593700e4d8059330124c80592d01612c058430420ec1083301606c0881901604c0581101717805b4502697c03a5d02696c04a5902695c03a5502694c04a510268fc05a3b0168dc09a3302616c0885902614c088510160ec098337f00add202301317805b5d00ed6405b5500ed4404a5901292404a3a0168d80885902214409c5b01715c04b5b012d5c04b4f012d2c04b4a012d1c05b4601296c04a5a01295f3925601293c03a4e0128fc04a3e0128f40f85b01612c0c8430120ec048330120ac0882901208c0482102716c05c5700ed6c0ab5a00ed5c03b5600ed0c04b4200e96c03a5700e92c05a4a00e91c03a4600e90c03a3f00e8f803a3d02a5680a85b01612c0c84300e0ec0383900e0cc0883100e0ac038230120f00883802a0d0048300171b00cc600225801086c00e1a00386402218009c5b01715f3635bcd4d5c0cb4f016d2c05b47032d0c10a5a0329080594a02216c0885a02215c108560220fc0483e0220ec0383a0220dc038360220cc0483201607409c5b01715f4035bcf4d5c0cb4f016d2c05b47032d0f3c25abc09080595bcec56809957ce85580c93fce04f80593bb844e80c937cdc4d805933a884caf012da1c16c0584b03210dfb03b7440cc0c81bcd0064058131bc0440396c0125a01196400e5830013c00e4d005d6e0171673236d016da405b65036d8407b4d016d1405a4a0165b80796d0465b2ff13e01e4e80a93601e4c80592d0161a40b86103a0840e81901e0440493c03719409c5a0271580db6501ed7805b5a016d5807b520269680494e0365340494c00e52803946bdc5140a9440125080493e0364f40493c02a4e80693901a4e00a936cc04d40a9340124c8069310124c00992d02e0e40b831490086ef01917404407c6cca89800396800e5931015400e4d005a4201651b2d14500e4e8039360164b523021bb80645b0110171b32926000e5a003964c3c5500393400e4d00392400e4932a46cca51800396800e5930c15400e4d00392401b5b004c5c0169800396400ed5404a5902216408851488046f916c0125500493cc900600dd6ecb91b805c6dcb11b007c690171972b46201f18407c60036d6409b4a026d1b2826201a98009a4ac9c5bb2616dc945b00396a01a5a40396800e59af816500e5932316201a58406960c705570b1540124fb0713dbf44f00393a00e4daf613500e4d0049320264b40b86902e18520021bb406459011026d6809b56016d3805b4202696809a5600e8e80594a0220a40882103a04409c6a02719805c5e01f17405c5501714805b6a026d9805b56016d5407b4e016d3405a5a01e5a80996600e528039460125080593601e4d7211340164b40b8390160c40e82103a064078110275a805d6601f1a805c6601717805c5d026da809b66016d7807b5d016d3805b49016d0807b4101ed0005a4a01e5a8099660165780795d0365700493e00e4e8049320164b40585902e1440584901e1040e82103a06407811 15 32767 6 63 11 2047 22 4194303
def cc_54_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa83aa80aa02a22097aa8fa0852a80147820711c6a1c5fe956a54d654a8b40a83c9033262cd9271720d91b1719c51885188016c716c015461015085f00de0003 0x35f3440225800e854d74d100896801317807b5b00ed6407b4901296c04a5901292407a3f02a8f404a3b0268e809a370268d80aa35d908d36215b01a5676015301a5440993b01e4cc0a92b01248f5e05b0221675c0530221440983b01e0cc0a82b01208d3b01301f16c07c5a01715c0ac5600ed6c03b5a00ed5c0ab5600ed3c04b4e00ed3403a5b00e95c03a4b01692803a4900e91c03a4600e90c03a4100e8dc03a3600e8d40a95b01652c0794300e4ec0693900e4cc0393100e4ac0392302a16c0584b01e10c0383b0220e40383300e0c40382b00e08c0c81300f16c03c5700ed6c03b5700ed1c03b4600ed175734401296c04a5a01295c0aa5600e91c03a4600e8fc03a3e0128f40a95b00e52c0394300e4ec039330124ac0492302a16c0384b00e10c0383b00e0cc0482b01208c0c81301716c05c57012d6c04b5a00ed5c09b5600ed3c05b4e00ed3403b4700ed1404b43012d0804a5b01296804a5702695803a4700e91803a450128fc04a3e0128f40995b01652c0594300e4ec049330124ac0692901248c0492102616c0584b01610c0383b0120cc0482b0220a4048230120840d81300ed2c03b4701292c04a4a01291c09a4600e8fc03a3e0128f40994b00e4ec039330124ac0492302612c0383b00e0cc0482b01208c0c81301716c05c57012d6c04b57012d1c05b46012d175734401296c04a5a01295c09a5601293c05a4e01293404a370128d80995b01652c059430124ec049330124ac0492302616c0584b01610c0483b0120cc0482b01208c0c81301f16c0cc57012d6c0db5701ed3c04b4b032d1c06a5a01a90804a3201a56c0695a01a55c0c95601a50c039420124cc049320124b41085b03212c078430360ec0483301a06c0881901a04c0681101f16c0ec57012d6c0fb5701ed3c04b4b03ad1c0ba5b02e92c07a4302e8ec04a33022568079420124c80885b0221680885703a1580784300e108048330120c80882f01a0b80882301a0880481d01f16f7e457012d6f7d35701ed3f5934d012d2f5634adecd1f79346ddcd176934401296f6725ad9495f5b25601e93f5a24ed6493404a3fd608fb5623dd3456c0c94b01e50c0d93b0124cc0c92bd544a404923a504868805b03a12c0784303e0ec0483303a0af5402901208d930214c004c0cc5e02b17409b5a02ad6409b5602ad4409b46026d1409a5a02a92806a4800e8e80795e0165680595601e5480394e02a5340394c02a5280694901a5200a9460465141194400e5080694100e5000493e00e4e8039360124c80b84902a1052e021d20064de0110271780ac5d02715409c52026d5809b55032d3809b4d0169680aa4a0268e806a3801e5780595a016558079520125380394a00e518049420124f80993d0124f00993a01a4e4069380264d8119350464d00493201a4c40493002e0e4098314b00874701937004405a5a02692803a3a0165680595600e5280393a00e4d92b021d18064db0110275a75056802717809c5d026d780ab5d026d3809b49026d080ab41d38d0003a5a01a96005a4a00e8e80995e0465741195c00e5680695900e56003956026554039540265480695101a5400794e0165280594601e5080493e00e4e8039360124c80985902e1452a021d14064d901102716409b4e032d3403a4a0328e80994e00e528039460265080493e0324e80c9360124c929021d10064d801102b17409c5a0271580ac55d391500ab5e02ad7409b4e026d3409a5a02a9280ca3a01a8e00795e0165680595601e5480494e00e528039460125080493e0324f40493c0324e80693901a4e00c9360464d4119340124c8069310124c00b83902e0c526021d0c064d501101ad3c06b4e01ad3407a4f01e92c07a4701e90c07a3f00e8f407a3b0128e407a3700e8d407a330128c40794a01e12c0784301e0ec0883901e0cc0783103a0ac0e82303a04405b4f016d3805b4d01693c03a4d01692c04a4901691c03a4501690c04a410168fc05a3b0168dc05a3301612c0584901610c088410160ec058337f80add4023012d3c04b4b012d1c04b4301293c07a4e01292c04a4a01291c05a4601290c04a420128fc04a3e0128f40493a03e12c0f8430120ec048330120ac0882901208c0482103e04403b4f00ed3803b4b016d2803b4700ed1803b4301ed0803a4f00e92c03a4700e90c03a3f00e8f803a3d9b412e4504300e0ec0383900e0cc0883100e0ac0382301a9200384c0221201084400e10006a380120f0088380420d004830d195a3443400225401085c00e16003854022143444540224e00483c0220e0108340120c34834fd1cd2f45347d0cd0c0884f01e1380884b016128088470161180884301e1080883f0120f80883b00e0e80883700e0d8088330120c80681dd48d3f5134bd3cd1f4d343cf092ae623a04653f4c14e01a52f3b14a04651f4b14601a50f1e1420464ff4a13e01a4eee513a0464df4913601a4cec61329b012e440437f40edd30334940841081bd08064068133500440dc6501716805c56036d9407b5e016d6805b5601ed4809a520125380394a00e518049420124f80993d0124f00993a0164e40593802a4d80993502a4d0049320164c4049300264b40b83902e0c73601902604405c6c00e5a003964 16 65535 6 63 11 2047 22 4194303
def cc_54_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xdbb59d6ae36522999ab0c9deeab4275f24be017c02f805f00aa515402a804c249801166a2c03f1a6a50ba68f60171e14680e68181018603000210001 0x5d6e01716403b6d012da403b6501ed3405b4a016d1805b45016d1005a6e01e9b40aa6c01693807a4d02a93005a3e0168f4059690325840c92901e4840586903a1840e82901e08403d6e0171b403c6900f19403b5900ed3404b4a00ed1803b4500ed1003a6e0129b409a6c00e93803a4d00e8f804a3d0268f0039690365840d9290124840386903e1840f82901208409c5a02715807b5a016d5803b4e00ed3403b4a00ed2403b4600ed1403b4200ed0404a5a00e95803a4e00e93404a4a00e92403a4600e91404a4200e90403a3e00e8f404a3a00e8e403a3600e8d403a340128c803a310128c00694901a5040593901e4c403929012484088490221040583901e0c40382901208409d6a00f59807c6a01719803c5e01317404b6a00ed9803b5e00ed7403b4e00ed3403b4c012d2803b49012d2004a6a02699803a5e0129777c25c00e93803a4d00e8f804a3d00e5640c9510165240794100e4e4049310324a40492100e1640e8510161240784100e0e40483103a0a404821026d2c09b4701692c05a470128fc04a3b0128e803a3700e8d803a3302652c0c93b0324cc0592b01648c0984b03a0ec0e8330160ac0582303204c05c5b00f15c05b5b01ed6805b57016d5804b4f012d3804b4d01296c07a5a01e95c09a5601693c05a4e01e9377a24c00e8fc03a3e00e8f40995b00e52c059430164ec059390164cc0793101e4ac0492302616c0384b01610c0583b0160e40583301e0c40782b01208c0c81302ad2c0ab4700e92c03a4700e8fc03a3b0128e803a3700e8d803a3302a52c0d93b0364cc0392b00e48c0a84b03e0ec0f83300e0ac0382303604c03c5b00f15c03b5b012d6803b5700ed5803b4f00ed3803b4d01296c04a5a01295c0aa5600e93c03a4e0129377824c00e8fc03a3e0128f40a95b00e52c0394300e4ec0393900e4cc049310124ac0492302a16c0384b00e10c0383b00e0e4038330120c40482b01208c0d81302716803c56026d6809b5601296809a5600e5240c9410324e40c9310324a40492100e1240e84103a0e40e83103a0a40482100ed2c03b4702692c09a4a02691c09a4600e8fc03a3e0128f40994b00e4ec03933dd44af7412302612c0383b00e0cf7302bdc808d45013dc0d2f6f34701292c04a4700e8dc03a3600e8d40c94b0324ec0c9330124ac0492303a12c0e83b03a0cc0482b01208c0c813026d6809b5600ed380cb4d00e9280ca3a026568099560324e80392d5100876d01950004409b5a026d5803b4e03ad340394a03a4e9431220261680985603a0eb6b02e5000880381d026d2c03b4701292f6824ad9891f64246dd88ff7123edb88f74e14b00e4ef6c1330324ac04923a2412c0383bda80cc0e82b01208d3f01301291404a3f0268f804a3d00e4ec099330124ac0492300e0ec098330120ac0482303204c04b4f012d3404b4b012d2804b4701ed1804b45da0d1004a5501293c07a4e01293404a3f0128f804a3d01e52c079430124ec049330124ac0692901248c0492101e12c078430120ec048330120ac0882901208c0482103204c04c5e026d6409b4901292404a480268f804a3d0325640c9510324a40492103a1640e85103a0a4048210135b803c6901f16404b69012d6404b4d012d2807b46012d176634401296404a5801e93804a4d02a93004a3e0128f409a3c0325a40c9610324a40492103a1a40e86103a0a404821012d3809a4b02692409a39d8c52f6114300e4ac09923d7c12f5d04300e0ac098234f804c0c944d8cd1006a600325536134401a9a00e844 15 32767 6 63 11 2047 22 4194303
def cc_54_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xbf61b721afdda89d9d6d9a4c902988dd819d772a6fdd6c0f684f6021591c560c4f1c481c450c3e1c35e12da12d0225dd23c81cdc1c031b82145d12480b5c002d 0x1716c05c5700ed6c07b5a01ed5c09b56012d3c04b4e012d3404a5b01695c03a4700e91803a450168dc07a360168d77a23402656c0594b01650c0793b00e4cc0592b01248c0985b01612c0584301e0ec038330160ac0482303204c03c5b00f15c03b5b00ed5c03b4700ed1803b4501296c04a5a01295c0aa5600e91c03a460129177824400e8fc03a3e0128f40a95b00e52c0394300e4ec039330124ac0492302a16c0384b00e10c0383b00e0cc0482b01208c0d813012d3c04b4d012d1c04b45012d0c04a5501291c05a4601291404a3f0128f804a3d01652c059430124ec049330124ac0692901248c0492101612c058430120ec048330120ac0882901208c0482103604c04c5e016d5c03b55016d1404a5b01296404a490268fc0aa3d0168dc09a350128cc0995b01a5640995301a5440593b0264cc0a92b01248c0985b022164098530221440583b0260cc0a82b01208d6401300f16c09c5a00f15c03c56016d6c09b5a016d5c05b5600ed3c03b4e012d3403a5b02696803a5700e95803a4f00e93803a4d00e8fc03a3e00e8ec03a3900e8cc05a3200e8c75723002656c0394b00e5240394301a5040593b0164cc0392b00e48c0985b00e12c0384900e10c088410160ec0583300e0ac0382358c04c04c5e00ed6407b4901292403a3d0168d803a350268d00695901a5440885902214407c5b01715c04b5b00ed5c03b4f00ed3404b4b012d2803b47016d1803b45d5cd1004a5b01296804a57e6495803a4f00e93803a4d0128fc04a3e0128f40c95b01652c0794300e4ec049330124ac0692901248c0492103a16c0584b01e10c0383b0120cc0482b0220a4048230120840c81302716c05c57012d6c0db57032d3c05b47012d0c06a5a01692804a3201a56c0695a01a55c0d95601652c0394a0124cc049320124b41085b01612c0c8430360ec0483301a0840681b0220640681301a04409c5b01715c04b5b03ed5c0eb4f016d1c04b4302e96c05a4b02e90c0ba3b0128cc0895a016528049320224880885b0221680885703e1580584b00e128048330120c80882f01a0b80882301a0880481d02716c05c57012d6fa835ae98d5fa0356e7cd3f9e34ee74d3405b47e24d1404b43d58d0804a5be7096809a57e6c95805a47e6891b892450128ff9823ed588f75115b01652f201430364ec049330364af9712901248ea2121a3016c0584b92010c0f83b0120cc0f82be580a4048236840855e01301715403b55016d2c04b4a00e95403a4f01692c09a4300e8fc03a3dd405640594b02650c0993b01a4e40993301a4c40392b02a48e8b05901612c098430260ec088390260cc0883100e0ac0a82357404c03a3f00e8ec03a330164ec059370164cc0392b00e49c039230160ec0583300e0ac0382301a06c0681300e8fc03a3b00e8cc0593b0164cc0392b00e48c0583b0160dc0583300e0ac0382700e08c0881f02204c03c5e00ed7c03b5e016d7403a5f00e97803a5d00e8fc03a3b00e8cc0395e00e56c0395900e54c0395201a547931500164ec0593300e4ac0392300e1780385b00e1640385300e14808851e481400583b0160cc0382b00e08d5b013016d5409b4f026d3809b4d00e93c07a4e01e93403a3f01e8f809a3b0128e407a3301e8c804a31da08c00394b02650c0993b01e4cc0392b02a48c0384b02610c0983b01e0cc0382b02a08d5a0130128fc05a3e0128f40393b0164cc0492b01248c0383b0160cc0482b01208c0d81301717805b5b012d6405b4900e97c05a5e01696c04a5901694c05a520129478f25000e8fc05a3e02a8f40595b01654c0393b0164cc0392b02a48c0585b01614c0383b0160cc0382b02a08d58013012d3c04b4e012d3403a5502693c09a4e02a93409a3f01e8f804a3b0128e404a3301e8c804a31da08c00394b02650c0593b0264cc0a92b01248c0384b02610c0583b0260cc0a82b01208d5701300e8fc03a3e01e8f40393b00e4cc0792b01e48c0383b00e0cc0782b01e08c0c81300f17803b5b00ed6403b4900e97c03a5e00e96c03a5900e94c03a5201e9478c25000e8fc03a3e0268f40395b00e54c0393b00e4cc0592b02648c0385b00e14c0383b00e0cc0582b02608d5501300f16c03c57016d6c07b5a016d5c05b5600ed3c03b4e016d3403a5b00e96803a5702695803a4f00e8fc05a3e00e8f75723c02656c0394b00e50c0593b0164cc0392b00e48c0985b00e12c038430160ec0583300e0ac0382303204c03c5b00f15c03b5b012d6803b5700ed5803b4f00ed3803b4d01296c04a5a01295c09a5600e93c03a3f00e8f804a3dd5c8f00995b00e52c0394300e4ec039330124ac0492302616c0384b00e10c0383b00e0cc0482b01208c0d813db4d00089500275a803d660271a805c6600f17805c5d026da803b6600ed7803b5d00ed3803b49016d0803b41db0d0003a5a00e96005a4a00e8e80996a0265980494a00e4e80392d00e167840515500878801952004406c5e016d7403a5d0164e80392a0221640885101a04409c5b01715c0ab5b00ed5c03b4f016d2c0cb4301692803a3a01a56c0695a01a55f8615601652c0494a00e4ec0393a00e4b41085b01612c0c84300e0ec0d83301a0840681b0220640681301a045531300224a00683cdacd0006a500275a803d660271a805c6600f17805c5d026da803b6600ed7803b5d00ed3803b49016d0803b41da8d0003a59e109440395a00e5600594a00e4e9521220261a8098660121280383ae0c0b94802200e07408c5e016d7403a5d01a564069510160e80382a02204809c5b01715c0ab5b00ed5c03b4f016d2c0eb4302e96c05a4b02e90c03a3b02e8cc0594a00e4e80892202216c0885a02215f8105601612c0484a00e0ec0383a0220bc0682e02208c0682200e07409c5be5116803c57e4515809b5be40d6805b57e38d5805b4fe24d3b5834d02a96f8d25a00e95f8b25600e93f8a24ed6893403a3fe288f805a3be248e77b233de48cb77231da48c34f15b00e52ee1149e1c50f851410164ef1f13300e4aec7123a2816c0384b7c012782043e001040583b91c0cc0382b75808d47013 16 65535 6 63 11 2047 22 4194303
def cc_54_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xf80ded0fda07a44f403d25b74c6661bf37703aa2fd2c6a5814a06940524198331375eceb65d5e3a92a8eed9a4e253e441888010c12180420452c8029 0xed52511500225200785c026150058485d84c00892801a0f3bc46c01f18003b6400e8d006a6000f5bbbf46d00f1a403c65ef918403b59e84d2803b4600e9a7bd26100e5a8039689405080393a5d448bbb04e0261280984692c10bba02e5c00880381d00ed3c0fb4b00ed1c0fb4302e92c0ba4300e8ec0ba330225080393a0224880884f01e1380884b016128088470161180884301e1080882f01a0b80882301a0880381df1d17bcd35ff30d7403b5beb4d6403b57e44d57c9353f20d47c724900e8ffa623be808e803a37e2c8db7d23300e56ee5159f0454fc0151cf44ef2213300e4aeca12300e16df7059ee414fb80519b80ee4a03300e0add90235bc04c07c5501ed5407b4b012d2803a4701e91809a4501e8ec07a3a0128e403a3701e8d807a330128c40794b00e50c0793b01e4cc0392b02a48c0784b00e10c0783b01e0cc0382b02a08c0c813016d6404a490168e805a3600e8d405a3401a524069410164e407931022124088410160e4078310175b805c5901f16005b6e01edb7b536c016d3807b4d0129a403a6501298405a4a01692405a4600e91405a4401e90405a360168d4059690325840594901e5040c93901e4c40586903a1840584901e1040e83901e0c405c5e00e95405959ec854405859ec0147b246cec11b007c5e02ad7fb335e02ad7405a5b01296403a5702a94c04a5100e8dc05a360168d40595bec454c0a93b00e4cc0392b02a48c0585bebc14c0a83b00e0cc0382b02a08d6d01300ed5403b4f01ed3803b4d00e92c07a4a00e91c03a4600e90c03a3700e8d803a3501e52c0794300e4ec0693900e4cc0393100e4ac0392301e12c0784300e0ec0883900e0cc0383100e0ac0382303204c03c5e01ed6c04b5901ed2403a5700e95403a450268ec09a3a00e8dc09a3601e8cc0a95b01a5640a95301a5440993b01e4cc0392b02a48c0a85b0221640a8530221440983b01e0cc0382b02a08d6c01301f16c0cc5702ad6c03b57032d2c03b4701ed0c06a5a01a90803a3a01a56c0695a01a55c0c95601a50c0494200e4ec0393a00e4b41085b03212c0784300e0ec0d83301a0840681b0220640681301a04407c5b03b15c0ab5b00ed5c0eb4b00ed1c07b4302e96c0ba4b01e90c03a3b02e8cc0895a01e5080393a0224880885b0221680885703a158078430121080383b00e0e80882f01a0b80882301a0880381d01f16fb645aed115fae45600ed6fad35a02ad5fac35601ed3f9834ed64d340aa5b00e95f9f24be7892b9d24900e91f8a24601e90f5924100e8df8a236e688d75215b03252c079430324efab13900e4cedf13100e4aec8123a3416c0e84b01e10c0e83bea80e4038337b80c40382b75c08d67013012d5404b47026d1804b4501295404a4f01e93804a4d01291c04a4501290c04a420128ec04a3a01652c099430124ec049330124ac0492301612c098430120ec048330120ac0482303604c03b4900e96403a3d00e8d803a3500e8d00694901a50403929012484088490221040382901208403d6e00f1a403c6501f18403b59012d6003b4e00ed3403b4600ed1403b44012d0803a6e0129b7a726c00e91803a4500e8f804a3d00e5a40d96100e4e4049310364a40492100e1a40f86100e0e40483103e0a40482100f17803a5500e567a415100e167a2051e90db3a236c01317803b5b01ed6403b57026d4c07b5102697fa525e02697403a3700e8d803a3500e56fa31530164ec099330264ac0492300e16fa10530160ec098330260ac0482359404c07d6a01759803c6a02719804c5e00f17404b6a00ed9803b5600ed5403b54012d4803b51012d4003b4600ed1404a6a02699803a5600e95403a460129177c24400e8f804a3d016564079510325240394100e4e4049310324a4049210161640785103a1240384100e0e40483103a0a404821 15 32767 6 63 11 2047 22 4194303
def cc_54_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xedb1d617a037343e681c913900ec96cd317986b6f501b952d1459e70bb85748aca7d56faa4253848588c5190df1f0a38187000d0419821d580ac0005 0xcb4f016d2c05b47032d0c05a4a01a8c80693f0124f80693b00e4e80693700e4d8069330124c80592d01612c0c8430420ec1083301a0840681b0220640681301a0440896878c4c004868f680f003834017151e21400224e00484c02a110038386144c00892801a0f3da36c012d8003a6401691006a600175b805c59f74db405b69016d97dc361ebcd3405b450169a7db2610165a805968016529e113261048bd903e02a0e80a8367700cbd802e5fc0880581d03ad3c05b4b016d1c0eb4301692c0ba4302e8ec0ba33016528089320224880883f0120f80883b00e0e80883700e0d8088330120c80882f01a0b80882301a0880581dfb517bed349fa897fe925d01696f9c25901695f91255f9894fe5251ed08ffae23d0168ec05a37e388d77e23301656f3b159f7c54fde1510164ef31133b9c4aecc12301616e66059f5c14fd60510160ee590337fc0addb0235f804c04b4f012d3804b4d01292c07a4a01292407a4701e91804a4301290407a3701e8d803a3501e52c0794301e4ec0693901e4cc0693102a4ac0492301e12c0784301e0ec0883901e0cc0783102a0ac0482303204c04b4f012d3804b4d01693c03a4d0168fc04a3b0128e404a330128c40594b0165240594301a5040593b0164cc0a92b01248c0584b016124058430221040583b0160cc0a82b01208d7c01302ad3c04b4b02ad1c04b430128c80694f01e5380694b016528069470165180694301a5080492d04212c1084302a0ec0483301a06c0881901a04c0681102ad3c04b4b02ad1c04b4302e92c0ba4302a8ec04a330124c80884f01e1380884b016128088470161180884301e1080882f01a0b80882301a0880481df1cd540ab4f012d2fa834a02ad1f8d346012d0fc725502a93fd424e01292f9c24a02a91fd324601290f67242d0052f2f14302a4ec0493302a4afd212901248ec61219c412e5704302a0ec0483302a0afd102901208dcb0215e804c06a6001a5800d9540124f0039340225800786003e1500483c00e0d003d6e00f1b809c6d01f1b003b6a00eda403b6800ed9803b6500ed9009b6100ed1803b4500e96403a4900e8f403a3600e8d403a3400e5a7c6161f3c524099410264e72e13100e1a7bf061f38124098410260e65603100ed1c03b4600ed1405a4b01292403a3f00e8f403a3700e8d405a3301652c0694901650c059410164ec059390164cf2c13100e4aecb12301612c0884901610c058410160ec058390160ce5403100e0adda0235e004c06a600165800896001618003d6e0271b403c6a00f1a403c6800f19803c6500f19003b6e026db405b6c00ed3803b4d00e96403a4d02692803a4600e91403a440268e803a390268e003969f145873f149cac507cb139c8c4c403869ef81867004994c107ca03992c0c403b4f00ed3803b4d00e93c03a4d01e92c07a4a00e91c07a4600e9178c24401e8ec07a3a0128e40794b0325240794301e5040793b01a4e40793301a4c40392b03248c0784b03a1240784301e1040783b0220e40783301e0c40382b03a08c0c81300f17c03c5b00f15c03c5300ed3c03b4b012d2803b4700ed1803b4301293c04a4b01291c04a4300e56c0395303652c0d94300e4ec039330124ac0492300e16c0385303e12c0f84300e0ec038330120ac0482303604c06a58ca890006958f105300594400ed532925001a9200795c02655005948f111b007c6000ed9003a3402258003d6ef191b403c6900f197c546100ed67a334a00ed1803a6a00e9a32824200e8ebc314e02652809946c8c5080392d00e1a7bd0615dc087c20195c004403b4f036d2c03b47036d0c06a4200e8e80694f01e5380694b016528069470165180694301a5080392d04212c1084300e0ec0d83301a0840681b0220640681301a0440895894850007858ef013005844 15 32767 6 63 11 2047 22 4194303
def cc_54_31 : Nat → List (Nat × Nat) := unpackCursorV4 0x9f3d236e1ab3dd66b42b77d642ab45473e6f7cda11ac224c4268c42286c60d8017102c08016 0x12d3c07b4e012d3404b47012d1404b43012d0804a4700e91804a450128fc04a3e0128f40994b01e50c0493b0124cc0492b01a4a4049230124840984b01e10c0483b0120cc0482b0220a4048230120840d81300ed2c04b4a00e93c03a4e00e92c03a4301e90803a3f00e8f803a3d02652c0794300e4ec0393900e4cc0693100e4ac0392302612c0784300e0ec0383900e0cc0883100e0ac0382362c04c07b4f026d2c09b4701ed0c06a4201a4fc0493e01a4ec0393a01a4dc0393601a4cc0493201a4b40984b01e10c1083b0420cc0681b0220640681301a04407b4f026d2c09b4701ed0c09a4b01e90c0ba3b02e8cc079420220fc0483e0220ec0383a0220dc038360220cc048320220bc0682e02208c0682201e077ed455fb4d5407a4fed893409a4b02691f9024501e90c07a3feb48f409a3bfc88e409a37fc48d407a33d9c8c40994b01e50c0993bfc04e407933c784c6ea12bb6448c0984b01e10c0983bfbc0e4078338f00c60202b7a008d8901301697c05a5b01695c05a5301693c07a4d01692c05a4701691405a4301e8fc07a3b01e8dc07a3301656c0595301652c0594301e4ec079330324ac0c92301616c0585301612c0584301e0ec0783303a0ac0e82303204c06a600125800c95401e530059440225800486003a1500784c01611005d6e02b5b404d6c0171b805b59016d2405a6a0169a405a6801699803a6500e9900aa6101695805a550168e805a3600e8d405a340165a7e4161fb05640a95102a4a6d81210161a7dd061fac1640a85102a0a5e702100ed6c04b5900e95c03a5600e95403a3b0168e803a3700e8d803a3300e56c0695900e54c039510164ef3213300e4ac0392900e48ed612100e16c0885900e14c038510160ee5a03300e0ac0382900e08de502161c04c06a6000e5800896000e18005d6e0171640ab6d016da804b69012da005b66016d9405b6402ad3405b4a016d1805b45016d1005a6e02a9b403a6c0169380aa4d02a93005a3e0168f405969f8c586e9139b544c7e8129b3448405869f70186010397900c7e702977008404b4f012d3404b4b012d2804b47016d1804b45e3cd1004a4f00e93804a4d0128fc04a3e0128f40594b03650c0493b0364e4049330124c40492b01a4a4049230124840584b03e10c0483b03e0e4048330120c40482b0220a4048230120840d81301a9a2d42300125a3e213c00e4d005c54b4c90006a380125300a94400e4e3e236c012d8003a64016910089600175b805c59f90db405b69016d97e3361ec4d3405b450169a805a6801692ad2232f844f80a93a02a4dacd1320164b405869f6c18586021f800657f011 15 32767 6 63 11 2047 22 4194303
def cur_54 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_54_31 (Nat.sub p 992)) (cc_54_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_54_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_54_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_54_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_54_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_54_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_54_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_54_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_54_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_54_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_54_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_54_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_54_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_54_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_54_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_54_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_54_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_54_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_54_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_54_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_54_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_54_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_54_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_54_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_54_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_54_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_54_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_54_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_54_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_54_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_54_0 p) (Nat.blt p 32)
def f_54 : Nat → Nat × Nat := unpackForestF 0x7de8e7ef46bf7939fbc1c802d2fd6693f5959fac2cfac97fd64bbf3929f9c14fac94fd64a3f036df81b0fc4db3e027df0019f58a9fac547d86dbec361f6130fb4db3d807dec02ef5829fac1440168fe8a4ef45237a24a7d105200a4bf38a4f9c127b86bfdc35df289cf940e7b86a7dc351ee124f851b7c28c3e246cf08a7784067b82a7dc151eea36f75187ba4c3de46cee8277740bbb80a7dc05100523f5516bb56d9d5457ebdaf7651b3af2a7d846cebc29f5515baa6b5d5356ea89cf540e40147fcb35ae9d3672cd5fa14bdd236ce84a9f44db3a10a7cb356e59a7f2cd3b9669bcb25ae592b72c91b994adcb23ee5894f2c0a401477c045ae48a8724143808adc035ae3d28700d5b804b5c6250e012b7008fb80473c4019e00a1f0c55b80283c1a51e0c1770010f810adc00410051bea915f546afbe25cd51a3ef49335468dbc24cd51a2ed48ff72257b9123dc815ee408f6a47db7b4bdbda3ed48f76d033b5133dac176d40cf54689b4344d512d6ccd13544afae234d8da26b856f61689ae153d7da26b816f5d689ae053d512b6a893b5449baa23ed5da26a88f754253aa02900519e84d3f42697a8568d09a3e9d15342687a114ed08a36844fb4226da1b4fd0da5e8d5a34368fa2454d0da1e84064012979a35bcfa3167c5bb346af9a25acd0ad66855b394ad9a13ecd09b66ad6f356af9a0190049de64db6ec8af98135bb1ade471bb2d28b91c6cc8e316531b3298c191a62c8cb76465b7232d992018c8cb15d8d5f212697634bbb1a3dd856b1c6db8e355bb0abe1297f196d984a5bc5c3061295f144b98a050c49b26240a3094a78635ec31a961893b0c48586152c2522e1216f090a776156c0a33604d9b036d981b54c0d2a60459aec27f8036cbf22bdfc97afc6ad7e256bb09f5e71aaf92d979c66bcdb55e6d9af46b17a254bccb35d84deec26d7612dbb5adddd1b2ed6af7601900499db916ee86c57416eb722bdb896adc2b56e156b8dab5b853adc2956e146b70a15bb16edd8af6e01900495db45168f8b766b6eb5caad9adb2cd6c569b6cb4db059a98acd2dd6696db34b659c062cd2c547c57b2e36d1ed5ec928947b4fa3da3d1e56ac48db62455a3cabd62d7ec18d958b5bafc30562d5ebc6b95e050aea325740e2b16a75a34ead1a156897ab44a55a152ac5a2d6216eb10a747956aaab355519aab8d955c54aadaa55459a8f29f5435ea922b548d5aa58d952257a3ca751e52a9aad55016ca6ab35351aa9a8cd4dc58a6daa53459a8f28f47946a54ab52a5529503147942a3c96d2116e916d948457a3c0c80248e7369f39b4ba2eb44e6d1e898a939b439cd25ce690e7347739a339cc275004ae812b9401239cc234e60fa7b2973e14c9eca1ce60da7469f3a34b9deb44e8d1e758a93a3439cc1700212e5c6b737c629bc374b8d5e6d48d2e25b9ad334b88ee694cd2e233970ad4b816a632573215498c91cb815a614ad2e03e9701b4bad6e5d6af2e02e0041dcb4db6048af2c035811adc971ba5508b25c6c92e314a31b2518c12596292c374961b64b0d92602c92c31408d5e490690234b811a3c8c1324548d0225b90d334088ee410d91f2668fcad47c092044670205a8e9b6c74d56040af10a5f8ddb644296e352c110a578c92e464542306c91812888529c54d7a2a6a51524e8a92145414a2148b1095b884a9c4c552212571116c888b2444552212470205686a33434d9a1b6d90db5486d2a43419a0407f0c36c8522bc2c97a146ad0a2568101f4171aa110d905c6682db5416d9a0c6b10625482c334080de0406d0335b81e3640cd5e0405d0201d00419bd716e006c50006e7ae2bbfc959eb4b6fe2667ad25bf4999eb486f595a7ac2d3e84edf52a8fa1337ac2b3e4d59eb09cf584a7ac233d6109ec8b6f64577ac170020ade908ac745b771b73cc155dc6d8ee362789b63c4d81dc2c4ee06e77036bb81b1dd058ee06263a2bbb51b58e6aeec044639a7b1cd1dd50b8ea2566392dba49998e496e806c7353339c569cd048c72436382d3931b5c98aac70576c1afb8d1b1b06b6e21606c1abb82d71c12a0dfc646fc9c360d4db969cdcb426e52f372949b90a4d83456c0adb6054db52a8d813b6c4b6362591b12a8d81336382b353599a98ccd546c6aa2a354d51a90ccc704f69daf347159a36acd246c68d2bb1c1398e094ccd6a67c36333599998d4ccc6666a2c334d51990ccc704763823328159940a8ca02c6382132116d916d8c84576381731c07401046c604c629a2b14114028b6c40645fdb6afe989854c0bf9625fc372fe1b57f0d8c003c5fc3100515d7d0b8bdb565ec1a804d6d790a8b846d5c1312ec981702c4b806e5c036ae01b171098b8062009abadc1b168accb44665a022ad3159696b4b4044009a7acc1b15f8ccafb6657dab2be0d5606acb025a57c1a004d2d48ad4ae06c522b32911a9590d8a4466521b52ac1b1486cca425254d28290549480bca405d52e2b296d694b6aca5a5a52d2b290171490c8a4052009a3a8c0d14069ca0242500a1280139410a8a00424c62a278d113d4689e06c4c5b32751513106a9aa3e4d51926a4c935064993444cda226496931068013434bc2224cd3d2d0689334b4aeb424cd1d278a89434449c1a24cd0c024b48e35b486362429b1210d88e35747c2e23a9151d2b48e2560092122516d176d88ba6c45c3622515d150b889b4544cad2249580246488044415a7a1c0d10569686568415a3a111510968884034415a1a0a909054640115a3cdada011b1002d88006c3cdab9e6968fb4ac7e14a3ec921e68c8f90b87a2453d0ad1ea550f52887a1223ccab004508e18b67736c3b8b61dc1b0e18ae70a5a3a52b1d4528e924870a4239c2e1c4d14e22b47195438ca21c44c8e12ac0113237c221aad3cdd0686ab4b36ab41b4170d568e6b45435da21ac0d0d56860105a342369a1154d06da683550082b914d7ccd8d84535b329361949808a6ae63b5c31d28187190c34706235430d1a114d4cbb69c602342eda1176974bb2a45e1502ec29114d148a4be5c36c2292d96adb0b56c0452572c9a8164970ae6c85724c2bd2a15c9108a4a65335d299271548d0a64845315229ca814c1488a48a50c54285b6142d90a16a84523f271aa1389b09c4c84e2542291d9291a0948c04a45425da0128d50956804a2542291b924d408b68845a6c23d2011c8d08b4c84623422d2a1148cc020ac40d6620633102d548168a4146c20a2a104d50810cc0104f1f9af0fc974718ac38b561ed2a0e296c796d838a571ca2d0e5158726ac3934e1c92d0e49587148a0104e008250c75a86c6d83606c18eb30c71a8638cc31b5d18da68c6d14648b03235418c3300411c5f47a2f93017c180041184e6b62e04416a360b41b04e6ae2ba4915d2289c1585149e28a4b14dae0a291c51486270541381e09c0d0020841f4660fa2b07cd983e6ac2336c119aa08c9503e0cc21354109a20849503e0bc1fb5c0fda207c1580207e1e3440ba2d8749b02e8ae1bb5d0dd2f05cd58318b418c560c5ad062d583149c173460bd1b05c9580207c0103a062350531b0290d80c4660622d04b5a0250b80c456061b5030d98186b40c356079ac03c950180cc0db5806d2a030178194880c0560081b828928142400a0200081b00716c110a807b6c03c3600715c0c6920634500c2b00cd3c066960425c019a380cd0c030a80184c00c220040c8010260001f 10 11
set_option maxHeartbeats 0 in
theorem rc_54 : dagCheckRootsV4 m_54 g_54 ep_54 1011 bds_54 (dagTraceF m_54 s_54 9 f_54) (cur_54 0) s_54 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_54_0 : treeBlockF 0 32 (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_54_1 : treeBlockF 32 64 (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_54_2 : treeBlockF 64 96 (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_54_3 : treeBlockF 96 128 (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_54_4 : treeBlockF 128 160 (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_54_5 : treeBlockF 160 192 (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_54_6 : treeBlockF 192 224 (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_54_7 : treeBlockF 224 256 (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_54_8 : treeBlockF 256 288 (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_54_9 : treeBlockF 288 320 (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_54_10 : treeBlockF 320 352 (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_54_11 : treeBlockF 352 384 (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_54_12 : treeBlockF 384 416 (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_54_13 : treeBlockF 416 448 (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_54_14 : treeBlockF 448 480 (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_54_15 : treeBlockF 480 512 (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_54_16 : treeBlockF 512 544 (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_54_17 : treeBlockF 544 576 (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_54_18 : treeBlockF 576 608 (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_54_19 : treeBlockF 608 640 (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_54_20 : treeBlockF 640 672 (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_54_21 : treeBlockF 672 704 (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_54_22 : treeBlockF 704 736 (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_54_23 : treeBlockF 736 768 (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_54_24 : treeBlockF 768 800 (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_54_25 : treeBlockF 800 832 (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_54_26 : treeBlockF 832 864 (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_54_27 : treeBlockF 864 896 (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_54_28 : treeBlockF 896 928 (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_54_29 : treeBlockF 928 960 (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_54_30 : treeBlockF 960 992 (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_54_31 : treeBlockF 992 1011 (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) = true := by decide +kernel
theorem nj_54_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_54_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_54_1 h1 h2)
theorem nj_54_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) i = true := block_join nj_54_1 (fun _ h1 h2 => treeBlockF_at nb_54_2 h1 h2)
theorem nj_54_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) i = true := block_join nj_54_2 (fun _ h1 h2 => treeBlockF_at nb_54_3 h1 h2)
theorem nj_54_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) i = true := block_join nj_54_3 (fun _ h1 h2 => treeBlockF_at nb_54_4 h1 h2)
theorem nj_54_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) i = true := block_join nj_54_4 (fun _ h1 h2 => treeBlockF_at nb_54_5 h1 h2)
theorem nj_54_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) i = true := block_join nj_54_5 (fun _ h1 h2 => treeBlockF_at nb_54_6 h1 h2)
theorem nj_54_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) i = true := block_join nj_54_6 (fun _ h1 h2 => treeBlockF_at nb_54_7 h1 h2)
theorem nj_54_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) i = true := block_join nj_54_7 (fun _ h1 h2 => treeBlockF_at nb_54_8 h1 h2)
theorem nj_54_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) i = true := block_join nj_54_8 (fun _ h1 h2 => treeBlockF_at nb_54_9 h1 h2)
theorem nj_54_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) i = true := block_join nj_54_9 (fun _ h1 h2 => treeBlockF_at nb_54_10 h1 h2)
theorem nj_54_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) i = true := block_join nj_54_10 (fun _ h1 h2 => treeBlockF_at nb_54_11 h1 h2)
theorem nj_54_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) i = true := block_join nj_54_11 (fun _ h1 h2 => treeBlockF_at nb_54_12 h1 h2)
theorem nj_54_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) i = true := block_join nj_54_12 (fun _ h1 h2 => treeBlockF_at nb_54_13 h1 h2)
theorem nj_54_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) i = true := block_join nj_54_13 (fun _ h1 h2 => treeBlockF_at nb_54_14 h1 h2)
theorem nj_54_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) i = true := block_join nj_54_14 (fun _ h1 h2 => treeBlockF_at nb_54_15 h1 h2)
theorem nj_54_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) i = true := block_join nj_54_15 (fun _ h1 h2 => treeBlockF_at nb_54_16 h1 h2)
theorem nj_54_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) i = true := block_join nj_54_16 (fun _ h1 h2 => treeBlockF_at nb_54_17 h1 h2)
theorem nj_54_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) i = true := block_join nj_54_17 (fun _ h1 h2 => treeBlockF_at nb_54_18 h1 h2)
theorem nj_54_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) i = true := block_join nj_54_18 (fun _ h1 h2 => treeBlockF_at nb_54_19 h1 h2)
theorem nj_54_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) i = true := block_join nj_54_19 (fun _ h1 h2 => treeBlockF_at nb_54_20 h1 h2)
theorem nj_54_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) i = true := block_join nj_54_20 (fun _ h1 h2 => treeBlockF_at nb_54_21 h1 h2)
theorem nj_54_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) i = true := block_join nj_54_21 (fun _ h1 h2 => treeBlockF_at nb_54_22 h1 h2)
theorem nj_54_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) i = true := block_join nj_54_22 (fun _ h1 h2 => treeBlockF_at nb_54_23 h1 h2)
theorem nj_54_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) i = true := block_join nj_54_23 (fun _ h1 h2 => treeBlockF_at nb_54_24 h1 h2)
theorem nj_54_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) i = true := block_join nj_54_24 (fun _ h1 h2 => treeBlockF_at nb_54_25 h1 h2)
theorem nj_54_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) i = true := block_join nj_54_25 (fun _ h1 h2 => treeBlockF_at nb_54_26 h1 h2)
theorem nj_54_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) i = true := block_join nj_54_26 (fun _ h1 h2 => treeBlockF_at nb_54_27 h1 h2)
theorem nj_54_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) i = true := block_join nj_54_27 (fun _ h1 h2 => treeBlockF_at nb_54_28 h1 h2)
theorem nj_54_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) i = true := block_join nj_54_28 (fun _ h1 h2 => treeBlockF_at nb_54_29 h1 h2)
theorem nj_54_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) i = true := block_join nj_54_29 (fun _ h1 h2 => treeBlockF_at nb_54_30 h1 h2)
theorem nj_54_31 : ∀ i, 0 ≤ i → i < 1011 → (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) i = true := block_join nj_54_30 (fun _ h1 h2 => treeBlockF_at nb_54_31 h1 h2)
theorem nc_54 : ∀ i, 0 ≤ i → i < 1011 → (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 1011 (dagTraceF m_54 s_54 9 f_54) cur_54) i = true := nj_54_31
theorem lb_54 : LowerBin m_54 s_54 g_54 10 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_54 kn_54 sub_54 gl_54 rc_54 nc_54

def m_55 : Nat := 0xffff0000ffff0000
def s_55 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_55 : Nat := 0x115000003770000
def ep_55 : Nat := 0x262000000000000000000000014000000740000010400000300000001100000032200000115000000440000
theorem epk_55 : ep_55 = edgePack 0xffff0000ffff0000 g_55 := by decide +kernel
def bds_55 : List (Nat × List Nat × Nat × Nat) := [(m_23, s_23, 5, g_23), (m_28, s_28, 5, g_28), (m_45, s_45, 5, g_45), (m_31, s_31, 5, g_31), (m_6, s_6, 4, g_6), (m_11, s_11, 4, g_11)]
theorem kn_55 : KnownBin bds_55 := by
  intro b hb; simp only [bds_55, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_23
  · exact lb_28
  · exact lb_45
  · exact lb_31
  · exact lb_6
  · exact lb_11
theorem sub_55 : ∀ b ∈ bds_55, 0xffff0000ffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_55, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_55 : ∀ b ∈ bds_55, canon b.1 g_55 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_55, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_55_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe5be0bc1bc09739609607cd7c07c07a17a066a66066066066060360060060046d4604604604224204013e128b033001 0x74620e538f8a11d13a0726c744d01d2f252520749a709281d2303a45482bc845481ca70394d0927a124e8249b201353c2680e4b8e0968301d3602a16d782da91123d3246a0e4f4c09c8393506262161789823130361404c08078a89a05c5e0b8a45893469228394d0e2920e514a0a09304e2607c3d1401ca60e1400b6bc16d4889a71034a1a68c30d0859270393d092720e4d42498839251409c189301c260413407068165782ca90814e0e2941451818a10493a0926c081381c13038169269f08d0df127b823f6446e0e53d58a18393f4c2760e4dcd0998492b0724e1613cb81f920371204e0407c1c0b8001f 12 4095 5 31 11 2047 19 524287
def cc_55_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x88c8808808618608606cd6c06c06a16a06a054b5405025005005004a32b02a0281280280090061060060060022001000 0x6e69b04d25f9a2bb3417447c0e53424a483945092820e4942c268584578068f4d79d9a93a25e6848cd08d81c9e849390726a124c424949103d7206a2c095b01a3745e6a8a4d0939a11f0394d092920e51424a0839256609a341141ca231044078a0b8931682630451074ba0e939292104a3a0746c0e57578a72814a5828c84508249d049360b0ba160742c0aaa0440749c0e9341d229c242094740e8d948af281520728c0e514249d049360725c704b4380ea70153e2688c4d1100a1d12c 12 4095 5 31 11 2047 19 524287
def cc_55_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x3e1f0f0cee43209044620f20f0402001 0x12c4d2422ec83516e49b309141ca6ca1490728aa05042c2e8584d0b08b100d2212e4434d620832117641aebb23d8e46ac05441c9ec61390726a844c42c1e8583a8a06c160d6181a4005c 9 511 4 15 11 2047 19 524287
def cur_55 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_55_2 (Nat.sub p 64)) (cc_55_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_55_0 p) (Nat.blt p 32)
def f_55 : Nat → Nat × Nat := unpackForestF 0x25245964d2514902d3e1b5d868d61939860da234d860d00b437ed26005c7ed140a4f72d79e03472d49ca5e720d40a3f67179b034671499a3e661340a37621116451585396a4c5a13161460250d50444e57939524e054093b36948d95e444d1101436548d9353e508d9343a4d0d92d360540933308d4c139020fc9a4d2a4d09941260f8083714d38534a1d140714014d18534214938504e0209c114e04528324c04518213404508104e0207c001f 7 11
set_option maxHeartbeats 0 in
theorem rc_55 : dagCheckRootsV4 m_55 g_55 ep_55 77 bds_55 (dagTraceF m_55 s_55 7 f_55) (cur_55 0) s_55 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_55_0 : treeBlockF 0 32 (dagCheckNodeV4 m_55 g_55 ep_55 bds_55 77 (dagTraceF m_55 s_55 7 f_55) cur_55) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_55_1 : treeBlockF 32 64 (dagCheckNodeV4 m_55 g_55 ep_55 bds_55 77 (dagTraceF m_55 s_55 7 f_55) cur_55) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_55_2 : treeBlockF 64 77 (dagCheckNodeV4 m_55 g_55 ep_55 bds_55 77 (dagTraceF m_55 s_55 7 f_55) cur_55) = true := by decide +kernel
theorem nj_55_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_55 g_55 ep_55 bds_55 77 (dagTraceF m_55 s_55 7 f_55) cur_55) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_55_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_55_1 h1 h2)
theorem nj_55_2 : ∀ i, 0 ≤ i → i < 77 → (dagCheckNodeV4 m_55 g_55 ep_55 bds_55 77 (dagTraceF m_55 s_55 7 f_55) cur_55) i = true := block_join nj_55_1 (fun _ h1 h2 => treeBlockF_at nb_55_2 h1 h2)
theorem nc_55 : ∀ i, 0 ≤ i → i < 77 → (dagCheckNodeV4 m_55 g_55 ep_55 bds_55 77 (dagTraceF m_55 s_55 7 f_55) cur_55) i = true := nj_55_2
theorem lb_55 : LowerBin m_55 s_55 g_55 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_55 kn_55 sub_55 gl_55 rc_55 nc_55

def m_56 : Nat := 0xffffffff
def s_56 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_56 : Nat := 0x377177f
def ep_56 : Nat := 0x14080000000000740068000000000300060800000000032212200000000000441440
theorem epk_56 : ep_56 = edgePack 0xffffffff g_56 := by decide +kernel
def bds_56 : List (Nat × List Nat × Nat × Nat) := [(m_43, s_43, 7, g_43), (m_33, s_33, 5, g_33), (m_35, s_35, 5, g_35), (m_37, s_37, 5, g_37), (m_40, s_40, 5, g_40), (m_38, s_38, 5, g_38), (m_8, s_8, 4, g_8), (m_32, s_32, 5, g_32), (m_7, s_7, 4, g_7), (m_12, s_12, 4, g_12), (m_10, s_10, 4, g_10), (m_14, s_14, 4, g_14)]
theorem kn_56 : KnownBin bds_56 := by
  intro b hb; simp only [bds_56, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_43
  · exact lb_33
  · exact lb_35
  · exact lb_37
  · exact lb_40
  · exact lb_38
  · exact lb_8
  · exact lb_32
  · exact lb_7
  · exact lb_12
  · exact lb_10
  · exact lb_14
theorem sub_56 : ∀ b ∈ bds_56, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_56, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_56 : ∀ b ∈ bds_56, canon b.1 g_56 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_56, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_56_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xe801ca1b9407280e405c7078e06fc8dd0bb5171b46244be1b7032c8653d59cad39026634c429299173a2c0c4066fe2bc8d1789633232419b402c0001 0x6c6804c5806c5406b54049581e15405a401b04005a3006d6803b5c05b501c25c1a25419244049281812408b5c05b5003a54082440892405b5808b5403a5c08934039282045f06c5b06c5a06c5706c561f4531d35f06b5a06b5706b5604b4f04b4e04b4d08a5f06a5b06a571725308a4f03a4d1624b05a4908a4703a451524305a4108a3b08a370695f0495b06957049530493b04939049310712f0492b0892a0892708926049230492f0492b049270492306a4f06a4b06a4706a430494f0494b0494704943049350492f0492b049270492305a4f05a4b05a4705a430494f0494b04947049430492f0492b049270492303a4f03a4b03a4703a430494f0494b04947049430392f0392b039270392306a4f06a4b06a4706a430494f0494b04947049430492f0492b04927049230684f0684b06847068430882f0882b08827088230481306b5f06b5b06b5706b5304a5f04a5b04a5704a5304a4504a3f04a3b04a3704a331315c06956121540593e1113c03936101340492e0f01806b6405b5803b5406a6405a580d254039260392506c5a03c5603b4e05b4d03a4e05a4d03949049410392603925038420b04006c5a06c5605b4e05b4d04a4904a4105a3905a310394d039450893d081350392a0392605a3003b5c05b5005a5803a5408244039240c45f06c5b06c5708c5303b5f05b5b05b5a03b5706b5605b5303b4f05b4b05b4a03b470a34605b4305a5f05a5b05a5a05a5706a5605a5305a4f05a4b05a4a05a470924605a4304a3f04a3e04a3d0695f0495b06957049530894f0494b07147049430393b0393a049390393703936049330493103927039260392506b4f06b4b06b4706b4303a4f03a4b03a4703a4303a3f03a3b03a3703a330494f0494b04947049430493f0493b04937049330392f0492d0392703925039230684f0684b06847068430883f0883b08837088330382b0481306c5f06c5b06c5706c5303b5f03b5b03b5703b5303b4f03b4b03b4703b4304a5f04a5b04a5704a5304a4f04a4b04a4a04a4708a4604a4303a3f03a3e04a3d03a3703a3503a3303a320395f0395b0395a0395706956039530394f0394b0394a0394708946039430393703936039350392f0492e0392d0381a0501808c5f06c5b06c5708c5303b5f03b5b06b5a03b5703b5603b5303b4f03b4b08b4a03b4703b4603b4303a5f03a5b06a5a03a5703a5603a5303a4f03a4b08a4a03a4703a4603a4303a3f03a3e03a3d0695f0495b06957049530894f0494b0894a0894708946049430393f0393e0593d0392f0392e0392b0392903923039220492106c5a06c5606b5a06b5604b4e04b4d05a4905a4105a3905a31039490394104939049310492d0392a039260492506c5f06c5b06c5706c5303b5f05b5b03b5705b5303b4f05b4b03b4705b4304a5f04a5b04a5704a5304a4f04a4b04a4704a4304a3f04a3d03a3b03a3a03a3703a3604a350495f0495b0495a0495706956049530494f0494b0494a0494702146049430493f0593e0493d0392f0392e0392dc034fbe34bbd347bb343b924fb724bb5247b0243ae23fad23b9a2378d2338414f7814b4c147241432313f2113b141370e1330612f0412b03127011230001f 15 32767 6 63 11 2047 20 1048575
def cc_56_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe02f80be02ec3bb02dc4a83ea00a802a00a802904a402900a0124cd8731ecc7b01ec07b01e427901e4074157d54958dd22e242260410004 0x362c3514c780801a950249432124740500e9342d2483a450b482f88f5e91cbb235724621255424a4849410927a124e4249a849310d8b0d453024a0340400d4a8124a19092310286e47ed88ed991bb02330928a124fc249d8493709266124bc24958492709246168fc2d1d85a370b466124fc249d8493709266124bc249584927092460e8fc1d1d83a3707466124fc249d84937092660e4bc1c9583927072462a131502006a5409250a049138140a8245847eac8ed491ba62330927e124ec249b849330925e124ac2493849231507e2a0ec541b8a8331505e2a0ac54138a8230902728d3e49a5c43478068612954252784a4b0948e1290c251f84a3b0946e128cdf8a6381465e288164f9709e039365a268124b9280c06c560d6ac2297c352d86a57114a6168e41d1a8695f092b61a55c24a9849494426a224bc249588927092461b168362b06b560749a169241d2285a410925422498362f86c570d6be1ad6c35ab86b531169622d1c252f84a5b094ae1294c252684a470948a128fc251d84a3a0946e228d825198495f092b61256824ab86956092a61251d10a3049450927e164f8249d8393a0926e0e4d82499849320d8d01b15035aa1e1540dac81b19035ae04b44 14 16383 6 63 11 2047 19 524287
def cc_56_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x89162018802200880218286021808212080820204180060008001fc17a1571e34a0d002f14a462708981260084517284c412043450424004 0x352a04928c2249800a2f81206b54b649968900242a5803cae068120b2901050034a0049484d0242a5104c9e088120b339a686b4b0d68e1ad14352586a47cc47f948ef111bde233092961252424a08693f092761a4dc24998692f092561a49c24918484bba07f700eec81bd6033aa05f500ae9813ce023098be13178262e86b5fee6ba1ad6c35ab86b550d6a7d8d3435a586b470d68a1a97c1d2e86a5b0b4b21a95c1d2a86a530b4a21a92c3523f423fe4477b88df41198494b0929212504349f8493b0d26e124cc34978492b0d24e1248c34294d0507c2a92c5102c9e0393458030f45502ca6039440b278224d1580c3513407248a8101e0a20593c07268a8062300a06d68904b81294238ae0395476288164f01c9a4505052030c85102c9e03934500309c0a1d0a20593c072689c0604c0a06b64094710c8d1c8aa0594c07289084d2081c260180925e124ac249384923 14 16383 6 63 11 2047 19 524287
def cc_56_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xf647b03d81ec0ea3673a1c8d4e5c3ae0140c9c142320050007823031608a825402220f082940c204082001000800010000000000 0x6d688015c0395803954049500593c039347f05006b6404a387d234049387c1347b03806c5a06c5606b5a06b5604b4e04b4d03a4d05a4903a4505a410495d04955049390493106c5b06c5706b5b06b578234f8134b7e3477a34304a5d04a5704a5504a4f04a4b04a4704a4304a3f04a3b04a3704a330495706956049550494f0494b0494a0494779146049430493f0593e0493b0393a0493703936049330493204c5a04c5606b5a06b5606b4606b4503a4d05a4903a4505a41732396d2310693d0693506c5e06b4503a5d03a550494906852670507536c06b6406b5403a6c05a606606003a447346c08a6c05a6806a6405a6065060630307005c6305003c6c06c6803c6471460620606f04006a546b124600406b35c03a5c05a50610500985c600506d46c03b6c05b606c26c06a6406a54049286a1245e0606902806b450494906b546404c63040 13 8191 6 63 11 2047 20 1048575
def cc_56_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc03700d812f1c94a24048431e0c6a39a806a01a806611980621158c4154ad629089c22604980211484021007050a4828008080860200002 0x9e05c9d054058440583c08b4f08b4703a4f03a4b03a4703a4303a3b8914f7f14b6f147451430893b089370392f0b12d0392b039270392503923ab04faa04ba9047a40430583ba301fa201b9f0179c01303c5f03c5b06c5a03c5703c5603c5308b5f08b5703b4f03b4e05b4d03a5f03a5b03a5703a5303a3b03a3903a318815f7e15b6e157441530394fac14d0394b03949039470394503943049410893b089370392f0a12d0392b039270392503923038429b0400592f0392b039270592303a4f05a4b03a4705a430694f0694b06947069430592f0392b039270592303a4f05a4b03a4705a430494f0494b04947049430492f0392b039270492306a5a06a5605a3e03a3a03a3605a328715e7d15a6a156431520593e0393a03936059326b35c03a5c05a5093050321440593c039349101803a4f05a4b03a4705a439514f9414b92147901430592f0392b039270592303a4f05a4b03a4705a438614f7b14b69147411430592f0392b03927059230984f0984b0984709843058230981f0981b098170981303b5f05b5b03b5705b5303b459925c06a569825405a3e8515f7a15b68157401530593f0393b03937059330492997128961258f1248e02806b6406b5405a5806a5403b4406c5803c548a14c049408904006a6406a5404928871248602806b5506b4505a4903a458c23f8b23b882378523304959069450693f0493b06937049330692f0492b069270492304948831440594c039440593c0493808934049300593c03934 14 16383 6 63 11 2047 20 1048575
def cc_56_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xa39f258a3e345c88712fc49d8831a6543c7ea8fc01ccb39806928b0894081fa2199816702c005800a041208240048008040628081010002000400002 0x6b5606a5b06a5705a3903a350695b069570694504939069350692f0692b0692706923bf03806a5f03a5d06a5b05a5906a5703a5506a5305a5108a4d06a4b06a4706a4508a3b08a370695f0695d0695b04959069570695506953049510694d0694b06947069450693d0693b06937069350692f0692b069270692303a3d05a3903a3505a310692a0892605a3903a3504939bc1350892f0692b089270692306b5508b4d08b4503a4d03a4903a4503a410392a0392608b5508b4503a5903a4503a3f03a3b03a3703a3304949ba1450893f0693b08937069330392f0392b039270392303c5a03c5606b5a06b5605b4e05b4d03a5d03a5505a3905a310694d0494906945049410592d0692506c5b06c5703b5d03b5703b5503b4f05b4b03b4705b4303a5703a5603a5505a4f05a4b05a4a05a47b824605a430695b069570694f0694b06947069430593f0593d0393b0393706935059330592f0592d0592b049290592706925059230492108b4d06b4b06b4706b4503a4b03a3f03a3b03a3703a330694b069470693f0693b06937069330392f0692d0392b0392703925039230584b0883f0883b08837088330681f0681b068170681303c5f03c5e05c5d03b5f08b5d03b5b03b5703b5503b5308b4d06b4b06b4706b4503a4b03a4903a4103a3f03a3b03a3703a330395f0695d0395b03959039570395503953049510694b069470693f0693b06937069330392f0692d0392b03927039250392303852b605003a5505a4905a4105a3905a31b414d049491a145049410893d19135b224a1a24605a3e03a3a03a3605a320694a181460593e0593203b5503b4f05b4b03b4705b43b324605a3e0894f0694b17147069430593f0393b039370593304929b112506b5a06b5603a3d03a3903a3503a310392a0392606b5603a5f03a5b03a5703a5303a4903a358c15f8215b741574a15304939af1350392f0392b039270392308c5f08c5703b5f05b5b03b5705b5303b4d03b4703b4505a5f05a5b05a5a05a5706a5605a5303a4703a4603a458b15f8115b72157491530894b089470593f0593d0393b0393708935059330592f0592d0592b049290592708925059230492106c5a06c5605b4d05b4503a4903a418a15e4815203946039450893a089360392a03926a8040a6014a6044a8154058440583ca702ca502403934a1258a0250 15 32767 6 63 11 2047 20 1048575
def cc_56_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x102117811 0x6e9a0dd140f2682e4903c8a0b9041a9d0f13606e8a11954172481e4508c76118ddd8aa82549c128a0d4ec749b8612f06a561149c1a918364b06c8e0d52c1aa38352f06a560d49c1a918344b0885e110ac2213844230683e0d06c1a0b83413 11 2047 5 31 10 1023 19 524287
def cur_56 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_56_6 (Nat.sub p 192)) (cc_56_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_56_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_56_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_56_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_56_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_56_0 p) (Nat.blt p 32)
def f_56 : Nat → Nat × Nat := unpackForestF 0x304a280b4fbf07002d2c05a3de13501687745140527dc246014976c1400523da14db148d6492ac49280a43af26a028fc051dcd94d9c09f3812e7023d2954a50594c11294124e0439c03f3806e812c502509c02f3a172742a4e0139b080028de392e472548e2511c49640a7c814b930a12051e440c481438e2491c0a00519c2a3f8547712532242042a37862490c0a215198094f83288f2d3de5a5bf95c7f0a0f2d1ded1a3d9347b070f2d0de4a30094b4d6ba9ad35d5b626a3f738d89a8edbe303805c6f0809a8dda63634a6c6b6b8d2491a41426a334e69a9c8fd391db184c630809c8dd7c922f8285f0489c8cd381fa703b5a498b4901381bab83c570689c0cd3817a702b4e04e9e4d13c26280244f0889c08d3428009474b2884ad3c95a5a2a5c452b88c051142812b4741468824d1041c12b4325298728f4e51c9e0403946a740a0e518929463047e608ecd0a61a0403046e62490c41418233252884a4f0949a1323f2647654100991b93924270504c8cc940c009430127e44518049d8ac5f158a63c55055af8c25c1b0803095061220c124154a62a92c5521809370f2b81e5503c9e079340f030024cc352a03c5f0b0800ed181d23042440728e024bc140c0092b0124e0451804918001f 8 11
set_option maxHeartbeats 0 in
theorem rc_56 : dagCheckRootsV4 m_56 g_56 ep_56 194 bds_56 (dagTraceF m_56 s_56 8 f_56) (cur_56 0) s_56 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_56_0 : treeBlockF 0 32 (dagCheckNodeV4 m_56 g_56 ep_56 bds_56 194 (dagTraceF m_56 s_56 8 f_56) cur_56) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_56_1 : treeBlockF 32 64 (dagCheckNodeV4 m_56 g_56 ep_56 bds_56 194 (dagTraceF m_56 s_56 8 f_56) cur_56) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_56_2 : treeBlockF 64 96 (dagCheckNodeV4 m_56 g_56 ep_56 bds_56 194 (dagTraceF m_56 s_56 8 f_56) cur_56) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_56_3 : treeBlockF 96 128 (dagCheckNodeV4 m_56 g_56 ep_56 bds_56 194 (dagTraceF m_56 s_56 8 f_56) cur_56) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_56_4 : treeBlockF 128 160 (dagCheckNodeV4 m_56 g_56 ep_56 bds_56 194 (dagTraceF m_56 s_56 8 f_56) cur_56) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_56_5 : treeBlockF 160 192 (dagCheckNodeV4 m_56 g_56 ep_56 bds_56 194 (dagTraceF m_56 s_56 8 f_56) cur_56) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_56_6 : treeBlockF 192 194 (dagCheckNodeV4 m_56 g_56 ep_56 bds_56 194 (dagTraceF m_56 s_56 8 f_56) cur_56) = true := by decide +kernel
theorem nj_56_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_56 g_56 ep_56 bds_56 194 (dagTraceF m_56 s_56 8 f_56) cur_56) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_56_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_56_1 h1 h2)
theorem nj_56_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_56 g_56 ep_56 bds_56 194 (dagTraceF m_56 s_56 8 f_56) cur_56) i = true := block_join nj_56_1 (fun _ h1 h2 => treeBlockF_at nb_56_2 h1 h2)
theorem nj_56_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_56 g_56 ep_56 bds_56 194 (dagTraceF m_56 s_56 8 f_56) cur_56) i = true := block_join nj_56_2 (fun _ h1 h2 => treeBlockF_at nb_56_3 h1 h2)
theorem nj_56_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_56 g_56 ep_56 bds_56 194 (dagTraceF m_56 s_56 8 f_56) cur_56) i = true := block_join nj_56_3 (fun _ h1 h2 => treeBlockF_at nb_56_4 h1 h2)
theorem nj_56_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_56 g_56 ep_56 bds_56 194 (dagTraceF m_56 s_56 8 f_56) cur_56) i = true := block_join nj_56_4 (fun _ h1 h2 => treeBlockF_at nb_56_5 h1 h2)
theorem nj_56_6 : ∀ i, 0 ≤ i → i < 194 → (dagCheckNodeV4 m_56 g_56 ep_56 bds_56 194 (dagTraceF m_56 s_56 8 f_56) cur_56) i = true := block_join nj_56_5 (fun _ h1 h2 => treeBlockF_at nb_56_6 h1 h2)
theorem nc_56 : ∀ i, 0 ≤ i → i < 194 → (dagCheckNodeV4 m_56 g_56 ep_56 bds_56 194 (dagTraceF m_56 s_56 8 f_56) cur_56) i = true := nj_56_6
theorem lb_56 : LowerBin m_56 s_56 g_56 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_56 kn_56 sub_56 gl_56 rc_56 nc_56

def m_57 : Nat := 0xffffffff00000000
def s_57 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_57 : Nat := 0x115151700000000
def ep_57 : Nat := 0x1402000000000014000200000000010404060000000001101012000000000115151400000000
theorem epk_57 : ep_57 = edgePack 0xffffffff00000000 g_57 := by decide +kernel
def bds_57 : List (Nat × List Nat × Nat × Nat) := [(m_36, s_36, 6, g_36), (m_39, s_39, 6, g_39), (m_34, s_34, 5, g_34), (m_41, s_41, 5, g_41), (m_44, s_44, 5, g_44), (m_42, s_42, 5, g_42), (m_45, s_45, 5, g_45), (m_11, s_11, 4, g_11), (m_9, s_9, 4, g_9), (m_15, s_15, 4, g_15)]
theorem kn_57 : KnownBin bds_57 := by
  intro b hb; simp only [bds_57, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_36
  · exact lb_39
  · exact lb_34
  · exact lb_41
  · exact lb_44
  · exact lb_42
  · exact lb_45
  · exact lb_11
  · exact lb_9
  · exact lb_15
theorem sub_57 : ∀ b ∈ bds_57, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_57, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_57 : ∀ b ∈ bds_57, canon b.1 g_57 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_57, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_57_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x96012c02521ca4094811a3e340460281ab03020213b157600ec01d21ba407384d255a4034806786cf019a12e153dfa7224e209b4427bc1ad402c8001 0xe8a600e49009028203520f9a100e9383048403a3d0f0af0705483629c1a14201c9e80e4a80909c120420241e81207416060068280462900e978114a403a3e0c11900e5342e27c0593201c970164b4110b4048560241f0280c80705c0482d0240f0120640b0240481102c080441000d07008b5201d2f0229480749c152420a0a70165080727a0392e02c96822168090ac0484e0802100e0b80905a0481e0240c8160480902205810088a603c0f00b0200f03002c1401f148074bc07a5201d1f0488c80f2b40395601c9f0404c80725c0392d024268380f80d0640382e0341680e078070320381203408816040162780904c02c080241000b07007b5201d2f01e9480749c0c24203cad00e5580729c0a14201c9700e4b41009c068420241e80e0b80d05a0381e01c0c80e0480d0220581003e2d8c514c0f6b62f353169a180e97c074bc03a5b01d2b80e94c504a403a4f01d2700e90c4248403a3f01d1f00e8cc324640395f01cad81e568072ae0395601ca980e53c0729c039430b0a100e4fc0727c039330989900e4bc0725c0392d0242f81216c110b4048570242b01214c0909e0484e024218341080907e0483e0241981c0c80705e0382e0241680e07c0703c0381b01c0c80e04c0702404811010080168e007468069380249a00c490130780583804c1a0160c0130280412801c920260b00b04007b4b03da181e92c0f4860323301ca780e538072960394701ca181e5080727e0393301c9780e48c0b09e0584b02c2381610c0b07e0983e02c198160c80b05e0982e02c118160880703e0381e02c0e81f16c0f8a607b5b03da9814d0c074be07a5e02d2d80e95c0b4a605a5201d2781690c0747e05a33024af81e5780d2b604957034a981a5480929e069430249f81a4cc0925e0492d01c9580e4a80724e03926024928084900b0be0785e02c2d81615c0b0a60585202c278261380b0860584202c1f8260f80b06605832024178120b80905a0381f01c0f00e076b26974c343a4125ccc90dc6466e114f6b8a5b0c51d6e286aa13f54099a684bd2e2469504f458259dc11cd60865e03f2c0199280bc860463b01f1980d81805c020260001f 15 32767 6 63 11 2047 21 2097151
def cc_57_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8901110602832786402c0218002c105800af053e819f833805a34b40134d25063f2c7818e431c8039002d185020a00140028004430880023c0010000 0x1c1208b52114bc22949f1273d2420947a265382ca1059310b2421217844290483d0705a0e0681c0b07c5b118a61ed6c45a9c1343074be1696c2d2d03a570f4ac1694c1d2789a4e0b486169081d1f89a3e0b466168c824af8895e092b61255c24a9849520929efc53824a1849420927ef04f82499849320925e164b824968485f090bc1216c242b84853110a41213c24218483f090660e0ac1c15048290704e0e0982411848210702e0e0581c0a858200b4700e8d0249e069306a0780e0e1d01a038300f8a41ed783da903b4d70472d48c41caf079520729a0e4f43420858311305c1a088240e83815072481ed483d2f07a526c49cd49081d1e8395e0f2a40e4f41c968984e0d0841a0c42c108481d0702a1f16c3e2987b5b0f6a6e4d0c1d2f83a5e074b60e95c1d2987a520749e0e90c1d1f83a33092be1a56c34ad049570f2ac1a54c24a78994e0d2861a508249f8993e0d2661a4c81c978392e0925a0e49c1c9283923072440e17c3c2f0385b070ae0e14c1c290384f6e09c0e10c1c210383f6807c0e0cc1c19038270704c0e0941c0f8581e0703ab0981392803a4c644900e9111920089500b2900e5103c2806848090881e04159302024007478c08e01d1a1c23011280164e01c9a078400d070120d03c0803924080401205131281f24007478b88e01d1a1a23007278164c0241e0683006020229403c2807820114801e1003c1007c59588a21ed6559a883a5d074aa0e938452103a3e114640e5781caeaa14e46284a44f8e0990392a0724c0e4941c920485d090aa121383c210483e0f0640e0b81c1483822090421e080240e848160902a120501d2204844482780e490240a274524c6820e9341d1f152324a2bc8c5481ca6a213e342640e4a824268483e18064120741d1a04834 15 32767 6 63 11 2047 19 524287
def cc_57_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x96592a0a54047cb8e850e3dc36b8017000d725ae0328d6500ca01920aece5d02ba01548274d38d86f08de0190b2b9a55088c7866d0c0210202000010 0x96bfa4d7825ad84b57096a612d4825a687a5bcc4a6128ef111c84a33094622657c3cad87957132a6124fc1c9e8493b0b272124dc1c9a8493309262264bc4c918485f090bc1216c242b84853be0a41210424178482e0904718088240f8481b130341205c240b048132224812112e92e101340d25012492d0260583c07068160b034145c0240b0400e4d0781207c520f6b41e9783d2906a3db42620e4b42c94839250b2421e1783429068310d034380583e2907b5b0f6a61e97c3d2d87a570f4a6268fed9198495f0f2bc1a56c24ab869530d2a412534249fcb13e0d2661a4c824978692b0d2541249c6893069230d0be1e178342d868570d0a61a14824268683fb207c1a0cc34190682f0b05c1a0ac1c15068270704c1a08c2c1106a34ae69148972812604a48ac488129003c280484c0d08013178262ed4349a06820e5342ca4839450b28212174242a8483e0f06412084351c52452a26bd40d4825a68994d0727a164e41c9a85931090bd3814824268981a0902c26052712704a420947a164a424908485e090bb341383421048260d04a1a0741c0d038160d02a260503e2907a5e094a4128f41c96839250f0bc1a1482426848260d04a0e0681c0b07c5baa8a61297e992f04a5b094ae1294c252904a4f9e49c1290c252104a3d132be1e56c3cab899531329e2650c24978392d09256164a42493839250924612484242f8485e090b61215c2429cc0520909e121382421cb042090621207c240d8981a0902e1205824098b1240906924930509a0692809249141702c1e038340b0581a0a24012058200f6bc12d4825a687a520727a0e4d43c2f068520906c1a0d424168381a0702c0e510481207c5a0f6bc1ed4835a687a528a2820e4f42c9c839350b2621e1783429068410d034200583e2d87c530f6a41e97c3d2d87a570f4a62693e39218495f0f2bc1a56c24ab869530d2a41253e30a7069430d284124f424978692b0d2541249c3893069230d0be1e178342d868570d0a61a1483427c404e0d0861a108241e8682f0b05c1a0ac1c15068270704c1a08c2c110592007478168c1e89e0493884268124c0341c04834118a422d7845a904b4d80472f48c42ca0859311325c16488242f088520909a0e0f41c0d03816 15 32767 6 63 11 2047 19 524287
def cc_57_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xf403cc1eb23ac0de37702cd3ed19b402b08ac0280ca0028009432500824a0026860df13700a8d2904a40202480020007c111384011000010 0x4824804607f3607e26c7d2607b16c79160068280482403a3b03a330393b039337b1230383f0383b03837038330482f048230481f048130682804824792330593f059330592f059230483f048330482f048230481f0481b0581a048170481604813893518635084251812507c2330395d7a15c05951781500893f089330892f089230485d048410483f048330482f048230481f0481b0781a0481704816048130493c069307103c0683876034068306f02c6d02407c5204b5206b4d74239712310393d059390393505931068414d02e0682207b5204a527224e7124206a3d0392d0592903925059216004e068420683107b4307a436f2330594f049430593f059330592f059230484f068430483f068330482f068230481f0581b048170482c0682007b4307a436d2330394f039430393f039330392f039230484f068430483f0983e06833068320482f0982e06823068220381f0381e03817038130381207c5307b537534307a5f07a5309a4f08a4309a3f08a330495f0495d049550494f5f14e06943069420493f4c13e06933069320492f0892e0692b0492706923069220485f0485e0485d0684f7304e06843068420683f7003e06833068320682f0582e0682d6e02c0682b0382a0682703826068256c024068230582204c5e04c5d6a249632410394d0594903945059410485d04855048310482e0782206b44653486825c04a4c632486724404a40078300482c0682006a4c653526425e6325204a3d0993d0392d0592903925059210485e610520483d0981a048160981404b4d6123904a3105939049310485e0485d04836068356002e068220681d0381a038160681509814 14 16383 6 63 11 2047 20 1048575
def cc_57_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xa28345026a84a0d7e58ef35c07aced568c80b50001e863d007a00dc61b8037006b0cbe6129525003c387800e8213a6270032706400b84044c0410002 0x98149e24e03a4203a3d0395e0395d9d14e05942039260592506829038210481d0581a05816048150981408c5208a5e03a5203a3d0895e059520394d03926059250382d048250481d0481508c5ba545303a5fa325e03a5b03a5703a5303a5203a4f9f24e03a4303a4203a3d0395f0395e0395b03957039539c1520394f0394e039439b142039310985f0885b08857098530984f098430382f0382d0382b06829038270482503823038210381f0981d0381b03817038150381308b5e03b5203b4d08a520895e0595203936059350392d0383d048350481d0481508c5a08b5e08b5205b4d08a520895e05952059415d0410483d0683904835068310581d1401508c5b08c5308b5203a5f08a5e05a5b03a5705a5305a5203a4f9924e05a4305a4203a3d0595f0895e0595b0595705953059520594f9814e05943059420393d0885f0885b08857088530984f5b0430582f0582d0382b0382713025058230581f0481d0581b068190581704815058130581104a5c07a5807a5404a500482c0682004c5f06c5e04c5d07b5304b4b07b4904b4304b4107a5304a4b07a4904a4304a41962330795f079530494f0394d0494b05949049470394504943049410993f089330992f089230485904853048510483f0483e04833078320482f0482e04823078220481f0481e0481b04817048130781206938049349205c8f04c8d03c9403492241912398d231089410393d05939039350593106841068310681a088160592803924068288f3428e24e8d242089310392d05929039250592106831068210681a088169334308a4f08a4308a3f08a330495d0494f069430493f069330492f0692b0692a0492708926069239004e8c03e0582e038260681e802418a2397d2310894d089410393d0593903935059310484d048410483d0781a0481606828048248823b872330893f0893b08937089330892f089230483f04837048330482f048230481f0481b0781a0481704816048137f3428524e7d2420893d089310392d0592903925059210483d048310482d0781a0481606828048248323f822330893f089330892f0892b08927089230483f048330482f04827048230481f0481b0781a04817048160481306828048240682804824 15 32767 6 63 11 2047 20 1048575
def cc_57_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x97012e02446488088250e09ecc31716280b8356e0adc05712ae015c02b414f9c9e053c023903158533c4d6894112801c2438003cd07800f001c0800e 0x8b5203a52be24ebd24205a3dac14e05942059310482d06829048250682107b4307a43bb2330394f059430393f059330392f059230684f038430683f068330682f068230581f0381b038170392c0592008b4308a43b92330394f059430393f0993e05933059320392f0992e05923059220384f048430483f048330482f048230381b0481903817048130481108c5308b53c134303a5f03a5d03a5503a4fab24e05a4305a4203a3f9c23e05a3305a320395f0395e0395d0594fbf14e05943059420593fbc13e05933059320785f078530984f078430983f078330582f0382b078290382705823058210581f0481d0581b0581a06819ba018058170581604815b8014058130581103c5e03c5db6249af2410395d03955039310392e089220484d06849048450684105b44b1348b425c03a4caf248b324403a40089300392c0592005a4cb1352b025eaf25203a3d0395ead1520393d0983d0482d0682904825068210981d038150981403b4dad23903a310395e0395d0393605935ac12e0592206839038310481d0581a05816048150981403b5fb535e03b5b03b5703b5303b5203b4d08a5bb225303a3bae23903a3303a310395f0395e0395b0395703953ab152039410392f0392e03923991220985f0885b08857098530383f0383d0383b06839038370483503833038310982f098230381f0981d0381b03817038150381308c5208b5a08a5e08a5205a3d0895e0595205931490310482d0682904825068210581d1701508c5208b5b08b5303a5f08a5e05a5b03a5705a5305a5203a4d03a3f9b23e05a3305a320595f0895e0595b0595705953059520394d0593fa913e05933059320885f0885b08857088530983f470330582f0582d0382b0382716025058230581f0481d0581b068190581704815058130581105a34a7348a225ca024c03a48a624403a40089500394c0594003c5e03c5da4349a03410395d039550393e08932039210484d06849048450684105a38a2452a135ea035203b4d0395e9e1520394d0984d0483d0683904835068310981d03815 15 32767 6 63 11 2047 20 1048575
def cc_57_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xce06703099840c205f8ecd93d59e0483a4011c27b9bd81b5cda06b12c4d584a8254029852d09603e69e08b5e299140062030000c 0xde241dd239d92310594105931078410483d0683904835068310581d07815059280682804824db342da24ed92420593105921078310482d0682904825068210581d07815df34303a5d03a4f05a4303a3f05a33dc14ed813e0592e0784f078430783f078330582f0582d0382b0382707825058230681904815cc241d6239c92310394d039410393d0784d078410483d0683904835068310781d038150592803924d423bd32330393f03937039330392f039230783f0783b07837078330782f078230381f0781d0381b038170381503813cb342d124ec92420393d039310392d0783d078310482d0682904825068210781d038150592803924cf23fce2330393f039330392f03927039230783f078330782f0782b07827078230381f0781d0381b0381703815038130592803924059280392403924cc460cb360ca26cc92600592803924c706cc506004a4b04a430494b04943c71230384f0384b03847038430382f038230381f038130592803924c52330393f039330392f039230683f068330682f068230381f0681d0381b038170381503813d5351d2350d0251cd250c82330395d039410393f039330392f039230485dc605c06851c40500783f078330782f078230381f0781d0381b03817038150381303a3c05a30bd13c05938c213405930bb018b901408c5203b5205b4dc0239bd231059419d12e059220483d068390483506831 13 8191 5 31 11 2047 20 1048575
def cc_57_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x8f063038c022828516083820204181020407c15ec17a05e027801c477005b436d01ac266158c3630188162018805d14e6433181ad0600006 0x4c0a3e0491fc0500981404c96016481fa47805a3001c9a3f0061f602805a3c01c963dc481f025805a387b91a3d8571ea2980393c02412012091dc050048247992e3c89300d478f1128780923b40e00906809814770943a0090130280982c034103b44f00d26004834760163ac0900d4780482c738103a00b00d270e71347302e3941300907931452969a94a897e524bd2425b8e92bc5094e084a4e215f6f8adb2055d822a6ff12f01c96be84ac0b252f912701c92bd048c0b2429605f4982d9f015cea0a6ef02f02416ba80ac0d052e902702412b9008c0d0424101f1c80d8b405c0a02603a5c0452c022950074a00392c02c9000f17c0b8bc03c5d045a980ed2c1169203b4301da082294c0749608a4901d2180e905c44660395901ca980e5440727e0393e01c998224c80725e0392e01c918224880f0be0785301c2780e134070960684901c23812114070860384104c1f81e0cc1305e0782301c0f80e06c070320381701c0981e0440b47003a346f0ae36c531b2278e0134 14 16383 6 63 11 2047 21 2097151
def cc_57_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x8807887807617607607607607607606686606606225e25835805804e54e04e04834804804803e51741411210e20e0007 0x91a28488d42264d91b250908b64805823e0d91e0608e12e448db2366c91a25c8c9264604a22e249160288a812438492100490d1248381200e4921605106024870a64344f00b2590a01804c0a42c4a21424804824840a641c4f00d2590601804c0a44c97a244bb1124d8811e80e4b61e2540592902c944304980724a0392402c908120b61205406829034144140980904a048240341080e49007248fe12801c9240c9720449805a3c7e89c00e4d20205100024 12 4095 5 31 11 2047 21 2097151
def cc_57_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc06e03683b01ca3e50300b704b805716988b665a024252008044001724b805c0262092840220010004100080000000000000000 0x21c4990824c889ae4f89b27a498089289e09201e0a2760493926c045260168f0112700393402d1e02250007258089209b13601e9300d478078380241a01a8f00f0800482c03c105191668a8a743451969a150493e7e49d3a2438212102257c112a6b214f044a18224c67025e0392d044958164a66e24e03925044918164840f0be078533302781e10c0f0633502f0241681e0ac0d053340270241281e08c0d0420881f03c0d8bc05c0f02730352979a84c8d2a584bb2325502c948164840d0520682102c948164840d05206821982294bd1425c69b2b25d9112a8164a40b2420682903410cb1182566c1282688913049517a248ba0394d02ca480e5140b2820484d034248121140d0831c25402c9400e4900d05004824941b649c9724c4992523c 13 8191 6 63 11 2047 21 2097151
def cc_57_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x952a1ce840de0c7801dc17605bc76f01a85661198061157443798dc0340ca8a1c38700190c58316003c70f003030c0000c 0x224c40725a0592901c928164840f0620482d034148120940d04346251ad11c8164e40726a0892f0449181a0e40906a0782f03c1181e07c0f0360781703c09d10d82646a1103409e9a94408f54e27a0392d02c9480e4940b2425703d0241681a0a40904a068218691c41c8e2206915626ca012e0224a2aa24807828aa012548db0116b805b4c044a400e5100b6980895001c9e0224c29e6d807b5c035a601e1200908806b4c03c280120f00f0614a259a2929d0c946624835823bab91cd4c8ce084620895f044a9822506a227e0393d0449d8164e6a026e03935044998164c54a25e0892303c2f81e14c0f0834e03f0241e81e0ec0d0734d0370241a81e0cc0d0625502f03c1182207c0f0363101703c09d2c918112a207851044a080e4f40b2720393502c9881e1040907a068390241a81a0c6948a34924e044a782250c0b2520392503c2781e10c0d0520482503c0f81e06c0f02e07813a39228224c40f063303509e9a45009725e6a14434aa112e822544112620785103c18d095825c6a111250a0229444d356829a0393d02c9c80e4d40b2626804d0241e81a0e40906a06831 14 16383 6 63 11 2047 21 2097151
def cur_57 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_57_10 (Nat.sub p 320)) (cc_57_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_57_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_57_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_57_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_57_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_57_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_57_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_57_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_57_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_57_0 p) (Nat.blt p 32)
def f_57 : Nat → Nat × Nat := unpackForestF 0xad23900b4ba6a3ba6a39aa26caa124aa024a6a33a936ca693fa6937a7b6ca683fa683700b43a5a46a4c51a4a4e00a4ba3a459a4599a453a234a9a451a15609a24fa04529a24e9da6c9da4c9d9249d8249a2439ca6c9a12f9a1279b26c9a02f9a02700a439934a7245297452974509734d7235295c6095b607225f7225e92b6c92a5c92a4c92a3c7225b8f4508f3508f16c8f1608f06c8f060722578e25c8ab648aa5c8aa4c8a9288a9248a8288a8247225382a5e82a5d82a4d82a3d8292a8694c8693c8292685128851248282a8314c8313c8301882826722528025c8024c80028800247212f7f0287da3c7d8187d8147212b721277c12c7aa347a95c7a94c721237825c7824c78128781247202f771287593c7582c758247202b720277402c729347285c7284c7202300a33712330094f701346c3436ea416ea396c14e6cb426ca4e6ca426c13e0094b6b2396235169a3b69a336235068a4e622516723f672336225064c6064b6064a6c64a6062233639236205c62a336205000947611345c343602395c14e5ea4e5ea425c13e5da335c0185ca335c014009435b24955b5e59a5c59a4455a5357b5257a5e57a5255a39562395612e559520093f5493e0093353348532444dc53523494da5e504525035e503524da4e4ea4e4e94e4d9524d9420092f4c24e4c14e009234b2330084f4a0344634348a4148a394604e46b4246a4e46a424603e0084b452393c35143a3b43a333c35042a4e3c2514123f412333c2503ec603eb603ea6c3ea603c2333d9233c15c3ca333c150008473b034363433a2393604e38a4e38a423603e37a333602c36a333602400843352492fb5e33a5c33a442fa5331b5231a5e31a522fa39302393002e2f8520083f2e25c2e0242ca332d1312c83e008332b3482b24425c532a34925a5e284522835e2835225a4e26a4e2684e25852258420082f2424c24024222432214e229412204e00823211341e343202391e14e1ea4e1ea421e13e0081f1d0341a3431c2391a04e1aa4e1aa421a03e0081b1924803c531823803b531723803b4314c5114b511494e1493e03a5211452113411115e1213c111521113e03a420d3520d3420d15e0e94c0d1520d14e0d14203a320ba320b93e039420a2420a14e03932072320894c07132078300703e03842042420593c04142048400404e0383200817013430212801a3301124008130001f 9 11
set_option maxHeartbeats 0 in
theorem rc_57 : dagCheckRootsV4 m_57 g_57 ep_57 347 bds_57 (dagTraceF m_57 s_57 8 f_57) (cur_57 0) s_57 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_57_0 : treeBlockF 0 32 (dagCheckNodeV4 m_57 g_57 ep_57 bds_57 347 (dagTraceF m_57 s_57 8 f_57) cur_57) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_57_1 : treeBlockF 32 64 (dagCheckNodeV4 m_57 g_57 ep_57 bds_57 347 (dagTraceF m_57 s_57 8 f_57) cur_57) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_57_2 : treeBlockF 64 96 (dagCheckNodeV4 m_57 g_57 ep_57 bds_57 347 (dagTraceF m_57 s_57 8 f_57) cur_57) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_57_3 : treeBlockF 96 128 (dagCheckNodeV4 m_57 g_57 ep_57 bds_57 347 (dagTraceF m_57 s_57 8 f_57) cur_57) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_57_4 : treeBlockF 128 160 (dagCheckNodeV4 m_57 g_57 ep_57 bds_57 347 (dagTraceF m_57 s_57 8 f_57) cur_57) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_57_5 : treeBlockF 160 192 (dagCheckNodeV4 m_57 g_57 ep_57 bds_57 347 (dagTraceF m_57 s_57 8 f_57) cur_57) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_57_6 : treeBlockF 192 224 (dagCheckNodeV4 m_57 g_57 ep_57 bds_57 347 (dagTraceF m_57 s_57 8 f_57) cur_57) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_57_7 : treeBlockF 224 256 (dagCheckNodeV4 m_57 g_57 ep_57 bds_57 347 (dagTraceF m_57 s_57 8 f_57) cur_57) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_57_8 : treeBlockF 256 288 (dagCheckNodeV4 m_57 g_57 ep_57 bds_57 347 (dagTraceF m_57 s_57 8 f_57) cur_57) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_57_9 : treeBlockF 288 320 (dagCheckNodeV4 m_57 g_57 ep_57 bds_57 347 (dagTraceF m_57 s_57 8 f_57) cur_57) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_57_10 : treeBlockF 320 347 (dagCheckNodeV4 m_57 g_57 ep_57 bds_57 347 (dagTraceF m_57 s_57 8 f_57) cur_57) = true := by decide +kernel
theorem nj_57_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_57 g_57 ep_57 bds_57 347 (dagTraceF m_57 s_57 8 f_57) cur_57) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_57_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_57_1 h1 h2)
theorem nj_57_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_57 g_57 ep_57 bds_57 347 (dagTraceF m_57 s_57 8 f_57) cur_57) i = true := block_join nj_57_1 (fun _ h1 h2 => treeBlockF_at nb_57_2 h1 h2)
theorem nj_57_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_57 g_57 ep_57 bds_57 347 (dagTraceF m_57 s_57 8 f_57) cur_57) i = true := block_join nj_57_2 (fun _ h1 h2 => treeBlockF_at nb_57_3 h1 h2)
theorem nj_57_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_57 g_57 ep_57 bds_57 347 (dagTraceF m_57 s_57 8 f_57) cur_57) i = true := block_join nj_57_3 (fun _ h1 h2 => treeBlockF_at nb_57_4 h1 h2)
theorem nj_57_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_57 g_57 ep_57 bds_57 347 (dagTraceF m_57 s_57 8 f_57) cur_57) i = true := block_join nj_57_4 (fun _ h1 h2 => treeBlockF_at nb_57_5 h1 h2)
theorem nj_57_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_57 g_57 ep_57 bds_57 347 (dagTraceF m_57 s_57 8 f_57) cur_57) i = true := block_join nj_57_5 (fun _ h1 h2 => treeBlockF_at nb_57_6 h1 h2)
theorem nj_57_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_57 g_57 ep_57 bds_57 347 (dagTraceF m_57 s_57 8 f_57) cur_57) i = true := block_join nj_57_6 (fun _ h1 h2 => treeBlockF_at nb_57_7 h1 h2)
theorem nj_57_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_57 g_57 ep_57 bds_57 347 (dagTraceF m_57 s_57 8 f_57) cur_57) i = true := block_join nj_57_7 (fun _ h1 h2 => treeBlockF_at nb_57_8 h1 h2)
theorem nj_57_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_57 g_57 ep_57 bds_57 347 (dagTraceF m_57 s_57 8 f_57) cur_57) i = true := block_join nj_57_8 (fun _ h1 h2 => treeBlockF_at nb_57_9 h1 h2)
theorem nj_57_10 : ∀ i, 0 ≤ i → i < 347 → (dagCheckNodeV4 m_57 g_57 ep_57 bds_57 347 (dagTraceF m_57 s_57 8 f_57) cur_57) i = true := block_join nj_57_9 (fun _ h1 h2 => treeBlockF_at nb_57_10 h1 h2)
theorem nc_57 : ∀ i, 0 ≤ i → i < 347 → (dagCheckNodeV4 m_57 g_57 ep_57 bds_57 347 (dagTraceF m_57 s_57 8 f_57) cur_57) i = true := nj_57_10
theorem lb_57 : LowerBin m_57 s_57 g_57 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_57 kn_57 sub_57 gl_57 rc_57 nc_57

def g_58 : Nat := 0x11515170377177f
def ep_58 : Nat := 0x262026800001402000014080014000200740068010404060300060801101012032212200115151400441440
theorem epk_58 : ep_58 = edgePack fullMask g_58 := by decide +kernel
def bds_58 : List (Nat × List Nat × Nat × Nat) := [(m_54, s_54, 10, g_54), (m_50, s_50, 9, g_50), (m_52, s_52, 8, g_52), (m_56, s_56, 9, g_56), (m_57, s_57, 9, g_57), (m_47, s_47, 8, g_47), (m_53, s_53, 7, g_53), (m_49, s_49, 7, g_49), (m_46, s_46, 7, g_46), (m_48, s_48, 7, g_48), (m_51, s_51, 7, g_51), (m_20, s_20, 5, g_20), (m_55, s_55, 8, g_55), (m_8, s_8, 4, g_8), (m_18, s_18, 5, g_18), (m_16, s_16, 5, g_16), (m_0, s_0, 4, g_0), (m_19, s_19, 5, g_19), (m_21, s_21, 5, g_21), (m_17, s_17, 5, g_17), (m_5, s_5, 4, g_5), (m_36, s_36, 6, g_36)]
theorem kn_58 : KnownBin bds_58 := by
  intro b hb; simp only [bds_58, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_54
  · exact lb_50
  · exact lb_52
  · exact lb_56
  · exact lb_57
  · exact lb_47
  · exact lb_53
  · exact lb_49
  · exact lb_46
  · exact lb_48
  · exact lb_51
  · exact lb_20
  · exact lb_55
  · exact lb_8
  · exact lb_18
  · exact lb_16
  · exact lb_0
  · exact lb_19
  · exact lb_21
  · exact lb_17
  · exact lb_5
  · exact lb_36
theorem sub_58 : ∀ b ∈ bds_58, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_58, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_58 : ∀ b ∈ bds_58, canon b.1 g_58 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_58, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_58_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0a72b49caae4a962b9bb3e631793aa62553842a5e4d877a31d09c6ecad91d35bd155b28516ad302b456d4f247376a4ba472a88095a9206a05e471388039a9096a010aa002800001 0x7d6f03eb581f59c0fac607c6f02e3701f1ac0f8d407c670463301f18c0b8c40386f0243580e19c090c60385f0242d80e15c090a60384f01c2681212c090920384701c2281210c0908209d6f02eb70275ac11ad409d67046b302758c0bac409c6f04e3582719c138c60386f0243580e19c090c60385f01c2e81216c090b20385701c2a81214c090a20384f0242580e11c090862b56f13ab588959c40ac605b6e0f9b3078d783a6ac0386f0243580e19c090c60385f0242d80e15c090a60483901c1a8175bc0badc05d6b02eb501759c0bacc05d6302eb10171ac0b8d405c6702e3301718c138be08c5d0862d81b164138ae08c550362981b1440b4d605a630352581a90c070de0486b01c3381218c070be0385d0242d812164070ae03855024298121440709e0484b01c2381210c0705e0482302f3f8179f80bcfa05d7b02ebd0655e40baee05d7602eb98175c40bace05d6606eb2816dec0b6e605b6b035b4816d8c0b6c206b5b035a98169fc0b4fc05a7b02d3d0169dc0b4ec05a7302d390169bc0b4dc05a6d02d360169ac0b4d406a690353401699c0b4cc10a650d93201698c0b4c405a6102d3004297c0f4bc06a5b04d2d02695c134ac06a5303d2900e1fc090f6038770243980e1bc070da0486b0243480e19c070ca048630243080e17c090b6038570242980e0fc090660382f01c168120ac090520382701c1281208c0904205e7603f3a8175d80faea1457402eb70175b40b4fc05a7a02d3b0169c80f4dc07a6a03d3301e9880f4bc07a5a03d2b01e9480705a0482901c128120840bade08d6702eb18171bc0b8dc08c6b0463502319c118cc05c6302e3101717c0b8bc06c5b0362d03715c0d8ac07c5302e2901a9ac0b4c606a5b0352980e1bc090d6038670243180e17c090b6038570242980e13c0709a0484b0242480e11c0708a048430242080e0bc0904605e7f02f3f0659f411cee0de7502f398179c811aee0dd7606eba8175bc0badc05d6d035bd816dcc0d6d606b63035ad81ad640d6a606b5102d3f8169f80d4f608a7a0453b8229d80b4e605a7203d3781e9b81b4da07a6c035358269a81b4ce09a6606d328109900d4c607a6203d2f81e9781b4ba07a5c0352d8369680d4b206a5806d2b8369581b4aa182540352981e9480d4a206a5001c3f8121ec070ee0487301c378121ac070ce0486301c2f80e174090b60485901c2b80e154090a60485101c1f8120cc0705e0382d024158120a40704e038250241181208411ade07d6d02eb58175a411ace07d6502eb18175840b8de05c6d0363581b1a4138ce05c6506e3181b1840b8be08c5b02e2981a96c0b4a606a4b0352180e1bc070da0486b0243480e19c070ca048630243080e17c090b6038570242980e13c09096038470242180e0bc0904608e7f06f3f0379f40bafe05d7e02ebe8175bc0badc08d6b06eb481758c0bac41356106e3902b1c01b6fc06b7b035bc81adcc1b6e406b71035b801adac0b6c606b5b035a98369fc1b4fc0da7d0b13e01a9ec114f406a790353c0229dc114ec0da750453a01a9cc1b4e406a71035380169bc0b4dc06a6b0453502299c114cc05a6302d3103697c0f4bc0da5d0412e01a96c134b409a5704d2b036954134a806a5303d2900e1fc070fa0487b0243c80e1dc070ea048730243880e1bc090d6038670243180e17c090b6038570242980e0fc090660382f01c168120ac090520382701c1281208c0904210a6e06d3503e9981b4c407a5e03d2d01e9580f4a40382d0241480e0940904205e7e02f3e8275f80bafa1457c03eb70175b4138e409b7e04db90269f8114f408a7604d3901e9b80f4d407a6603d310169780b4b405a5602d290161680b0ac0382d0241480e0940904205d6f02eb58175a80bace05d6602e378171b80b8d605c6a02e338171980b8c605c6203e2f81f1780d8b606c5a0862b81b1580f8a607c5202d3581698c0d4b606a5301c378121ac070ce0486301c2f81216c070ae0485301c2780e134090960484901c2380e114090860484101c1781208c0bcfe05e7d02f3d8179e80bcee05e7609b3a8175fc0bafc05d7d02eb78375b80bada05b7b02db981adac0d6c605b5b035ac816d4c0b6a205a7f02d3f0169ec0b4f405a7702d3b0169cc0b4e407a6f03d3701a9ac134d410a6704d3301a98c0f4c405a5f02d2f0169740b4b805a5b02d2d01a9640d4b005a5702d2b042954244a805a5302d290169440b4a00387f0243d80e1dc090e60386f0243580e19c090c60385f01c2e81216c0b0b4048590242c00e15c0b0ac0385501c2a01214c090a20383f0241980e0bc0705a0482b0241480e09c0704a04823024108179fc0bcfc05e7d02ebf8175ec0baee05d7302eb78175b40bad60dd6902eb38375940bac605d6102dbd81ade40b6e605b71035ad81ad4c0b4f605a7a0353c81a9e00b4ee05a7602d398169c80b4e205a7002d338169980d4ca08a640352f8429780d4b606a5a0352b83e9580d4a606a5201c3f8121ec070ee0487301c3780e1b4090d60486901c3380e194090c60486101c2f81216c070ae0485301c1f8120cc0705e0382d024158120a40704e03825024118120840bade08d6b046b381758c0b6c606b5b035a981a99c114cc06a650352f81e9780d4b606a5a0352b8269580d4a606a520352681a8fc0d47c06a3d01c378121ac070ce0486301c2f81216c070ae0485301c1f8120cc0705e0382d024158120a40704e03825024118120840bcfc06e7a0373b0179c811af408d76046b30235940d6d206b6102d3f01a9e80b4e405a6e02d368169b00d4d406a69035340269980d4ca10a640353101a9840d4c009a5e0352e8429700d4b409a560352a8269500d4a40386d0243480e194090c2048590242880e0b409052038250241081f9e811cec05d7e036bd01b5d80bae407d6e03eb681ad640d6a205a7e0353d0169c80f4dc06a6d03d3601a9a80f4cc06a650853201a9880b4bc05a5d02d2e01a9680d4b206a5803d2b01a954214a806a520352881a940090d20486101c2e812164070aa0485101c168120a40704a0482102eb78235ac11ace05d63035b5816d8c0d6b606b5302d378169b80d4d606a6a02d318169880d4be10a5e0352d81a9680d4ae10a560352981a9480d2d60c95f064ad83255c192a60693f034998164ac0b2520386f0243580e19c090c60385f0242d80e15c090a60383f0241980e0bc0705a0482b0241480e09c0704a048230241080e07c09036038170240981b9fc0dcfc06e7d06ebf8395f411af60dd79046bb8375d41bae60d57102eb78235ac11ace05d63035b581ada40b6c606b61035ad81ad4c0b4fe05a7e02d3e8169f00b4de05a6e0353581a9a80d4d206a6802d318169880d4c206a600352f8429780d4b606a5a0352b8429580d4a606a5206cb90305c0070fe0387d0243d8121e4070ee03875024398121c4070de0486b01c3381218c070be0485b01c2b81214c0707e0483301c1780e0b4090560482901c1380e0940904604821036b781b5b80dada08c6f04e368231ac0f8d208c670463282318c0f8c205c5f0462d82315c0b8a606a5b0352c81694c0d4a206a4b03521822588192c00386f01c368121ac090d20386701c3281218c090c20385f0242d80e15c090a60384f0242580e11c090860382f024118439fc0fcf60de7a06f3b8379d80fce610d7f02ebf01f5ec1baf40dd7706ebb01f5cc0bae406d6f036b701b5b40d6f606b73035b581ada40d6c606b610353f8429f80d4f606a7a0353b8429d80d4e606a720353581a9a80d4d206a68035338429980d4c606a620353081a9800d4ae10a560352a826950070fe0487b01c3b8121cc070de0486b01c3381218c070be0385d0242d812164070ae03855024298121440707e0483301c1780e0b4090560482901c1380e094090460482103eb781f5b80fada07c6f06e3701f1b40b8be05c5e03e2d81f15c0b8a605c520353581a9a40d4c606a610352d81694c070de0486b01c3381218c070be0485b01c2b81214c0709e0484b01c2381210c0705e0482303eb781f5ac0fad407d67042b301f58c0f8de05c6e03e3581f1a80f8ce08c6603e318171880d8be06c5e0362e81a9ac0d4c606a5b0352c81a94c0d4a20386f0243580e19c090c60385f0242d80e15c090a60384f01c2681212c090920384701c2281210c090820382f024118275bc13ad609d6704eb181adac0d6c606b53035378169b80d4d606a6a035338229980d4c605a620352b8269580d4aa06a4d0351f81a8f80d47a0386f0243580e19c090c60385f0242d80e15c090a60383f0241980e0bc0705a0482b0241480e09c0704a04823024108279fc0bcfc0de7b06f3d0279dc1bcec10e7302f390275fc1baf60dd7a04ebb8375d821ae606d6f036b701b5b40d6f606b73035ad81ad640d6a606b510353f83e9f80d4f606a7a0353b8429d80d4e606a72035378429b80d4da07a6c0352f8429780d4b606a5a0352c81a9600d4a606a520352881a940070fe0487b01c3b8121cc070de0386d024358121a4070ce0386502431812184070be0485b01c2b81214c0707e0483301c1780e0b4090560482901c1380e094090460482102eb78175b811ad608d6702eb1817588118ce09c6604e3282717c138bc0dc5d0353581698c0d49606a490352181a904070de0486b01c3381218c070be0485b01c2b81214c0709e0484b01c2381210c0705e0482304eb78175b813ad608d6a04eb382359813ac605d6204e378271ac088d409c6704e3302718c0d8be06c5e0362e81a9ac0d4c606a4b0352481a90c0d4820386f0243580e19c090c60385f01c2e81216c090b20385701c2a81214c090a20384f0242580e11c090860382f0241181f5bc0fad607d6703eb181adac0d6c606b5b035378169b80d4d606a6a035338229980d4c605a620352f81e9780d4ba06a4d0351f81a8f80d47a0386f0243580e19c090c60385f0242d80e15c090a60383f0241980e0bc0705a0482b0241480e09c0704a04823024108695bc2ead61556708ab181adac0d6c606b5b035a98409bc0b4dc06a6b0793502c99c144cc06a6302d3102497c0e4bc06a5b0312d01495c064ac06a530112900e1bc090d6038670243180e17c090b6038570242980e0fc090660382f01c168120ac090520382701c1281208c090431545f86a2dc0915df28a6f035b761a9b74d2d80686b825f5312da5c95d104a67a24f3292594491c5a4861c23f0091980e17c090b6038570242980e13c09096038470242180e0fc090660382f0241580e09c090460003f 18 262143 7 127 11 2047 21 2097151
def cc_58_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8f22a2e9c87c7df4d5778b5cf1e693558cb05c6d95ea652e992c3f46a8d0a213d8a0e32634098b7b12b05c98a7258148b952005c6ca718e48581713c4844950c0a42497038b4001c 0x2ed682d370da6a1b4cc169885d1e8382d090520e09424108bc5f808b62f15c7e2987b5f0f6b61ed5c3da9bf25b1f4a62e92df12187a3b0f4660e17c242d83857090a60e13c242583847090860e0fc241d83837090660e0bc241187c6f0f8d61f19c3e3186c5d826d63ed8c3da587b430f4de1a9ac3d3386a630f4baf49703d1f86a33070de121ac1c33848630709e1212c1c23848430707e120cc1c178482b0704e1208c2f3f85e7e0bcfa175fc2ebd87d790baee175cc2eb885d6f0bada175ac2eb387d650b8f6171cc2e358dc690b8c6171843e2d87c530b6f61ade42db985b710b6d61ada42db185b610d6b61ad683dab06b430b4f6169e8353c86a780b4ee169d82d3985a720b4e2169c02d3385a660d4ca229903527b524e0d4861a908351f86a3e0d47a0e1fc1c3e8487b070ee0e1d424398386f070da121ac243483867070ca1218c24308385f090b60e15c24298384f090860e0fc24198382f0705a120ac2414838270704a1208c241085d6f0fad61f59c2eb188c6b0b8c61f16c3e2986b6b0b6c61ad6c35a186a67114cc1a994352f87a5e0d4ba1a93c552706a430d4841a8fc351f06a3d070de121ac1c3384863070be1216c1c2b848530709e1210c1c1f848330705e0e0b42415848290704e0e09424118482111af41b1e83e3705c6a0b8cc1f188462e86b6a0f6cc1ad2435a085a7e0d4f4169c8352e8aa5c0b49c169342d2606a3e0d47a121441c26848490708a121041c16848290704a12084373f86e7e0dcfa175fc2ebe87d770faea1f5cc2eb787d6b0fad21f59c2eb187d61118f6371e46e39b9471118d61718c3e2d87c530d6f61ade435b986b710d6d61ada42db186b610d6b61ad683dab06b430b4fe169f82d3e85a7c0b4de169b8353586a6a0d4d21a9a02d3185a620d4c21a9803527b424e0d4861a908351f86a3e0d47a0e1fc1c3e8487b090f20e1dc1c3a84873090e20e1bc1c368486b070ce0e19424318385f090b60e15c24298384f090860e0fc24198382f0705a120ac2414838270704a1208c241086e7e0dcfa175f82ebe85d750fae4175b83eb485d620fac21f5803e2908b7e136fa3adf045bd08b79116f022dd845ba88b740b6e416dc42db805b6e136da16db045b508b66116ca22d902db107b4d0d4f21a9c4353486a610d4620e1f4243c83875090e20e1b41c328383d090720e0d4241886d6f0dadc1b5b42e3785c6d118ce171943e3185c5f0f8b61f164462b85c530f8a222dac45b488b63156c222d6c2da9b734b0f6861a9ac353486a630d4c21a96c352c85a530d4a21a92c35198386f070da121ac243483867070ca1218c24308385f070ba1216c1c2b83855090a60e13c242583847090860e0fc24198382f09046179f82f3e87d790bae2175b43eb285c7a0b8d42b1a03e2905b7e0b6fa16df02dbd05b761b6ea36dd02db50ab69116d01ad34353c85a710d4d216984352086a31070fa0e1d41c3684869070ca121841c268383d090720e0d4241886e7e0dcfa175f43eba87d690fac2371c8563808c6a0f8a416dc82db885b700b6dc3adb42db608b661b6ca22d902db106b4d0d4f21a9c4353486a610d4821a8c41c3e84879070ea121c41c36838650709a0e0f4241c83835090621f9fc3f3d87e770fce6375e83eb10ec7f0b8fc2b1ec6e3d0dc771b8ec2b1cc2e3906c5d0d6f61adcc35b586b6a0f6cc1ad4435a186b410d4fed49f8353d86a7a0d4eed09d8353986a720d4a21a940351f86a3e0d47a0e1fc243d83877090e60e1bc243583867090c60e1741c278384d09096121241c238384509086121041c1f848330705e0e0b42415848290704e0e0942411848210bcfc179f42ebd07d790baec175c42eb307d650b8f4171a8563407c520b6fc16de82dbb05b720b6d42ada455b406b4d0d4d216984352086a31070da121a41c3284861090b2121441c268383d090720e0d4241887e7e0fcfa175f82ebe85d6e0fad2175883eb089c72158e0231a83e2909b72156e22adc02db708b6a116cc16d8835a686a790d4e21a90435188387d090f20e1d424388384d0707a120e41c1a8483164ade1f5ad8ab387d63158d41f14855b785b6e156d622da855b388b66156c616d8835a686a6b0d4c61a96c352086a330d4620e1bc243583867090c60e17c242d83857090a60e1341c1f8383d09076120e41c1b8383509066120c41c178482313ade1f5ac4eb387d631b8d63f18c4e2d87c530d4de169b8353586a6a0d4ce22998353185a620d49e2a938352186a42070de121ac1c3384863070be1216c1c2b848530709e1210c1c178382d09056120a41c138382509046120843eb787d6b0face1f58c6e358fc630f8b61f14c35b786b6b0d6ce1ad8c35a786b430d4de1a9ac353386a630d49e1a90c1c378486b070ce1218c1c2f8485b070ae1214c1c27848430707e120ec1c1b848330705e120ac1c138482398ade1f5ae4ab387d638e8d71118e122d87c530d6d61ad8c35adae35a786ac1ad0dd93785a6e0d4d6e89a9c133b62660d4c6169899927b024e0d48608908351faf23e5c47a0e1bc243583867090c60e17c242d83857090a60e13c24218383f090660e0bc1c168482b090520e09c1c128482309042175bc2eb705c6b0b8ce1718c4e2b88c55070de121ac1c3384863070be0e174242d84859070ae0e1542429848510709e1212c1c23848430bcfe179f82f3e85d7b0baf42f5e42ebb85d760bae6175c42eb385d6652aca16df82dbb05b6e0b6d816d9961b207b5e136ac0e1fc243d83877090e60e1bc1c368486b090d20e19c1c3284863090c20e17c242d83857090a6120e41c1a85c6d070da121a41c32848610bafc175f42eb705d620bac222df951be08b76116e816db82db307b5e136ac229c835380387d090f20e1d42438848390706a175bc46b385d63118ce231982e2f85c5e070de121ac1c3384863070be1216c1c2b848530709e0e1342425848490708e0e1142421848410bcfe179f85f3e88e7717cea179cc2f3908d7752aec2f5d42eb785d6e0bada16df845bb07b6e136cc1ed783dae0bb56506a80e1fc243d83877090e60e1bc243583867090c60e17c1c2e8485b090b20e15c1c2a84853090a2120e41c1a88d7e11afa1f5b42e3f05c7d0b8da17178462c85c52138a20e1f4243c83875090e20e1b4243483865090c2235bc3eb685c6f0b8da1717c462d85c53070de0e1b4243584869070ce0e194243184861070be1216c1c2b848530709e1212c1c238484311cfc239f42ebf05d7d0badc235a42eb109d61116ec22dd045b309b561b46a0e1f4243c83875090e2120e42eb788d6b0bac622d984dab06a6b0b4b61a8d41c378486b070ce1218c1c2f8485b070ae1214c241c8382f090560e09c241188e7f17cfc2f9f42ebf85d7e0bafa175bc2eb708d6b17ad21758c2eb10bd614c6fc94df045bb08b740b6dc22d983daf09b56484e48c9c01c3f8387d090f6121e41c3b83875090e6121c41c378486b070ce1218c1c2f8485b070ae1214c241c838350bade175ac2eb385c6f0b8dc1f17c3e2f0386f090d60e19c24318385f090b60e15c24298384f0709a1212c2424838470708a1210c242085e7f0bcfa179ec2f3d05e770bcec2f9d42ebf85d7e0bafa175bc5eb705d6d0b8b42b1602dbf05b760f6dc26d982daf05b5c0b6ac84d501c3f8487b070ee121cc1c378486b070ce1218c1c2f8385d090b616168242c84858070ae161581c2a83854090a612144241c83835118de271b4463587c69118ce23194463187c610b8be2316c462b85c53070de0e1b4243584869070ce0e194243184861070be1216c1c2b848530709e1212c1c2384843 18 262143 7 127 11 2047 19 524287
def cc_58_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a8b21b9d82e82058c7e06ddcb773a71bea06b291a986674658e1e5e8a16c9b57a715e015720d43b246b490aa03c6c8cace2e29091ce2146471a71274037a405f000e9201c3c000e 0x11cf4239e02f3905e700bafe235ec46bb85d731bada171c885b6df36c116c222d8085af87b5e116b626d684dab89b56116a61ed482da6c1252070fe121ec1c3b84873070da0e1b0243084860070be1216c1c2b848530707e0e0f4241d848390706e0e0d42419848310bade235ac2eb385d63118a416dbc2db585b6a0b6ce26d982db185b57116ac16d542da68386f090d60e19c24318385f090b60e15c24298383f09076160e81c1b8583609066175bc2eb585d670bac61717c2e2f09c5b0d8b41715c2e2b05c530b8a40e1bc243583867090c60e17c242d83857090a60e13c7c270384d070981212c2424838470708a1210c7c210484109080175882e3387c5d0f4840e1bc243583867090c60e13c24258384709086175882e3785c6b0b8ce1718c362e86a5d0d49e1e938352586a490b48e1a90c352106a41070de121ac1c33848630709e1212c1c23848430705e120ac1c13848230bcf5759e02f3905e700bafe175ec2ebb85d731fada171e8563005b6db86d816d842db005b5f0f6bc16d76d9ae05b5b0b6b416d5c4dab05b55136a816d4c2da905b4d1f4a4168ead11c0387f090f60e1dc24398386d070d81218424300385f090b60e15c24298383f0707a120ec2c1d04839090700e0dc2c1b0383507068120cc241885e7e0fcfa1f9d42f3909d760faea175b82eb685c720f8d41f168562c05b7e116f422dd82db906b6a0f6b42ad6455ac0385d090b20e15424288383d090720e0d4241889d6fb0ad62759c86b18ac62138b42adbc2db70ab6b116d42ad9c45b30ab630b6c426d6c35ad0386f090d60e19c24318385f090b60e15c24298383f0707a120ec241c838370706a120cc241887e7d0fcea175b836b507d660bac41f1a82dbf07b7d0b6f81ede845bb07b75116e816dc845af07b5d116b816d682dac85b58116ac1ed547daa07b520f6a21ed403da68385d090b20e15424288383d090720e0d4241885c6a0b8b40e134242483845090821f9f83f3e88d7a11af0235caaab808d6a11ad0175882eb005c7d0f8d21f1843e2e87a42070fa121e41c3a84871070da0e1941c2e8385c090a2121403eb787d6b0face1f58c5e3785c6e178d6231a85e3388c66178c6171883dad07a52070de121ac1c3384863070be1216c1c2b848530709e0e1342425848490708e0e114242184841accf4179c83ebf87d7b0faee1f5cc3eb687c5a0f6fe16df83dbd87b7a0f6ef50dd83db985b720f6db4cdb03da687a52070fe121ec1c3b84873070da0e1b0243084860070be1216c1c2b848530707e0e0f4241d848390706e0e0d4241984831c8ad4175884e37e246b138cf8118d7a2ede36bb26c75cd444da5d2343784840e1bc243583867090c60e1741c2e04851090a00e13c242583847090860e0fc241985d720fad4171c83e3505c5d0f6d41ed9835a486b410b4fc169e82d3b05a720f4ba2a970552707a4d15498268f83d1e8384d090920e11424208382d090520e09424108ac60158d01ad702daa05d6b0bad41759c2eb305d630b8d61f1a42e3385c630b8c21715c2e2a85b6b0b6c73cd6c55acce353156a21ed2c3da185a6b0b4c61a96c352c85a530b4a21a92c3d2507a460d4660e1bc243583867090c60e17c1c2e8485b090b20e15c1c2a84853090a20e13c242583847090860e0fc24198382f09046179fc2f3f05e7d0baf6175e83ebc85d770baec175cc2eb885d670bacc1f5942e3d85c730b8d7411a42e3185c610f8b6271643e2987c510b6f616dcc2db586b690b6c616d8435ad87b5a0f6ac1ad0c2d3f85a7e0b4f6169e82d3b85a760b4e6169c82d3385a660f4cb349903d27b224e0d4861e908351f89a3e0f47a0e1fc243d83877090e60e1bc1c368486b090d20e19c1c3284863090c20e17c242d84859070ae1214c24288384f090860e0fc24198382f0705a120ac2414838270704a1208c241085e7e0bce4235e83eb507c7a0b8d4231743db507b660d6a21ad2435a085a7e0f4f4229d82d3907a5d154b82a9383d268aa4c1347c1e8f424288384d090920e11424208382d090520e094241085d6b0bad21f59c2eb185d610b8de171b42e2f87c5b0f8b21714c3e288db6b156d236d8c55b088b5b0b6a61ed2c3da186a6b0b4d21698c2d3086a5b0b4a61a92c3d2507a460d4660e1bc1c368486b090d20e19c1c3284863090c20e17c242d83857090a60e13c242583847090860e0fc24198382f090461f9fc3f3f07e7d0bafe175f82ebe85d6f0badc1f5ac3eb485d630bac41f584463d89c79138e72d1c4463585c630f8b61f14c35bd86b790d6e61adc435b585b630d6b61ed683dab06b430f4fe269f83d3eca27c0b4de169b8353587a6a0f4ce229982d3185a620f49ec4938352187a420d47e268f83d1e8387f070fa121ec243c83877070ea121cc24388386f090d60e19c24318385f090b60e15c24298384f090860e0fc24198382f0705a120ac2414838270704a1208c241085d6f0fad62359c2eb185b630b6c422d6c45ad0db57116ac1ed4c353585a630d4b61a8ec351c86a330d4620e1bc243583867090c60e17c242d83857090a60e0fc1c1e8483b090720e0dc1c1a84833090620e0bc241185e7f0fcf6239dc2f3985d720f8de1f1b8463589c6a1b8ce271983e3187c620b8ba1adec2db986b6b1b6d504d9835a586b490d6861ad042d3f85a7e0d4f6229e8453b88a760b4e6169c86d2e8aa5c1149e229386d2688a4c0d49636928352486a481b48e369186d22c82440d48622908352086a400d47e368f86d1e8387f090f60e1dc24398386f090d60e19c24318384f0709a1212c2424838470708a1210c24208383f090660e0bc1c168482b090520e09c1c128482309042175e82e3d05c6a0b8cc1ada83db306b490b682169f82d3d05a720b49c169342d2606a3e0d47a3e8f01c26848490708a121041c16848290704a120842eb785d6b0bace1758c2e3505b6b0b6d416d6c2dad05b570b6ac16d4c2d3585a630d4b63e9687d2b06a3b0d472168cc2d188386f090d60e19c24318385f090b60e15c24298383f0707a120ec241c838370706a120cc24188382f09046179fc2f3d85e770bce6175e82e3787c6e0b8d6171a82e3389c660b8c6171882e2e85b7b0b6e61adac7db50fb660b6961ad242da185b410b4fe169f82d3d85a7a0b4ee169d82d3985a720b49e169382d2685a4c0b49616928352486a480b48e1691a3122c52440b486169082d2085a400d47e3e8f87d1e8387f090f60e1dc24398386f090d60e19c24318384f0709a1212c2c2504849090900e11c2c2303845070881210c24208383f090660e0bc1c168482b090520e09c1c1284823090421f5bc3eb587d670fac61f14875b785b6e1d6d622da875b388b661d6c616d88353586a630d4b61e9683d2b0386f090d60e19c24318385f090b60e15c24298383f0707a120ec241c838370706a120cc24188382f090461f9fc4f3f07e7b0fcee1f9cc3f3907d62138fe171f84e3d89c7a138ee371d84e3985c720f8ba1adec35b986b6b0f6d41ed9835a186b410f4fe169f8353d87a7a0f4eedc9d8353985a720f48e269183d22c32440d47e268f83d1e8387f090f60e1dc24398386f090d60e19c24318384f0709a1212c2424838470708a1210c24208383f090660e0bc1c168482b090520e09c1c1284823090421b5b42e3907b5e0f6b41ed583da905b4d0f4dafc9b03d2687a3d0d4721e8d435188383d090720e0d4241885d6e17ada2f5942eb10bb66176ca16d782dae86b4629472368c41c1e848390706a120c42db110a5e174b42e9586d2907a4e0f4941e9183d2105a3d0705a120a41c1284821 18 262143 7 127 11 2047 19 524287
def cc_58_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xb3e7abca6abc6e9f9fa4c666c4e97872335688491fb4c7a491bfd36b6918dc061445759f5295d33ad4294cf034346f4bea62ec1caa2225c987eb11a6a857a40f6d029a803ad8001d 0xed6f05d6e0ed6b08d6a0ed6708d660ed6305d6207c6f07c6b07c6707c6307b4207a4a0386f0486b03867048630385f0385d0485b04859038570385504853048510384f0484b038470484307e7f07e7b07e7707e7305d7e7f57607d6e07c6209b7f05b7e09b7b09b7a09b770eb7609b7305b7209b557e35407b4d07a6a0387f0487b03877048730386f0486b038670486304859038550383f0383d0483b048390383703835048330483107e7e07e7d05d7e05d7d05d6e07d6905d6207d6109c720ac7007c5209b720ab710ab7005b6e08b6a08b6605b6206b520387d0487903875048710383d04839038350483110d6f07d6b7c56707d6307c520ab6f05b6e0ab6b08b6a0ab6708b660ab6305b6207b5306b520386f0486b03867048630385f0485b03857048530383f0383d0483b04839038370383504833048318756f07d6b8656707d6305c6e854666645e8336b803637d35b07b537b3496f25a0386f0486b03867048630385f0485b038570485304849038450383f0483305e7f05e7e07e7d07e7707e7505e7305e7207d7709d7607d7505d6f05d6e05d6d08c7b05c7307c6b07c6307c5b0fc5907c5307c5106b7b05b7307b6e06b6307b6206b5b06b5906b5306b5106b4305a7f05a7e06a7b08a7a08a7708a7605a7305a7207a5707a5609a556125409a4f0ba4e06a4309a4206a3f07a3e07a3d0387f0487b03877048730386f0486b03867048630385f0385d0485b04859038570385504853048510384f048430383f048330382f0382d0482b048290382703825048230482105d7207d6205c7207c6205c5d07b6e07b6206b4906b4105a7e05a7a05a7605a7209a5d0aa5c0aa4e09a4d0aa4c07a3e07a3d0384d0484903845048410382d04829038250482105e7f05e7d05e7b05e7a05e7705e7607e7505d7f05d7e05d7d05d6f07d6e05d6d05c7b05c7307c6b09c6907c6307c6105c5b7845905c5305c5105b7b05b7307b6e06b6307b6205b5b06b5905b5305b5106b4305a7f05a7e05a7b05a7a05a7705a7605a7305a7205a5705a5609a556325409a4f0ba4e06a4309a4206a3f07a3e07a3d0387f0487b03877048730386f0486b048690386704863048610385f0385d0485b0585a04859048580385705856038550385404853048510384f048430383f048330382f0382d0482b048290382703825048230482105d6f08d6b08d6705d6305b6305b620bb5f07b5e09b5b08b5307b5206a6b05a6306a5306a3b06a3906a3306a310386f0486b03867048630385f0485b03857048530383f0383d0483b04839038370383504833048310382f0482305e7f08e7b08e7705e7305d720dc6f07c6e08c6b09c6a09c6709c6608c6307c6205c5d06b7b05b737036e06b630db6206b4b06b4906b4306b4105a7f05a7e06a7b08a7a08a7708a7605a7305a7208a4f08a4e0ba4d08a4c06a4b0da4a06a4906a480da470da460ba457624406a4308a4206a4106a4006a3f0da3e0da3d0387f0487b03877048730386f0486b03867048630384f0384d0484b04849038470384504843048410383f048330382f0382d0482b048290382703825048230482105d6f05d6b05d6705d6305b6b05b6a05b5f05b5e05b5b05b5305b5205a6b05a6306a5306a3b06a3905a3305a310386f0486b03867048630385f0485b03857048530383f0383d0483b04839038370383504833048310382f0482305e7f05e7b05e7705e7305d7a05c6f07c6e05c6b05c6a05c6709c6605c6305c6205c5d05b7b05b730fb6e06b630fb6205b4b05b4a06b4906b4805b4605b4305b4105a7f05a7e05a7b05a7a05a7705a7605a7305a7205a4f05a4e05a4d05a4c05a4b05a4a06a4906a4805a4705a460ba457424405a4305a4205a4105a4006a3f6723e0fa3d0387f0487b03877048730386f0486b03867048630384f0384d0484b0584a04849048480384705846038450384404843048410383f048330382f0382d0482b048290382703825048230482107d6f07d6b07d6707d6307c5a0bb6f05b6e0bb6b08b6a0bb6708b660bb6305b6206a6b06a6307a5e06a5307a520386f0486b03867048630385f0485b03857048530383f0383d0483b04839038370383504833048310382f0482307e7f09e7e07e7b07e7707e7307e7207d6a07c7f05c7e07c7b07c7a07c770dc7607c7305c7207c5d06b7b06b7307b6e06b6307b6206b4306b4109a7f05a7e06a7b09a7a09a770ba7606a7305a7207a4707a4609a457224406a3f07a3e07a3d0387f0487b03877048730386f0486b03867048630384f0384d0484b04849038470384504843048410383f048330382f0382d0482b048290382703825048230482106d6e05c7207b6e07b6a07b6607b6205b4d09a553f25409a3d06a3909a3506a310383d04839038350483107d6f07d6b07d6707d6306c5e7036b0fb6307b5b07b5309a6f06a6b09a6706a6309a453d24409a3f06a330386f0486b03867048630385f0485b03857048530383f048330382f0482b038270482305e7f05e7e05e7d05d7f05d7d05d7b05d7709d7505d7305d6b07d6905d6705d6305d6105c7b05c7305c6b0dc6905c6305c6109c5b09c5305b7b06b7905b7305b7105b6b06b6905b6305b6109b5e06b5306b5206b4305a7b05a7a06a7906a7805a7705a7605a7305a7205a7105a7005a6705a6606a6508a6406a4f0ba4e06a4306a4206a3f06a3e06a3d0387f0487b03877048730386f0386d0486b0586a04869048680386705866038650386404863048610385f0485b03857048530384f048430383f048330382f0382d0482b048290382703825048230482105d6f08d6b08d6705d6308c6b05c6309c5b09c5306b6b05b6306b5306b4306a6708a6606a6506a5709a5606a5506a4f0aa4e06a4306a4206a3f06a3e06a3d0386f0486b03867048630385f0485b03857048530384f048430383f048330382f0382d0482b048290382703825048230482106e7f06e7e06e7d09d7f08d7b07d7905d7305d7105d6f09d6d08d6b08d6709d6505d6308c7b0bc790bc730fc7108c6b05c6309c5b09c5306b7b06b7906b7306b7106b6b06b6905b6306b6109b5e06b5306b5206b4305a7f05a7e05a7d05a7c05a6f05a6e06a6b06a6a06a6906a6805a6305a6206a6106a6006a4f0ba4e06a4306a4206a3f06a3e06a3d0387f0387d0487b04879038770387504873048710386f0486b03867048630385f0485b03857048530384f048430383f048330382f0382d0482b048290382703825048230482106d6f06d6e06d6d08c6f08c6b05c6905c6305c6105c5f09c5d08c5b08c5708c5505c5308b6b08b6908b630ab6108b5b05b5309b4b0bb4306a6b06a6906a6306a6106a5b06a5905a5306a5106a4306a330386f0386d0486b04869038670386504863048610385f0485b03857048530384f0484b03847048430383f048330382f0482309e7f09e7b09e7709e7309d6a0bc7f05c7e0ac7b0bc7a0bc770dc760ac7305c7206c5d06b7b06b7309b6e06b6306b6206b5106b4306b4106a7f0ba7e06a7b06a7a06a770ba7606a7306a7206a5106a5006a3f06a3e06a3d0387f0487b03877048730386f0486b03867048630384f0384d0484b04849038470384504843048410383f048330382f0382d0482b048290382703825048230482109d6f0bd6b09d670bd6309c5a0ab6f05b6e0ab6b08b6a0ab6708b660ab6305b6206b4d06a6b06a6306a5306a4106a3306a310386f0486b03867048630385f0485b03857048530383f0383d0483b04839038370383504833048310382f0482305c6a05b6a05b5a0383d04839038350483105d7a07c6e05c6a07c6605c6205c5d05a7e05a7a05a7605a7205a4e05a4d05a4c05a4a06a4906a4805a4606a456824405a4205a4105a400384d0584a0484904848058460384503844048410382d04829038250482107d6f07d6b07d6707d630dc6b6746307c5b07c5306a6f05a6e06a6b06a6a06a6708a6606a6305a6206a4f0aa4e06a4306a420386f0486b03867048630385f0485b03857048530384f048430382f0382d0482b048290382703825048230482109d6f7956b09d67775637546b7346309c5b7145306b6b06b636f35e06b532e35206b436e26f05a6e06a6b6d26a6c2676b26606a6305a626a24f6924e06a430624206a3f6623e2e23d0386f0486b03867048630385f0485b03857048530384f048430383f048330382f0382d0482b048290382703825048230482105d6f09d6d08d6b08d6708d6505d6305c5f05c5e08c5b06c5a08c5709c5608c5305c5208b6b08b6905b635d36109b5b5635308b4b0ab4908b4308b410386f0486b03867048630385f0485b03857048530384f0384d0484b04849038470384504843048410383f0483305d6f07d6d07d6707d6505d6308c6b06c6a05c5305c5208b6b05b6307b5b07b530bb4b0ab490bb430ab4107a520386f0486b03867048630385f0485b03857048530384f0384d0484b04849038470384504843048410383f0483308e7a05e7205d7f05d7e07d7d07d7707d7505d7305d7207d6d07c7709c7607c7507c6d6346c05c5f05c5e05c5d08b7b05b735836107b5b07b5307b4b0fb4907b4307b4107a520387f0487b03877048730386d0386c04861048600385f0385d0485b0385703855048530384f0384d0484b04849038470384504843048410383f0483305d6f05d6d05d6b05d6707d6505c6305c6205c5305c5205b6b05b6307b5b07b530bb4b0ab490bb430ab4107a520386f0486b03867048630385f0485b03857048530384f0b84e0384d0384c0484b048490384703845048430b84204841048400383f0483305e7a05e7205d7f05d7d05d7b05d7a05d7705d7607d7507d6d05c7f05c7e05c7d05c6d6146c05c5f07c5e05c5d05b7b05b7310b6107b5b07b5305b4b10b4905b4305b4107a520387f0487b03877048730386d0386c04861048600385f0485b03857048530384f0384d0484b0584a04849048480384705846038450384404843048410383f0483305d6f08d6b08d6705d6308c5f07c5e09c5b06c5a09c5706c5610c5307c5205b620386f0486b03867048630385f0485b03857048530384f0384d0484b0484903847038450484304841 18 262143 7 127 11 2047 20 1048575
def cc_58_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xa1472779b982ba492f8e87a21b184c76061a7d091cc506fa6dab27611396936538d93a284ac791b2042098ec38340e0bea3294cc8d301d0c86028148703e280e22c2a1d048c00024 0x5d6f05d6e08d6b06d6a08d6706d6605d6305d6205c6f07c6b08c6705c630386f0486b03867048630385f0385d0485b04859038570385504853048510384f0484b038470484306d6d07c6105c5f07c5b08c5705c5306a6d05a5f05a5e06a5b06a5705a5305a529a1600386d0385f0485b03857048530384f0484b03847048430382f0482b03827048238d67d09d7d9f57c07d7107d7005d6f07d6b08d6705d630ac700bc5a0bb7d9e37c07b7107b7005b6f05b6e07b6b08b6a08b6708b6605b6305b620bb4d05a620ba3a9d238991700387d048710386f0486b03867048630385f0485b03857048530383f0383d0483b048390383703835048330483105d6f08d6b08d6705d630bc5205b6f05b6e08b6b08b6a08b6708b6605b6305b620bb4d0896b0b95f0995b099570b9530993f0c93d0c93b0c9390c9370c935099330c9310386f0486b03867048630385f0485b03857048530383f0383d0483b04839038370383504833048310381f0481b038170481305c5f07c5b08c5705c5305a5f06a5b06a5705a530695b0794f0b94b0b947079430692b0385f0485b03857048530384f0484b03847048430382f0482b03827048230381f0481b038170481305d6f07d6b08d6705d630bc5a05b6f05b6e07b6b08b6a08b6708b6605b6305b620bb4d0ba3a9a2380896b0795f0b95b0b957079530793f0b93d0b93b0c9390b9370c935079330b9310386f0486b03867048630385f0485b03857048530383f0383d0483b04839038370383504833048310381f0481b038170481305c5f08c5b08c5705c5308b5b05b539b34b993430895b0c94f0c94b0c9470c9430c93f0c9330385f0485b03857048530384f0484b03847048430383f048330381f0481b03817048138c56da546da446105c5f08c5b08c5705c53a336108b5b05b53a034b9c34305a52981600386d048610385f0485b03857048530384f0484b03847048430383f0483305d6f05d6b05d6705d6305b6b05b6a05b6705b6605b6305b5305b5205a6b06a5b06a5306a3b06a3906a3306a310386f0486b03867048630385f0485b03857048530383f0383d0483b04839038370383504833048310382f0482305e7f05e7b05e7705e730fd6205c7f05c7e05c7b05c7a05c7705c7605c7305c720fc5d05b7b05b7a05b7606b6b06b6306b4b06b4906b4306b4105a6f07a6e05a6b05a6a05a6709a6605a6305a6205a5d0aa5c05a4f09a4e05a4d09a4c05a4b05a4a05a4905a4805a470ea4605a459624405a4305a4205a4105a4005a3f8e23e05a3d0592a8b1280387f0487b03877048730386f0486b03867048630384f0384d0484b04849038470384504843048410383f048330382f0382d0482b048290382703825048230482107d6a05c7a05c7605c6a05b7e05b7a05b7605b7207b5d0fb5c05b4e05b4d05b4c05a7a05a7606a4906a4106a3906a310384d0484903845048410383d04839038350483105d6f05d6b05d6705d630fc5a05b6b05b6a05b6705b6605b6305b5b05b5a05a6b05a6a05a6606a5b06a5306a3b06a3906a3306a310386f0486b03867048630385f0485b03857048530383f0383d0483b04839038370383504833048310382f0482305e7f05e7b05e7705e730fd6a05c7f05c7e05c7b05c7a05c7705c7605c7305c720fc5d05b7b05b7a05b7606b6b06b6306b4b06b4906b4306b4105a6f07a6e05a6b05a6a05a6709a6605a6305a6205a4f07a4e05a4d07a4c05a4b05a4a05a4905a4805a479424605a459324405a4305a4205a4105a4005a3f8d23e05a3d0592a8a1280387f0487b03877048730386f0486b03867048630384f0384d0484b04849038470384504843048410383f048330382f0382d0482b048290382703825048230482105d6f05d6e05d6b05d6705d6305d6205c6f05c6b05c6a05c6705c6605c5f05c5e05c5d05b6b05b6307b5b07b5307b4b0ab4907b4307b4105a6b06a5b06a5906a5306a5106a4b06a4906a4306a4106a330386f0486b03867048630385f0385d0485b0385703855048530384f0384d0484b04849038470384504843048410383f048330382f0482305d6b05d6a05d6705d6605d6305c6f05c6e05c6b05c6705c6305c6205c5f05c5e05c5d05b6b05b6309b5b09b5909b530ab5109b4b09b4305a6b06a5b06a5906a5306a5106a4b06a4906a4306a4106a330386f0486b03867048630385f0385d0485b04859038570385504853048510384f0384d0484b0384703845048430383f048330382f0482305d6f05d6b05d6705d6305c620ac5a0ab5f07b5e0ab5b09b5a0ab5709b560ab5307b5205b4d05a6b06a5b06a5306a4106a3306a310386f0486b03867048630385f0485b03857048530384d0383f0383d0483b04839038370383504833048310382f048230bd6205c7e05c7a05c7605c720bc5d07a6e06a6a09a6606a6209a4e06a4d09a4c06a4a06a4906a480ea4606a450ea4406a4206a4106a400384d0484903845048410382d0482903825048210bd6a05c7e05c7a05c7605c720bc5d06b4a06b4807a6e06a6a09a6606a6207a4e06a4d07a4c06a4a06a4906a480ba4606a4510a4406a4206a4106a400384d0484903845048410382d04829038250482105d6f05d6b05d6705d6305c6b05c638e45b8d45306a5f07a5e06a5b06a5a06a5709a5606a5306a5206a4f0aa4e06a4306a420386f0486b03867048630385f0485b03857048530384f048430382f0382d0482b048290382703825048230482105d6f05d6b05d6705d630fc5205b6f05b6e05b6b05b6a05b6705b6605b6305b620fb4d05a6b06a5b06a5306a3b06a3906a3306a310c95f0995b099570c9530993f0c93d0c93b0c9390c9370c935099330c931069230386f0486b03867048630385f0485b03857048530383f0383d0483b04839038370383504833048310382f048230381f0481b038170481305d6f05d6b05d6705d630fc5a05b6f05b6e05b6b05b6a05b6705b6605b6305b620fb4d05a6b06a5b06a5306a3b06a3906a3306a310795f0c95b0c957079530793f0c93d0c93b0c9390c9370c935079330c931069230386f0486b03867048630385f0485b03857048530383f0383d0483b04839038370383504833048310382f048230381f0481b038170481305c5f05c5b05c5705c5305b5b05b538b34b8a34305a5b06a4b06a4306a330c94f0c94b0c9470c9430c93f0c933069230385f0485b03857048530384f0484b03847048430383f048330382f048230381f0481b038170481305d6f05d6b05d6705d6305c6b05c639545b9245305b6b05b6a05b6606b5b06b5306b4305a5f9125e05a5b05a5a05a579025605a5305a5205a4f8f24e05a4305a4205a3f8c23e05a3d0592a891280386f0486b03867048630385f0485b03857048530384f048430383f048330382f0382d0482b048290382703825048230482105e7f05e7e05e7d05d7b05d7a07d7905d7705d7605d7305d7105d6705d6607d6505c7e05c7605c664a46407c5e05b7b05b7305b6b10b6905b6305b6107b5b07b5310b4907a5a0387f0487b03877048730386f0386d0486b04869038670386504863048610385f0485b038570485304849038450383f0483307e7f07e7e07e7d05d7f05d7e05d7d05d6f05d6e07d6b07d6905d6305d6207d6109c7e4d47c05c6e08c6607c5e08b7b09b7909b7314b7108b6b05b6307b5b07b537c34907a5a0387f0387d0487b04879038770387504873048710386f0486b03867048630385f0385d0485b03857038550485304849038450383f0483305c6f05c6d07c6b06c6908c6705c6507c6307c6105c5f07c5b07c5908c5705c5307c5108b6b08b6908b630ab6108b5b05b537f34b07b430386f0386d0486b04869038670386504863048610385f0485b03857048530384f0484b03847048430383f0483305c6f07c6b08c6705c6308c5f08c5d07c5b06c5910c5708c5507c5306c510386f0486b03867048630385f0385d0485b04859038570385504853048510384f0484b038470484305e7f07e7b08e7705e7305d7e08d760dd6e05c7207b6f07b6e08b6b09b6a10b6709b6607b6307b6208b5908b5810b558435405b4d7026a0387f0487b03877048730386f0486b038670486304859038550383f0383d0483b048390383703835048330483105d6b05c6e09c5e0386f0486b03867048630385f0485b038570485305c6f05c6b05c6705c6305c5f05c5d07c5b06c5905c5705c5505c5305c510fa4a0386f0486b03867048630385f0385d0485b04859038570385504853048510384f0484b038470484305e7f05e7b05e7705e7305d7e05d766756e05c7a05b6f07b6e05b6d07b6c05b6b05b6a05b6709b6605b658236405b6305b6205b5905b5805b558135405b4d0fa6a0387f0487b03877048730386f0486b038670486304859038550383f0383d0483b0583a048390483803837058360383503834048330483105d7d06d7905d7507d7107d6907d6107c5208b7e09b7d0eb7c08b7a08b7908b7808b7608b7508b7405b7205b7105b7005b6e09b6d05b6c08b6a08b6608b6508b6405b6207b4d0387d0487903875048710383d048390383504831 18 262143 7 127 11 2047 20 1048575
def cc_58_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x9f6a26e1f980724b2a8f27627aa8686e082478931d71671e7dba9a6ba61a29864291694f4ff4d25b43f14ce23435468c71c2a2f495a61f4c4672c144b040a10ca70241d03aac001d 0x5d6f05d6d05d6b05d6905d6705d6505d6305d6105c5f05c5e05c5b05c5705c5305c5209b6b09b6909b630ab6105b5b05b5309b4b09b430386f0386d0486b04869038670386504863048610385f0485b03857048530384f0484b03847048430383f0483305d6f05d6b05d6705d6305c6205b6305b620ab5f07b5e0ab5b09b5a0ab5709b560ab5307b520386f0486b03867048630385f0485b03857048530383f0383d0483b048390383703835048330483105d6f05d6d05d6b05d6905d6705d6505d6305d6105c5f05c5b05c5705c530386f0386d0486b04869038670386504863048610385f0485b03857048530384f0484b038470484305e7e05d7f05d7b05d7705d7307d6909d650bc5205b7f05b7e05b7b05b7a05b7705b7605b7305b7209b6909b680eb65bc3640bb4d05a7a0387f0487b0387704873048690486803865038640385f0485b03857048530383f0383d0483b048390383703835048330483105d6f05d6d05d6b05d6905d6705d6505d6305d6105c5f05c5b05c5705c5305a5a0386f0386d0486b04869038670386504863048610385f0485b03857048530384f0484b038470484305e7e05d7f05d7b05d7705d7307d6909d650bc5a05b7f05b7e05b7b05b7a05b7705b7605b7305b7207b6907b680bb65ba3640bb4d05a7a0387f0487b0387704873048690486803865038640385f0485b03857048530383f0383d0483b048390383703835048330483105d6e05c6f05c6b05c6705c63bf459be45505b6b05b63bd359bb34bb934305a6a0386f0486b0386704863048590485803855038540384f0484b03847048430383f0483305d6f08d6b08d6705d6305b6f05b6e08b6b05b6305b6206b5306b5205a6306a5b06a5305a3b05a3906a3305a310386f0486b03867048630385f0485b03857048530383f0383d0483b04839038370383504833048310382f0482305e7f08e7b08e7705e73b556205c7f05c7e08c7b08c7a08c7708c7605c7305c72b545d05b7e05b7305b7206b6b06b6306b4b06b4906b4306b4110a6f07a6e06a6b09a6a09a6709a6606a6307a6209a4f09a4e10a4d09a4c06a4b0ea4a06a4906a4810a470ea4610a45b724406a4309a4206a4106a4005a3f05a3e05a3d0387f0487b03877048730386f0486b03867048630384f0384d0484b04849038470384504843048410383f048330382f0382d0482b048290382703825048230482105b7e05b7207b4a07b4607a6e07a6a07a6607a6209a5e09a5a09a5609a5207a4e07a4a07a4607a4205a3e05a3d0382d04829038250482107d6a05c7e07c7a08c7605c7207c5d05b7e06b7d06b7505b7207a6e06a6207a4e06a4d07a4c06a4906a4506a4206a4106a4005a3d06a3a06a3605a3505a340384d0484903845048410382d0382507d6a05c7205b7e07b7a08b7605b7207b5d06b4d06b4c07a6e07a6210a4d07a3e07a3d07a3c06a3910a3507a3206a3107a300383d0483903835048310382d0382507d6a05c7e07c7a08c7605c7207c5d06b4906b4108a7606a7507a6607a4606a4510a4406a3e06a3d0384d0484903845048410382d04829038250482107d6a05c7e05c7206c6a05b7e07b7a08b7605b7207b5d06b4e06b4d06b4c05a4905a4106a3906a310384d0484903845048410383d04839038350483105d6f07d6b08d6705d6305b6f05b6e08b6b05b6305b6206b5b06b5a05a6306a5b06a5305a3b05a3906a3305a310386f0486b03867048630385f0485b03857048530383f0383d0483b04839038370383504833048310382f0482305e7f07e7b08e7705e73b556a05c7f05c7e07c7b08c7a08c7708c7605c7305c72b545d05b7e05b7305b7206b6b06b6306b4bb434a06b4906b48b334606b4306b4107a6f07a6e06a6b09a6a10a6709a6606a6307a6207a4f07a4e10a4d07a4c06a4bb224a06a4906a4810a47b124610a45b024406a4307a4206a4106a4005a3f05a3e05a3d0387f0487b03877048730386f0486b03867048630384f0384d0484b04849038470384504843048410383f048330382f0382d0482b048290382703825048230482105e7f07e7b08e7a08e7708e7605e7305d7f05d7e08d7705d7305d7206d6f06d6e06d6d08c7b05c7310c6b07c6310c5b10c5907c5310c5105b7e05b7305b7206b6b06b6906b6306b6106b5b05b5905b5305b5106b4306a6b06a6a06a6906a6806a6710a6606a6306a6206a6106a6006a5710a5606a5509a5406a4f10a4e06a4306a4205a3f05a3e05a3d0387f0487b03877048730386f0486b03867048630385f0385d0485b04859038570385504853048510384f048430383f048330382f0382d0482b048290382703825048230482105d6f07d6b07d6a07d6708d6605d6305c6f05c6e07c6705c6305c6206c5f06c5e06c5d08b6b05b6307b5b07b5307b4b0ab4907b4307b4105a6306a5b06a5906a5306a5106a4b05a4905a4305a4106a330386f0486b03867048630385f0485b03857048530384f0384d0484b04849038470384504843048410383f048330382f0482305e7f05e7e08e7b05e7305e7205d7f08d7b08d7a08d7708d7605d7306d6f06d6e06d6d08c7b05c7309c6b10c6910c6310c6109c5b10c5305b7e05b7305b7205b6b05b6906b6305b6106b5b06b5906b5306b5106b4306a6f10a6e06a6d07a6c06a5f10a5e06a5b06a5a06a5906a5806a5306a5206a5106a5006a4f10a4e06a4306a4205a3f05a3e05a3d0387f0487b03877048730386f0386d0486b04869038670386504863048610385f0485b03857048530384f048430383f048330382f0382d0482b048290382703825048230482105d6f05d6e08d6b05d6305d6205c6f08c6b08c6a08c6708c6605c6306c5f06c5e06c5d08b6b05b6309b5b09b5909b530ab5109b4b09b4305a6305a5b05a5906a5305a5106a4b06a4906a4306a4106a330386f0486b03867048630385f0385d0485b04859038570385504853048510384f0484b03847048430383f048330382f0482308d7607d6e07d6d05b7e05b7206b5907a6e06a6d07a6c06a6a07a6606a6510a6406a5a06a5906a5805a3e05a3d0385d0485903855048510382d04829038250482108e7a08e7908e7809d6e09d6d05b7e05b7206b6106a6206a6106a6009a5e06a5d10a5c09a5606a5509a5406a5205a3e05a3d0386d0486903865048610382d04829038250482105e7f08e7b08e7705e7308d7a10c6faa46e0ac6b10c6a10c67a94660ac6310c6206c5d05b7e05b7305b7206b6b06b6306b5105b4305b4106a6f10a6e06a6b06a6a06a6710a6606a6306a6206a5106a5005a3f05a3e05a3d0387f0487b03877048730386f0486b03867048630384f0384d0484b04849038470384504843048410383f048330382f0382d0482b048290382703825048230482105d6f08d6b08d6705d6308c6a0ab5f07b5e0ab5b09b5a0ab5709b560ab5307b5206b4d05a6306a5b06a5306a4105a3305a310386f0486b03867048630385f0485b03857048530383f0383d0483b04839038370383504833048310382f0482305d6f08d6b08d6705d6308c6b05c63b645baf45305b6e05b6305b6206b5b06b5306b43ae25fad25e06a5b6d25aac257ab25606a533a252a824fa724e06a430f24205a3f05a3e05a3d0386f0486b03867048630385f0485b03857048530384f048430383f048330382f0382d0482b048290382703825048230482105d6f05d6e08d6b06d6a08d6708d6605d6305d6205c6f08c6b08c6a08c6708c6605c6308b6b05b6309b5b0ab5909b5309b5109b4b09b4909b439f3410386f0486b03867048630385f0385d0485b04859038570385504853048510384f0484b048490384704843048410383f0483305d6f07d6b07d6a07d6708d6605d6305c6f05c6e07c6b06c6a07c6708c6605c6305c6208b6b05b6307b5ba235907b5307b5107b4b0ab4907b4307b410386f0486b03867048630385f0485b048590385704853048510384f0384d0484b04849038470384504843048410383f0483305d6f08d6b08d6705d6308c6a0ac5208b6b06b6a0ab5f07b5e0ab5b09b5a0ab5709b560ab5307b520386f0486b03867048630385f0485b0385704853048410383f0383d0483b048390383703835048330483105d6f07d6b07d6705d6305b6f08b6b08b6a08b6708b6605b6307b5707b560eb5507b4d0386f0486b03867048630385f0485b03857048530383f0483b0483903837048330483105d6f05d6e08d6b06d6a08d6706d6605d6305d6205c6f08c6b08c6705c630bb420386f0486b03867048630385f0385d0485b04859038570385504853048510384f0484b03847048438e67d09d7d09d7c07d71a257005d6f08d6b08d6705d630bc520eb7da137c09b7109b7005b6f05b6e08b6b08b6a08b6708b6605b6305b620bb4d05a629b1700387d048710386f0486b03867048630385f0485b03857048530383f0383d0483b048390383703835048330483105d6f08d6b08d6705d6309c5205b6f07b6b08b6a08b6708b6605b6309b5709b560bb5509b4d0386f0486b03867048630385f0485b03857048530383f0483b04839038370483304831 18 262143 7 127 11 2047 20 1048575
def cc_58_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x926a231b08c20a2e84868a607a578535cca972025b3a963b297ba6553393eac4e62925a83fb38e7ae33ec0b92d26108822c1b4a85c2216e0457881580c510a108782c2c050c00028 0x9e7f09e7b09e7709e7309d62df47a05c7207c6209b7f0eb7e09b7b09b7a09b770eb7609b7309b7209b5d09b4d06b4c09a6a09a3209a300387f0487b03877048730386f0486b03867048630384d048410383f0383d0483b048390383703835048330483109d6fea56b09d67e7563cc452e536f05b6e09b6be436ae3367e236609b6305b62cc34dbb26fb626ba0267952637d25f09a5b09a574225309a3fe123be0239de23709a33062310386f0486b03867048630385f0485b03857048530383f0383d0483b04839038370383504833048310382f0482b03827048230bb6c06b6006b680bb6407a5c05a5405d6b05d6a05c6b07c6905c6305c6107b4a05a6f05a6b05a6705a630ba5fdc25b06a590ba57db25306a5107a4f07a4b07a4707a430386f0486b03867048630385f0385d0485b04859038570385504853048510384f0484b03847048430382f0482b038270482307d6a05c7a05c7605c7207c5d05b7e05b7206b6a07b6606b4a06b4906b4807b4606b4105a7e05a7206a6a07a6606a4a06a4906a4807a4606a4510a4406a4206a4106a4005a3e05a3d0384d0484903845048410382d04829038250482105e7f05e7e05e7d05d7b05d7a07d7905d7705d7605d7305d7105d6705d6607d6507c5a05b7b05b7a05b7705b7605b7305b7205b6705b6607b65da36407b4d05a7f05a7b05a7705a7305a6f05a6bd926905a6705a6305a6107a5f07a5b09a5907a5707a5307a5107a3f07a3bc923907a3707a3307a310387f0487b03877048730386f0386d0486b04869038670386504863048610385f0485b048590385704853048510383f0383d0483b04839038370383504833048310382f0482b038270482305d6b05d6907c5b07c5905c5307c5107b4a0ba6f10a6b06a690ba6710a6306a6105a5f08a5b08a5705a5307a4f07a4b07a4707a430386f0386d0486b04869038670386504863048610385f0485b03857048530384f0484b03847048430382f0482b038270482305d6e05d6207b6a05b5a06a6a0383d04839038350483105e7e05e7207d6a05c7e07c7a05c7207c5d06b7a08b7606b6a07b6606b4a06b4906b4807b4606b4106a7a07a7605a6a05a6606a4a06a4906a4807a4606a45d624406a4206a4106a4006a3e06a3d0384d04849038450484104839048310382d04829038250482107e7f07e7e07e7d05d7f05d7e05d7d05d6f05d6e07d6b07d6905d6305d6207d6107d6007c5a07b7f09b7e07b7dd737c05b6f05b6e07b6b07b6a05b6305b6207b4d09a7f08a7b09a7908a7709a73d527105a6f08a6b08a6705a6307a5f07a5b07a5707a5307a3f07a3b0da3907a3707a3307a310387f0387d0487b04879038770387504873048710386f0486b03867048630385f0485b03857048530383f0383d0483b04839038370383504833048310382f0482b038270482307d6a05c7a05c7605c7207c5d05b7e05b7206b4a06b4906b4807b4610b4406b4105a7e05a7207a6e06a6a07a6606a6206a4a06a4906a4807a4606a4510a4406a4206a4106a4005a3e05a3d0384d0484903845048410382d04829038250482105e7f05e7e05e7d05d7b07d7905d7705d7305d7105d6707d6507c5a05b7b05b7a07b7907b7805b7705b7605b7305b7205b7105b7005b6705b6607b6508b6407b4d05a7f05a7b05a7705a7305a6f05a6bd326905a6705a6305a6107a5f07a5b07a5707a5307a3f07a3d07a3bcb23907a3710a3507a3307a310387f0387d0487b0387703875048730386f0386d0486b04869038670386504863048610385f0485b03857048530383f0383d0483b04839038370383504833048310382f0482b038270482305d6f07d6705d6307b6708b6607b6507b5f07b5e07b5d07b4d05a6f08a6b08a6705a6307a5f07a5b07a5707a5307a3f07a3b06a3907a3707a3306a310386f0486b03867048630385f0485b03857048530383f0383d0483b04839038370383504833048310382f0482b038270482305c8c07c7807c7006b8808b840db48c434405a48c624407a4007d6a05c7e07c7a05c7207c5d06b7a08b7606b4a06b4906b4807b46c334406b4106a7a07a7607a6e05a6a05a6606a6205a4a05a4905a4807a4606a45c524406a4206a4106a4006a3e06a3d0384d04849038450484104839048310382d04829038250482107e7f07e7e07e7d05d7f05d7d05d6f07d6b07d6905d6307d6107c5a05b7f05b7e05b7d05b7c05b6f05b6e07b6b07b6a07b6907b6805b6305b6207b6107b6007b4d0ba7f08a7bb227908a77d0273cf27105a6f08a6b08a6705a6307a5f07a5b07a5707a5307a3f07a3d07a3b0da3907a37c223507a3307a310387f0387d0487b04879038770387504873048710386f0386d0486b0386703865048630385f0485b03857048530383f0383d0483b04839038370383504833048310382f0482b038270482307d6f07d6e07d6d05c6f05c6d05c5f07c5b07c5905c5307c5108a6f08a6b06a6908a6708a6306a6105a5f08a5b08a5705a5307a4f0da4b5424707a430386f0386d0486b04869038670386504863048610385f0385d0485b0385703855048530384f0484b03847048430382f0482b038270482307d6f07d6b07d6707d6309c6f09c6b09c6709c6307b6f07b6b07b6707b630ba6fb526b0ba670fa6307a5f07a5b07a5707a5309a4f09a4b09a4709a4307a3f07a3b07a3707a330386f0486b03867048630385f0485b03857048530384f0484b03847048430383f0483b03837048330382f0482b038270482305e7e05e7d07d7905d7107d6505b7a05b7605b6a06b6906b6805b6605b6107b5e07b5205a7e05a7d05a7c05a7a05a760ba750ba7405a7205a6a06a6906a6805a660ba650ba6405a6205a6105a6007a3e07a3d0387d038750386d0486903865048610383d038350382d04829038250482107e7f07e7b07e7707e7307d6a07c7fcb47e07c7b07c7a07c770dc7607c7307c7207c5d06b7bb437a0bb7606b7307b6e06b6307b6207b4e07b4c06b4307b4206b4106b400ba7f05a7e06a7bb227a0ba770ba7606a7305a7206a3f07a3e07a3d0387f0487b03877048730386f0486b03867048630384f0384d0484b04849038470384504843048410383f0383d03835048330382f0382d0482b048290382703825048230482105e7e05e7d05d7a07d7905d7605d7105d6607d6505b7a05b7605b6a06b6906b6805b6605b6107b5e06b5205a7e05a7a05a7605a7205a6a06a6906a6805a6606a650ba6405a6205a6105a6006a3e06a3d0386d04869038650486104859048510383d038350382d048290382504821c956f07d6b0dd6707d6306b6b06b6a9d36606b6307b5e06b5306b5206a6f05a6e06a6b06a6a06a6708a6606a6305a6206a3f06a3e06a3d0386f0486b03867048630385f0485b03857048530383f0383d03835048330382f0382d0482b048290382703825048230482107d6a05c7e07c7d10c7c07c7a08c7607c7508c7405c7207c5d07b6e06b6a07b6607b6205b4e05b4d05b4c06b4a08b4906b4807b4608b4510b4407b4207b4107b400384d0484903845048410383d04839038350483107b6807c5a05b6a05b5a05a6a0383d04839038350483106b7808b680483007c5a08b6a06a6a07a5e06a5206a3d04831048300382d0382507e7e07e7d05d7d07d6907d6107c5a08b7a06b78c6372c537008b6a08b6805b6205b6007b5ac4272c327008a6a07a520387d0487903875048710386d038650383d0383c04831048300382d07e7f07e7b07e7707e7307d6ac747a05c7207c6a07b7f10b7e07b7b07b7a07b77c237607b7307b7207b5d07b4d06b4cb327a07a6207a3207a300387f0487b03877048730386f0486b03867048630384d0384c04841048400383f0383d0483b04839038370383504833048310382dd856f07d6bd456707d63cc45ad236f05b6e07b6bd136ace367cd36607b6305b62cc34db926faf26b9c2679226307a5f7125b5225707a5307a3fca23bc8239c123707a33022310386f0486b03867048630385f0485b03857048530383f0383d0483b04839038370383504833048310382f0482b038270482305d6f05d6e05d6b05d6705d6305d6205c6f05c6e05c6b05c6a05c6705c6605c6305c6205b6b05b6307b5b07b5307b4b0ab4907b4307b410386f0486b03867048630385f0485b03857048530384f0384d0484b04849038470384504843048410383f04833 18 262143 7 127 11 2047 20 1048575
def cc_58_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xcac7b1134bd8dadfadb14d6a5bf9ff3269ac90f322dac854c5f540784a1cc2a6d0c19d2e618b97228560d143a947d250aa93e094cf522f098964c200b05a4c110b0253e048980024 0x2e2f81714c1f6b70135303da581ed0c174be0fa5b05d2bbfc94c0f49e07a4b03d2381e90c1747e1423301c2f81216c070ae0485301c2781212c0708e0484301c1f8120cc0705e0482b01c1381208c0bade05d6e02eb68171bc138dc05c6d7f23601717c0f8bc05c5d045b5826d8c0f6b609b5903da981ed440b69605b4304d378229ac114ce09a6303d2f81e96c0f4ae07a5302d2781692c0b48e05a4305d1f84c8cc070de0486b01c3381218c070be0485b01c2b81214c0709e0484b02c2500e11c0b08c0484301c1f8120cc0705e0482b01c1381208c0bade05d6e02eb681759c0faca05c6702e3301f1940b6d605b6303dad81ed4c0f6960ab4903da181ed040b4de05a6b02d3381698c0f4be07a5b03d2b81e94c0f49e07a4b0352481e91c0f48606a4105d1f8368cc070de0486b01c3381218c070be0485b01c2b81214c0709e0384d024258121240708e03845024218121040707e0483301c178120ac0704e0482302eb78175ac0bace05c6203e29016d8c0b6c407b5303da9016d340b4de05a6b02d3381698c0f4be7825b0852b81e94c1549a0aa3f0551d81a8e41546e0aa330351880e1bc090d6038670243180e17c090b6038570242980e0fc0707a0483b0241c80e0dc0706a048330241880e0bc0905603827024118175bc0bad605d6702e3581718dd08b607c5302db7016dac0b6c605b6203daf01ad6c0d6a606b52035a18169bc0b4dc05a6b02d318169880d4be07a5e0352d81a94c0d4a406a4f0552701a90c0d48405a3f02d1f0168f4070de0486b01c3381218c070be0485b01c2b81214c0709e0484301c1f8120cc0705e0382d024158120a40704e03825024118120840bade05d6d02eb58175a80bace05d667eab28171bc0b8dc05c6d02e2fbf11780b8ba05b6b02db1b9cd6c0f6a605b4b7d9a4816d0c0b68205a6f02d3581699c0b4c607a5f3b92d98095c0f4a605a4f02d25be89240b48e05a4302d208808fc224660386f0243580e19c090c60385f0242d80e15c090a60384f01c2681212c0b094048490242400e11c0b08c0384501c2201210c090820383f0241980e0bc0905603827024118179fc0fcf608e7a0473b8239d80bafe05d7e03eb78235b811ada05c72045b5822da8116d208b68045b3842d980f6c607b62045b081ed80116ae10b56045aa826d500b69a05a7f0453d8229dc0b4e607a6f06d3584299c0f4c607a5f06d2d836964214ae07a5306d288228fc1147a08a3b0851c8228dc1746a08a330451880e1fc090f6038770243980e1bc090d6038670243180e17c070ba0485b0242c80e15c070aa048530242880e0fc0707a0483b0241c80e0dc0706a048330241880e0bc0905603827024118175bc0fad607d6a03eb38235980b8de05c6e03e2f81f1780f8ba05a6f0453582299c0b4c607a5f03d2d81e95c0f4a607a4f03d2581a9240f48e07a430352080e1bc090d6038670243180e17c090b6038570242980e13c0709a0484b0242480e11c0708a048430242080e0bc0905603827024118179cc0bce408d7b046bd0235dc11aec05d73046b78235b811ada05c72045b7842db8116da07b6c045af842d78116b608b5a045ac822d60116a608b52045a8822d400b69a05a7f0453d8229dc0b4e610a6f04d358369a4134ce0da6306d3084297c134b609a5706d298228fc1147a08a3b0851c8228dc2146a08a330451880e1fc090f6038770243980e1bc070da0486b0243480e19c070ca048630243080e17c090b6038570242980e0fc0707a0483b0241c80e0dc0706a048330241880e0bc09056038270241181758c0bac408c6b0463502319c118cc05c630462f823178118ba05a6f0453582299c0b4c609a5f04d2d81a964134ae09a530352882693c1349609a4704d2180e1bc090d6038670243180e17c070ba0485b0242c80e15c070aa048530242880e13c09096038470242180e0bc0905603827024118175bc11ad608d6702eb1817188116be10b5e045ad822d68116ae10b56045a9822d480b69a06a6b0352d81a94c0d46606a3102cb78225ac112ce0c95f064ad83255c192a60692301c378121ac070ce0486301c2f81216c070ae0485301c1f80e0f4090760483901c1b80e0d4090660483101c1781208c0703e0481b01c0b81204c0bcfe08e7b0473b8179cc0bae408c6f086370231ac118d408c670863302318c118c405c5d035bd822de8116ec06b6b035b1822d381169806b43045a101ad040d6800da6f0a53701a9ac1b4d40da670a53301a98c1b4c406a3f0451f0228f41b254f412801c3f8121ec070ee0487301c378121ac070ce0486301c2780e134090960484901c2380e114090860484101c1f8120cc0705e0382d024158120a40704e03825024118120840bade08d6b046b381758c0d6d606b6a045b301ad6c0d6a606a5f03d2f01a96c0d4b406a5704d2b01a94c0d4a406a3f0351f01a8f40d2540c92801c378121ac070ce0486301c2f81216c070ae0485301c1f8120cc0705e0382d024158120a40704e03825024118120840bcfe08e7b0473b8179cc0bae405c7206e35037188116de0bb6e045b5822da8116ce10b66045b1822d880b6ba08b4d035a60229e81146408a3001c3f8121ec070ee0487301c378121ac070ce0486301c2680e130090820484001c1f80e0f4090760483901c1b80e0d4090660483102eb78235ac11ace05d6302e313e0d7dee6bc08b5b721ad3d8d5dea6ac08b53689a9016d340b4de08a6b0453381698d064be7525b2f12b91c94c1147ef323b7911cbc48dc114660f23101c378121ac070ce0486301c2f81216c070ae0485301c1f80e0f4090760483901c1b80e0d4090660483101c178120ac0704e0482302eb78175b80bace05d6302eb101719c0b8cc05c5f02e2f0171740b4de05a6b02d3381698c0f4be07a5d03d2d81e95cb64aa07a5303d2781e92c0d49207a4703d2181a904070de0486b01c3381218c070be0485b01c2b81214c0709e0384d024258121240708e03845024218121040705e0482b01c1381208c0bad605d6a02e378171b80b8d605c6302e3101717c0b8bc05c5d02d378169ac0b4ce05a6304d2f82696c0d4b209a5704d2981a9441349e8224d04d2582691c1348a09a4301c378121ac070ce0486301c2f80e174090b60485901c2b80e154090a60485101c2781212c0708e0484301c178120ac0704e0482302eb78175ac0bace05d6302db7016d8c0b6c406b5b035ad168d580d6a606a5f03d2f01a96c0d4b406a5704d2b01a94c0d4a405a3f02d1f0168f4070de0486b01c3381218c070be0485b01c2b81214c0707e0483301c1780e0b4090560482901c1380e094090460482102eb78175ac0bace05d6302e35016d7dde6bc05b5b02dad016d5ddc6ac05b5302da9016d340b4de05a6b02d3381698d004be7325b2c92b91094c0b47e05a3b7691c8168dc0b46605a3101c378121ac070ce0486301c2f81216c070ae0485301c1f80e0f4090760583a0241c8120e00706e0583601c1a80e0d0090660483101c178120ac0704e0482302eb781f5b40face07d6502e318171880f6a405a6f0453582299c0b4c607a5f03d2d81e95c0f4a60ba4f0752581a9241748e0ea430352080e1bc090d6038670243180e17c090b6038570242980e13c0709a0484b0242480e11c0708a048430242080e0bc0905603827024118179fc0bcfc07e7d03f3b81f9d40bce605e7203ebb8275d80faea05d6f02eb70175b40f8c405b7f02dbf022dec116f405b7302db901ed5c0f6ac09b55759aa01ed340b4fe08a7b0453b8169cc0f4de07a6b03d3381e98c0f4be07a5b07d2c81e95c0f4a607a5104d1f8268ec1b47209a3704d198268c4070fe0487b01c3b8121cc070de0486b01c3381218c070be0385d0242d812164070ae03855024298121440707e0383d0241d8120e40706e03835024198120c40705e0482b01c1381208c0bade05d6d02eb381f5940b8d605c6a03da90169bc0b4d605a6702d3181e97c0f4b607a5703d2982e93c1d49606a4905d2383a90c0d4820386f0243580e19c090c60385f0242d80e15c090a60384f01c2681212c090920384701c2281210c090820382f0241580e09c0904607d6202e3d0171d80b8e407c5d02dbf016dc80f6dc06b62035a501ad240d69009b46035a08169f80b4e407a6e0353101a9280d49206a4804d2301a9141748806a420352081a9000b47c05a3d01c268121240708a0484101c168120a40704a0482102f3f8179f40bcf605e7a02f3b8179d80fcea09e7402ebf8175f80bafa05d6f03eb70175b40f8c405b7b02dbd016ddc0b6ec05b7302db9016d5c0b6ac09b55749aa01ed340b4fe05a7b02d3b8169cc0f4de07a6b04d3481e99c0f4c607a6102d2f81696dd04b205a5702d298169441347e09a3b0751c8268dc1346609a3101c3f8121ec070ee0487301c378121ac090d20386702431812184070be0385d0242d816168090b20485801c2b816158070aa03854024298121440707e0383d0241d8120e40706e03835024198120c40705e0482b01c1381208c13ac405c7a02e3b0171c8138ba05b7e02db901ad280d69206b4804da303ad100d68205a7e02d3901e9b80d4d409a660353101a9280d49206a4804d2301a9141d48806a420352081a9000b47c05a3d01c268121240708a0484101c168120a40704a0482102f3f8179f80bcfa05d7f02ebe8175ec0baee09d7502eb581f5a4138a405b7b02dbd026de4136f005b7702dbb016dcc0b6e405b7102db8016d9c0b6cc09b65045b2026d340b4fe05a7b02d3b8169cc0b4de05a6b7313481699c0b4c605a6104d2f82696c134ae09a5304d1f8268f4134760ea3904d1b83a8d41346609a3101c3f8121ec070ee0487301c3780e1b4090d60486901c3380e194090c60486101c2f81216c070ae0485301c1f80e0f4090760483901c1b80e0d4090660483101c178120ac0704e0482302eb78235ac0bac608b67045b3022d94116ae09b56045aa822d340b4de08a6b0453381698c134be09a5b04d2b82694c1147e08a3b0351c8228dc1146606a3101c378121ac070ce0486301c2f81216c070ae0485301c1f80e0f4090760483901c1b80e0d4090660483101c178120ac0704e048230473f8279f813cfa05d7302eb88175bc13ada08d6704eb281758c138a405b7f02dbf016df40b6f805b6f02db7022dac116d409b69045b4016d8c0b6c409b6104db0026d341d4fe08a7b0753c8229dc1d4e60fa7102d378229ac114ce05a6304d2f82696c134ae09a5304d1f8268f4134760da3904d1b83a8d41346609a3101c3f80e1f4090f60487901c3b80e1d4090e60487101c378121ac070ce0486301c2f81216c070ae0485301c1f80e0f4090760483901c1b80e0d4090660483101c178120ac0704e04823046b78235b811ada05c6302e3081717c138ba08c570462a81714c114de08a6b0353482299c114c606a6102d2f82296c114ae05a530752782692c1348e0da4301c3780e1b4090d60486901c3380e194090c60486101c2f81216c070ae0485301c2781212c0708e0484301c178120ac0704e0482304f3f8279ec13cee09e7304eb10271fc1d8fc09c7b04e3d0271dc1b8ec09c7304e390271740d6f606b73035b5826da8136cc09b4e04da601ad0c1368406b41035a003a9fc0b4fc06a7b0753d03a9dc294ec06a7302d3901a8fc1347c09a3d01c3f8121ec070ee0487301c378121ac070ce0486301c2780e134090960484901c2380e114090860484101c1f8120cc0705e0382d024158120a40704e038250241181208413ade0dd6b04eb383b58c0d6d606b63035ad81ad68136ac06a6f02d3701a9ac0d4d406a670453301a98c0b4c406a3f0351f01a8f4070de0486b01c3381218c070be0485b01c2b81214c0707e0483301c1780e0b4090560482901c1380e09409046048210473c8279c413ac405c7e04e3e83b1f0118f408c760463a8231d00b8e409c5d03db7022da8136cc06b6202da7016d340b69806b4a045a481ad201368c08b45075a2022d081168208b4001c268121240708a0484101c1e8120e40706a04831 18 262143 7 127 11 2047 21 2097151
def cc_58_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x2282c836d5f03b760c1bd3666521832c5674d3f35490d906bb3c2b0ec0931d28b02e254d893041fca0719b1195c29b9030ec070a01c00000e 0x2eb581759c0bac605c6204e2d016d8c0b6c409b5b045ad016d340b4de05a6b02d3381698c214be09a5b04d2b94094c1547e0aa3b0351c82a8dc1546606a3101c378121ac070ce0486301c2f81216c070ae0485301c1f80e0f4090760483901c1b80e0d4090660483101c178120ac0704e0482302eb581759c0bac605c6b02e3182716db28a605b6e02db5816d8c0b6c406b5b035ad026d580d6a606b4302d378169b80b4d605a6302d3101a96c0d4b406a5704d2b01a94c0d49e0aa4e0352181a9080b47e05a3e02d1e80e1bc090d6038670243180e17c090b6038570242980e13c090860383f0241980e0bc0705a0482b0241480e09c0704a04823024108175bc0badc05d6d02e358171aa288d205c6702e3301718c0b8c205c5702e2b44d1540b6d605b6302dadc5cd640b6a605b5104da5b60d0c0b4de05a6b02d3381698c0b4be05a5b8b12c81695c0b4a605a514392782692c1348e4c2431591f8688cc070de0486b01c3381218c070be0385d0242d812164070ae03855024298121440709e0484b01c2381210c0707e0483301c178120ac0704e0482302eb38175980faca05c6702e3301f195fc8c805c5f02e2f0171740b6d605b6303dad81ed4c0f69607b4302d378169ac0b4ce05a6303d2f81e96c0f4ae07a5303d2781e92c0f48e07a4305d1f8648cc070de0486b01c3381218c070be0485b01c2b81214c0709e0484b01c2381210c0707e0483301c178120ac0704e0482302e378171b80b8da05c5f02e2f01714c0b8a405c51045b5822da4116c60ab6102dad816d4c1369607b43045378229ac0d4d208a670453181a9840b4be05a5b02d2b81694c0f49e09a4b04d2381e90c5247e0da3301c3780e1b4090d60486901c3380e194090c60486101c2f81216c070ae0485301c2781212c0708e0484301c1f8120cc0705e0482b01c1381208c0bcfe05e7e03f3e81f9dc0fcea05e7302f3901f5dc11aec07d7502eb78175b80bada08c7a03e3101f1480f8a008b7b045bd016d8c0b6c407b4d02d3f8229ec114ee05a7303d3781e9ac0f4ce07a6303d2f81e9740f4b60fa5903d2b83e9540f4a607a510551f8368ec1b4720ba37055198368c4070fe0487b01c3b8121cc070de0486b01c3381218c070be0385d0242d812164070ae03855024298121440707e0383d0241d8120e40706e03835024198120c40705e0482b01c1381208c0bade08d6702eb18231a80f8a408b6b045b5016d4c0b6a407b4d02d378229ac114ce05a6303d2f83e96c1f4ae07a530551f82a8ec0d4720aa370551981a8c4070de0486b01c3381218c070be0485b01c2b81214c0707e0383d0241d8120e40706e03835024198120c40705e0482b01c1381208c0bcfe05e7e03f3e81f9dc0fcea05e7302f3901f5dc11aec07d7502eb78175b80bada08c7b02e3981f1ac0f8c607c5b07e2c81f14c0f8a206b7b045bd022dd80b6e607b6e035b581ad8c0f6c407b5e03dae01ad4c0f6a406b51035a801ad0c0d4f608a7a0453b8229d80b4e605a7203d378169b80d4d607a6a02d318169881749e0ba4e035218369080d47e07a3e03d1e80e1fc090f6038770243980e1bc090d6038670243180e17c070ba0485b0242c80e15c070aa048530242880e13c090860383f0241980e0bc0705a0482b0241480e09c0704a04823024108175bc11ace05d630463581718c1f8b607c53035b581ada8116cc05b6303daf01ad6c0d6a606b52035a181a9ac0d4d406a670453301698c0d4be05a5e0352d81694c0b4a406a4f0552701a90c0d48406a3f0351f01a8f4070de0486b01c3381218c070be0485b01c2b81214c0709e0484301c1f8120cc0705e0382d024158120a40704e03825024118120840bcfe05e7e03f3e81f9dc0fcea05e7302f390235e80bae407d6a02eb101f1dc118ec07c7502e378171b80b8da07c5d0362e022dec0b6e607b6b03db1836d440f6960fb4903da181ed04114f407a6203d2101e900070fe0487b01c3b8121cc070de0486b01c3381218c070ba0385c024288121400709e0384d024258121240708e03845024218121040707e0483302eb78175ba28ada08d67862b281758c0bac408c6789a334311940b8be05c5e02e2e822dac0b6c6ea35b03da9c48d2e2269207b43689a08169bc114d608a6702d3181e97cf24b66225703d2981e93e204970f2498712381e90c744822723f0b91980e1bc090d6038670243180e17c090b6038570242980e13c0709a0484b0242480e11c0708a048430242080e0fc090660382f0241580e09c0904605d6f02eb70175b40b8be05c5e02e2e822dac116c607b5b03da981ed2c0f68608a6f0453582299c114c607a5f03d2d81e95c0f4a607a4f03d2581e91c0f4860ba3f06d1980e1bc090d6038670243180e17c090b6038570242980e13c09096038470242180e0fc090660382f0241580e09c0904608d88046440231400d699072800552802a8c007098048400473f8239f811cfa05d7f02ebf0175f40bade05d6e046b58235a40bac605d6204eb08231e8118f008c6a04e2d022dac0f6d405b5b02dad022d34114fe14a7d0453d8229e4114ee08a7504539c189c40b4de08a6b0453381698c134be09a5b04d2b82694c1b4820aa3f06d1d8368e61646e0aa3306d1880e1fc070fa0487b0243c80e1dc070ea048730243880e1bc090d6038670243180e17c090b603857024298121040707e0383d0241d8120e40706e03835024198120c40705e0482b01c1381208c0bade08d6b02eb18231a8138b408b6b03db5016d6c0b6b408b4d02d378229ac114ce05a630a52f82696c134ae4b2530552082a8fc1547606a390551b82a8cc0d4620386f0243580e19c090c60385f0242d80e15c090a60484101c1f80e0f4090760483901c1b80e0d4090660483101c178120ac0704e048230473f01b9f011afe08d7e046be8175a411aca05c7f02e3f0171f40f8d205c6502e2f817178118b608c5902e29817148138a208b7b045bc822dcc296e20db69045ad816d4c1369609b430453d0229e0114b409a4a06d1900e1fc070fa0487b0243c80e1dc070ea04873024388121a4070ca0385f0242d80e15c090a60384f0242580e11c090860383f02419812084118a006b4c0552e0121000bcfc08e7902f390279c411af409d6a03e3d0171a8118ba08b7a045bb026da8136cc06b5106da8036d280d69206b48839a301e9e8114ec05a7202d350169980f4c40da5d0552e0228f81147a0485101c268121240708a048410241c8120c40705a0482901c1281208411cfc08e7d02ebf0175f40badc08d6902eb1027584118e40ac70045b5022d98136b409b56035a681a9e40d48206a3101c3e8121e4070ea0487101c2680e0f40907203835024188239fc11cfc08e7d02ebf8175f80bafa05d6f02eb70235ac11ad205d6302eb1027584118f608c7904639c191c4118d605c6304e2d82714c0d6f608b7a035bc81ade0116ec08b74035b5822da8116cc05b63035ad826d68136ac06b53121a701ad0c1b68406a6b03d3502299c114cc05a6302d3101696c0b4b409a5702d2b01a94c0f4a40da4f8292701a90c1b48406a3f0451f0228f4070fe0387d0243d8121e4070ee03875024398121c4070de0486b01c3381218c070be0485b01c2b81214c0709e0484301c1f8120e4090660483101c1780e0b4090560482901c1380e094090460482102eb78235ac0bac608c6b02e3182716daa8a606b6b035b5022d980b6c606b5b035ad026d580d6a62334e035a181ad080d4d606a6a035338229980b4c605a5b02d2d01a95c0b4ac06a530352782a9380d48606a420351f81a8f80d47a0386f0243580e19c090c60385f0242d80e15c090a60384f0242180e0fc09072048330241880e0bc0705a0482b0241480e09c0704a04823024108235be18adcfc56d02e378171b80b8da05c5f02e2f02316e188b205c5302e293f5144116d6e4369851b1c24d84116b605b5304da5b50d0e104de08a6b3693482299e084c70326102d2f82296c114ae05a534312782692c1348e492431111f8548cc070de0386d024358121a4070ce0386502431812184070be0485b01c2b81214c0709e0484b01c2381210c0707e0483301c178120ac0704e0482307e35016d680b6a40fb4d06d1c8368c40707a0483901c1a8120c41b6d40bb6603d2f0169680b4ac05a52801270369081747c0da3d01c168120a40704a04821 18 262143 7 127 11 2047 21 2097151
def cur_58 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_58_8 (Nat.sub p 256)) (cc_58_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_58_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_58_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_58_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_58_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_58_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_58_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_58_0 p) (Nat.blt p 32)
def f_58 : Nat → Nat × Nat := unpackForestF 0x8b3598b25900c5f8756d874668734b873498724b872498724700c5b81c5985a3781b6381b6181a6f83b4682c7182a4e81a6381a6100c577fb538024e7fa537f46c7d5657d45e7d3497d24900c5378b5f78b5e78b5778b567a12878a3b78a3978a3700b5b76b5e76b5676a3900b5375b546f56b74354742596f563732696f36f6f36a6f3676f3666f23b6f2396fc7a6f23700b4b6da5b6da536cb646ca6960d6f6ab7c6b2446aa7160d6769a6960b6f60b6a67a7367a7160b6760b6660b4d65c7e60a3b64d6f60a396147a61b7261b7061a7261a706137660a3700b435cc595cc555cb595e3645cb4b5d3645cb4300a5f5ba4453c5b5845d5834a583465824a582465824453c5353a5f53a5e53a5753a5654c6e54c6653a4f53a4e00a5b4c46d4c4614c36150d7050b7c4c34b4ed7c4eb7c4ea384c3434cb4b4d2384cb434c16000a574b24444c5b49a4649a4444c5344a5e44a5644a4e46c5b46c5344a3e4534b453434492800a533dd6f3dd673dc66423543db6b40b6440b543db633f5763f3543db5b3e5673db4900a4f3356b3c459335633b2443346b3a2443346339244334533836b3335e3326f3326a33267332663324f3324e3424433c633323e00a4b2956a31c6c2946b30c6c294632fb6c2936b2d6782d36c2d35c2d238293632c56b2935129e7a2ad7029b7629b6c2934300a4726c692735b2735326a641756f254712527c17567242441746b22a4522a441746321a441745b1eb6b1f45b1f25b1f2431ea5c173561726f1726a1cc71172671bb4b172661a27e1a2761724f18d6f18d671724e1723e1723d00a43163640ed6f1537c14576143540ed6b11b7e11b7c11a7211a700ed6710b540ed630eb660eb5e0eb5600a3f0da640156f0c67d0c2540156b0b27c015670a57c0967509254015630126f0126a0657d065710617001267012660125f045660125e0125a012570246a012560125200a330003f 9 11
set_option maxHeartbeats 0 in
theorem rc_58 : dagCheckRootsV4 fullMask g_58 ep_58 280 bds_58 (dagTraceF fullMask rootStock 11 f_58) (cur_58 0) rootStock 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_58_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_58 ep_58 bds_58 280 (dagTraceF fullMask rootStock 11 f_58) cur_58) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_58_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_58 ep_58 bds_58 280 (dagTraceF fullMask rootStock 11 f_58) cur_58) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_58_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_58 ep_58 bds_58 280 (dagTraceF fullMask rootStock 11 f_58) cur_58) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_58_3 : treeBlockF 96 128 (dagCheckNodeV4 fullMask g_58 ep_58 bds_58 280 (dagTraceF fullMask rootStock 11 f_58) cur_58) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_58_4 : treeBlockF 128 160 (dagCheckNodeV4 fullMask g_58 ep_58 bds_58 280 (dagTraceF fullMask rootStock 11 f_58) cur_58) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_58_5 : treeBlockF 160 192 (dagCheckNodeV4 fullMask g_58 ep_58 bds_58 280 (dagTraceF fullMask rootStock 11 f_58) cur_58) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_58_6 : treeBlockF 192 224 (dagCheckNodeV4 fullMask g_58 ep_58 bds_58 280 (dagTraceF fullMask rootStock 11 f_58) cur_58) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_58_7 : treeBlockF 224 256 (dagCheckNodeV4 fullMask g_58 ep_58 bds_58 280 (dagTraceF fullMask rootStock 11 f_58) cur_58) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_58_8 : treeBlockF 256 280 (dagCheckNodeV4 fullMask g_58 ep_58 bds_58 280 (dagTraceF fullMask rootStock 11 f_58) cur_58) = true := by decide +kernel
theorem nj_58_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_58 ep_58 bds_58 280 (dagTraceF fullMask rootStock 11 f_58) cur_58) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_58_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_58_1 h1 h2)
theorem nj_58_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_58 ep_58 bds_58 280 (dagTraceF fullMask rootStock 11 f_58) cur_58) i = true := block_join nj_58_1 (fun _ h1 h2 => treeBlockF_at nb_58_2 h1 h2)
theorem nj_58_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 fullMask g_58 ep_58 bds_58 280 (dagTraceF fullMask rootStock 11 f_58) cur_58) i = true := block_join nj_58_2 (fun _ h1 h2 => treeBlockF_at nb_58_3 h1 h2)
theorem nj_58_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 fullMask g_58 ep_58 bds_58 280 (dagTraceF fullMask rootStock 11 f_58) cur_58) i = true := block_join nj_58_3 (fun _ h1 h2 => treeBlockF_at nb_58_4 h1 h2)
theorem nj_58_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 fullMask g_58 ep_58 bds_58 280 (dagTraceF fullMask rootStock 11 f_58) cur_58) i = true := block_join nj_58_4 (fun _ h1 h2 => treeBlockF_at nb_58_5 h1 h2)
theorem nj_58_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 fullMask g_58 ep_58 bds_58 280 (dagTraceF fullMask rootStock 11 f_58) cur_58) i = true := block_join nj_58_5 (fun _ h1 h2 => treeBlockF_at nb_58_6 h1 h2)
theorem nj_58_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 fullMask g_58 ep_58 bds_58 280 (dagTraceF fullMask rootStock 11 f_58) cur_58) i = true := block_join nj_58_6 (fun _ h1 h2 => treeBlockF_at nb_58_7 h1 h2)
theorem nj_58_8 : ∀ i, 0 ≤ i → i < 280 → (dagCheckNodeV4 fullMask g_58 ep_58 bds_58 280 (dagTraceF fullMask rootStock 11 f_58) cur_58) i = true := block_join nj_58_7 (fun _ h1 h2 => treeBlockF_at nb_58_8 h1 h2)
theorem nc_58 : ∀ i, 0 ≤ i → i < 280 → (dagCheckNodeV4 fullMask g_58 ep_58 bds_58 280 (dagTraceF fullMask rootStock 11 f_58) cur_58) i = true := nj_58_8
theorem lb_58 : LowerBin fullMask rootStock g_58 12 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_58 kn_58 sub_58 gl_58 rc_58 nc_58

def wg : List Gate := [⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [6, 4]⟩, ⟨GateOp.or, [5, 3]⟩, ⟨GateOp.and, [5, 0]⟩, ⟨GateOp.and, [8, 2]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.and, [0, 7]⟩, ⟨GateOp.and, [1, 11]⟩, ⟨GateOp.and, [3, 4]⟩, ⟨GateOp.or, [12, 14]⟩, ⟨GateOp.or, [1, 11]⟩, ⟨GateOp.or, [15, 13]⟩, ⟨GateOp.and, [17, 16]⟩]
theorem wfits : Monotone2 ⟨wg, 18⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 18⟩ (List.ofFn x) = Nat.testBit (4276808424 * 2 ^ 32 + 4236830848) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4276808424 * 2 ^ 32 + 4236830848)) (13 - 1) := by
  rw [show canon fullMask (4276808424 * 2 ^ 32 + 4236830848) = g_58 by decide]
  exact lb_58

end PEqualNP.Outside.L_meta_93137

theorem PEqualNP.Outside.L_meta_93137 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4276808424 * 2 ^ 32 + 4236830848) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4276808424 * 2 ^ 32 + 4236830848) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_93137.table2_from_lowerBin (4276808424 * 2 ^ 32 + 4236830848) 13 PEqualNP.Outside.L_meta_93137.root_lb PEqualNP.Outside.L_meta_93137.wg 18 rfl PEqualNP.Outside.L_meta_93137.wfits PEqualNP.Outside.L_meta_93137.weval
