import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_93280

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

def m_0 : Nat := 0x2222222200000000
def s_0 : List Nat := [0x202020200000000, 0x22002200000000, 0x222200000000]
def g_0 : Nat := 0x2022200000000
def ep_0 : Nat := 0x220000000000002002000000000000202000000000000000000000000000000000000000000
theorem epk_0 : ep_0 = edgePack 0x2222222200000000 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0x2222222200000000 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_1 : Nat := 0xa0a0a0a00000000
def s_1 : List Nat := [0x202020200000000, 0xa000a00000000, 0xa0a00000000]
def g_1 : Nat := 0x2020a00000000
def ep_1 : Nat := 0x208000000000002000800000000000000000000000000020200000000000000000000000000
theorem epk_1 : ep_1 = edgePack 0xa0a0a0a00000000 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0xa0a0a0a00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0xaa00aa00000000
def s_2 : List Nat := [0x22002200000000, 0xa000a00000000, 0xaa00000000]
def g_2 : Nat := 0x2002a00000000
def ep_2 : Nat := 0x28000000000000000000000000000200080000000000020020000000000000000000000000
theorem epk_2 : ep_2 = edgePack 0xaa00aa00000000 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0xaa00aa00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_3 : Nat := 0xcc00cc00000000
def s_3 : List Nat := [0x44004400000000, 0xc000c00000000, 0xcc00000000]
def g_3 : Nat := 0x4004c00000000
def ep_3 : Nat := 0x48000000000000000000000000000400080000000000000000000000000004004000000000
theorem epk_3 : ep_3 = edgePack 0xcc00cc00000000 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0xcc00cc00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_4 : Nat := 0xf000f000000000
def s_4 : List Nat := [0x50005000000000, 0x30003000000000, 0xf000000000]
def g_4 : Nat := 0x10007000000000
def ep_4 : Nat := 0x60000000000000000000000000000000000000000000100020000000000010004000000000
theorem epk_4 : ep_4 = edgePack 0xf000f000000000 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xf000f000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_5 : Nat := 0xaaaa00000000
def s_5 : List Nat := [0x222200000000, 0xa0a00000000, 0xaa00000000]
def g_5 : Nat := 0x22a00000000
def ep_5 : Nat := 0x2800000000000002080000000000000220000000000000000000000000
theorem epk_5 : ep_5 = edgePack 0xaaaa00000000 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0xaaaa00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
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

def m_6 : Nat := 0xcccc00000000
def s_6 : List Nat := [0x444400000000, 0xc0c00000000, 0xcc00000000]
def g_6 : Nat := 0x44c00000000
def ep_6 : Nat := 0x4800000000000004080000000000000000000000000000044000000000
theorem epk_6 : ep_6 = edgePack 0xcccc00000000 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_6 : KnownBin bds_6 := by intro b hb; simp [bds_6] at hb
theorem sub_6 : ∀ b ∈ bds_6, 0xcccc00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_6] at hb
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

def m_7 : Nat := 0xf0f000000000
def s_7 : List Nat := [0x505000000000, 0x303000000000, 0xf000000000]
def g_7 : Nat := 0x107000000000
def ep_7 : Nat := 0x6000000000000000000000000000001020000000000000104000000000
theorem epk_7 : ep_7 = edgePack 0xf0f000000000 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_7 : KnownBin bds_7 := by intro b hb; simp [bds_7] at hb
theorem sub_7 : ∀ b ∈ bds_7, 0xf0f000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_7] at hb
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

def m_8 : Nat := 0xff0000000000
def s_8 : List Nat := [0x550000000000, 0x330000000000, 0xf0000000000]
def g_8 : Nat := 0x170000000000
def ep_8 : Nat := 0x6000000000000001200000000000000140000000000
theorem epk_8 : ep_8 = edgePack 0xff0000000000 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_8 : KnownBin bds_8 := by intro b hb; simp [bds_8] at hb
theorem sub_8 : ∀ b ∈ bds_8, 0xff0000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_8] at hb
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

def m_10 : Nat := 0xaaaaaaaa00000000
def s_10 : List Nat := [0x2222222200000000, 0xa0a0a0a00000000, 0xaa00aa00000000, 0xaaaa00000000]
def g_10 : Nat := 0x2022a00000000
def ep_10 : Nat := 0x228000000000002002800000000000202080000000000020220000000000000000000000000
theorem epk_10 : ep_10 = edgePack 0xaaaaaaaa00000000 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_1, s_1, 4, g_1), (m_2, s_2, 4, g_2), (m_5, s_5, 4, g_5)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_0
  · exact lb_1
  · exact lb_2
  · exact lb_5
theorem sub_10 : ∀ b ∈ bds_10, 0xaaaaaaaa00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_10_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0158025f32648f247823c0ed97223711ac6ce46703381944ca04cca4111088233d21d0cd886c03601a08d006803210ce4070001 0x1f0301c1407a746d082c9d0a420b1e838e81c6c0e35071a405380a94054678a1034f82a7a0d2e0696830e550621429301087075d0321c150808a85003a680c44061a164c03a4814340a1201d25b68206496920875340a94054602a2815103a7c99320e9714488089c1c4d641f030e8186c80326017050a8284c2822020f0107542801d340222010d092601d240a1a050901a680434020a28d001a680444020a220b028480f4e59a1038e554621d4e4ca1074f41a740d36069a834d03a5c4122482701128088c8042061f070f4f05c142a0a1304088183c0c1d2ca0074900888042424980749018680c240a920109008285a400a92011100828152406120305094601524061a0305060780c340c26011102c9c6a420b1f188c83a9c51420e9f104c83a5a152a0a93054942a48384e0225011185084203e061d030d82064142e0e1685078283a0e3f031d818de8466153f029d814de4266152f06958349dc2461c3f021d810dd70661c2f06158309ce0461c1f0a0d8505c1026000f 13 8191 5 31 10 1023 17 131071
def cc_10_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8208205194844804801790e4083004000000 0xf4d03a501d180e8a07440327039340c7c063d02a4ce5041a7319310a96d44a42a4af1210224b61041872b0310e16d20a4384a80218920058d01a880d3403a4ced042c9a064a0323019140c88163e8519015382a9b313e069d034d9e264052e029681125a082142934108707650321c151408c49002c680544029a038d00a68052489a0038d00a880524 12 4095 5 31 10 1023 17 131071
def cur_10 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_10_1 (Nat.sub p 32)) (cc_10_0 p) (Nat.blt p 32)
def f_10 : Nat → Nat × Nat := unpackForestF 0xa529a42906339741953e9419053377428b407642754e7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c423c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 6 10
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

def m_11 : Nat := 0x3333333300000000
def s_11 : List Nat := [0x1111111100000000, 0x303030300000000, 0x33003300000000, 0x333300000000]
def g_11 : Nat := 0x1113133300000000
def ep_11 : Nat := 0x220000000000002002000000000000202000000000000000000000000001110100000000000
theorem epk_11 : ep_11 = edgePack 0x3333333300000000 g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_11 : ∀ b ∈ bds_11, 0x3333333300000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_11 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 0 bds_11 (dagTraceF m_11 s_11 4 f_11) (cur_11 0) s_11 4 = true := by decide +kernel
theorem nc_11 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_11 g_11 ep_11 bds_11 0 (dagTraceF m_11 s_11 4 f_11) cur_11 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_11 : LowerBin m_11 s_11 g_11 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0xcccccccc00000000
def s_12 : List Nat := [0x4444444400000000, 0xc0c0c0c00000000, 0xcc00cc00000000, 0xcccc00000000]
def g_12 : Nat := 0x404044c00000000
def ep_12 : Nat := 0x48000000000000004800000000040404080000000000000000000000000404044000000000
theorem epk_12 : ep_12 = edgePack 0xcccccccc00000000 g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_12 : ∀ b ∈ bds_12, 0xcccccccc00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 4 f_12) (cur_12 0) s_12 4 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 4 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xf0f0f0f00000000
def s_13 : List Nat := [0x505050500000000, 0x303030300000000, 0xf000f00000000, 0xf0f00000000]
def g_13 : Nat := 0x507070f00000000
def ep_13 : Nat := 0x208000000000002000800000000000000000000000000020200000000000504040000000000
theorem epk_13 : ep_13 = edgePack 0xf0f0f0f00000000 g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_13 : ∀ b ∈ bds_13, 0xf0f0f0f00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_13 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 0 bds_13 (dagTraceF m_13 s_13 4 f_13) (cur_13 0) s_13 4 = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_13 g_13 ep_13 bds_13 0 (dagTraceF m_13 s_13 4 f_13) cur_13 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_13 : LowerBin m_13 s_13 g_13 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0xf0f0f0f000000000
def s_14 : List Nat := [0x5050505000000000, 0x3030303000000000, 0xf000f000000000, 0xf0f000000000]
def g_14 : Nat := 0x1010107000000000
def ep_14 : Nat := 0x60000000000000006000000000000000000000000010101020000000001010104000000000
theorem epk_14 : ep_14 = edgePack 0xf0f0f0f000000000 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_14 : ∀ b ∈ bds_14, 0xf0f0f0f000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 4 f_14) (cur_14 0) s_14 4 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 4 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xff00ff00000000
def s_15 : List Nat := [0x55005500000000, 0x33003300000000, 0xf000f00000000, 0xff00000000]
def g_15 : Nat := 0x17007f00000000
def ep_15 : Nat := 0x68000000000000000000000000000600080000000000120020000000000014004000000000
theorem epk_15 : ep_15 = edgePack 0xff00ff00000000 g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2), (m_3, s_3, 4, g_3), (m_4, s_4, 4, g_4), (m_9, s_9, 4, g_9)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_2
  · exact lb_3
  · exact lb_4
  · exact lb_9
theorem sub_15 : ∀ b ∈ bds_15, 0xff00ff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_15_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0258025f32e093249823c8ed97603b01d04e047003611a46ca44cca6013009424a025012048844021e8ce486c33220ce4070001 0x320018c01a80f93403a746d2a168c07420725409182c7c0e3d0aa53c5181a7c0d3d0697054a41a440d2106903a0f4387240350e18830b5104a141d180a83d001c601c40401205d002a601c40140a07d380e9ada4d0724a89141c82063d691ab25342a9259450aa0814f5826a044e0226810f8387204320218810c0385478260e0d08059529815400320018c0388080340b1805480386018140718014c00a4006400318035010268074e59a528d180e840e4a4d23078f81c7a913d0a9c904d42a620d2d449287128f08c0c3e061e830b838520c22061083080383410163126039009690074002a0014c038802834069803480386018240b18010c008400540029805100506815200610030401a600d200a18060900c9c6a4a2d23019081c7c523a211b038c82a9439460a9d0c4d83a5c152d0e2508118387410360a17050b4283c1c190a09050442820063f071dd08dc0c66053f0a9dc84dc0a660d2f0a95b849c1a46043f0e1dae0dc08660c2f0e159c09c1846141f0e0d8205c2826000f 13 8191 5 31 10 1023 17 131071
def cc_15_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc1f826ccc08891009c92024038832003 0x3d380e9a064e0326818f81c7206320318818c2a29a154984a2855040a7b31350696c0496909a1c49502287104087ad0350616a60941e800e300aa03e4902e9c074d9d2683926148a0e41031ecc8d40a9c054d029f054e40a6405310298054a9e24d284d0e24961143882043d601a85074702b104c0e20019000c6015407c9a038c00a600520 11 2047 5 31 10 1023 17 131071
def cur_15 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_15_1 (Nat.sub p 32)) (cc_15_0 p) (Nat.blt p 32)
def f_15 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 43 bds_15 (dagTraceF m_15 s_15 6 f_15) (cur_15 0) s_15 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_0 : treeBlockF 0 32 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 43 (dagTraceF m_15 s_15 6 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_1 : treeBlockF 32 43 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 43 (dagTraceF m_15 s_15 6 f_15) cur_15) = true := by decide +kernel
theorem nj_15_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 43 (dagTraceF m_15 s_15 6 f_15) cur_15) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_15_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_15_1 h1 h2)
theorem nc_15 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 43 (dagTraceF m_15 s_15 6 f_15) cur_15) i = true := nj_15_1
theorem lb_15 : LowerBin m_15 s_15 g_15 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xff00ff0000000000
def s_16 : List Nat := [0x5500550000000000, 0x3300330000000000, 0xf000f0000000000, 0xff0000000000]
def g_16 : Nat := 0x1500170000000000
def ep_16 : Nat := 0x200000000000000000000000000040006000000000010001200000000001500140000000000
theorem epk_16 : ep_16 = edgePack 0xff00ff0000000000 g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 4, g_8)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_8
theorem sub_16 : ∀ b ∈ bds_16, 0xff00ff0000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 4 f_16) (cur_16 0) s_16 4 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 4 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xffff00000000
def s_17 : List Nat := [0x555500000000, 0x333300000000, 0xf0f00000000, 0xff00000000]
def g_17 : Nat := 0x177f00000000
def ep_17 : Nat := 0x6800000000000006080000000000001220000000000000144000000000
theorem epk_17 : ep_17 = edgePack 0xffff00000000 g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5), (m_6, s_6, 4, g_6), (m_7, s_7, 4, g_7), (m_8, s_8, 4, g_8)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_5
  · exact lb_6
  · exact lb_7
  · exact lb_8
theorem sub_17 : ∀ b ∈ bds_17, 0xffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_17_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0258025f32e093249823c8ed97603b01d04e047003611a46ca44cca6013009424a025012048844021e8ce486c33220ce4070001 0x320018c01a80f93403a746d2a168c07420725409182c7c0e3d0aa53c5181a7c0d3d0697054a41a440d2106903a0f4387240350e18830b5104a141d180a83d001c601c40401205d002a601c40140a07d380e9ada4d0724a89141c82063d691ab25342a9259450aa0814f5826a044e0226810f8387204320218810c0385478260e0d08059529815400320018c0388080340b1805480386018140718014c00a4006400318035010268074e59a528d180e840e4a4d23078f81c7a913d0a9c904d42a620d2d449287128f08c0c3e061e830b838520c22061083080383410163126039009690074002a0014c038802834069803480386018240b18010c008400540029805100506815200610030401a600d200a18060900c9c6a4a2d23019081c7c523a211b038c82a9439460a9d0c4d83a5c152d0e2508118387410360a17050b4283c1c190a09050442820063f071dd08dc0c66053f0a9dc84dc0a660d2f0a95b849c1a46043f0e1dae0dc08660c2f0e159c09c1846141f0e0d8205c2826000f 13 8191 5 31 10 1023 17 131071
def cc_17_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc1f826ccc08891009c92024038832003 0x3d380e9a064e0326818f81c7206320318818c2a29a154984a2855040a7b31350696c0496909a1c49502287104087ad0350616a60941e800e300aa03e4902e9c074d9d2683926148a0e41031ecc8d40a9c054d029f054e40a6405310298054a9e24d284d0e24961143882043d601a85074702b104c0e20019000c6015407c9a038c00a600520 11 2047 5 31 10 1023 17 131071
def cur_17 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_17_1 (Nat.sub p 32)) (cc_17_0 p) (Nat.blt p 32)
def f_17 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 43 bds_17 (dagTraceF m_17 s_17 6 f_17) (cur_17 0) s_17 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_0 : treeBlockF 0 32 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 43 (dagTraceF m_17 s_17 6 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_1 : treeBlockF 32 43 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 43 (dagTraceF m_17 s_17 6 f_17) cur_17) = true := by decide +kernel
theorem nj_17_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 43 (dagTraceF m_17 s_17 6 f_17) cur_17) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_17_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_17_1 h1 h2)
theorem nc_17 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 43 (dagTraceF m_17 s_17 6 f_17) cur_17) i = true := nj_17_1
theorem lb_17 : LowerBin m_17 s_17 g_17 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xffff000000000000
def s_18 : List Nat := [0x5555000000000000, 0x3333000000000000, 0xf0f000000000000, 0xff000000000000]
def g_18 : Nat := 0x1517000000000000
def ep_18 : Nat := 0x2000000000000040600000000000010120000000000001514000000000000
theorem epk_18 : ep_18 = edgePack 0xffff000000000000 g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 4, g_9)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_9
theorem sub_18 : ∀ b ∈ bds_18, 0xffff000000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_18 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 0 bds_18 (dagTraceF m_18 s_18 4 f_18) (cur_18 0) s_18 4 = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_18 g_18 ep_18 bds_18 0 (dagTraceF m_18 s_18 4 f_18) cur_18 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_18 : LowerBin m_18 s_18 g_18 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xffffffff00000000
def s_19 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_19 : Nat := 0x1517177f00000000
def ep_19 : Nat := 0x268000000000002006800000000040606080000000010121220000000001514144000000000
theorem epk_19 : ep_19 = edgePack 0xffffffff00000000 g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 7, g_10), (m_15, s_15, 7, g_15), (m_17, s_17, 7, g_17), (m_13, s_13, 5, g_13), (m_14, s_14, 5, g_14), (m_11, s_11, 5, g_11), (m_16, s_16, 5, g_16), (m_12, s_12, 5, g_12), (m_18, s_18, 5, g_18), (m_0, s_0, 4, g_0), (m_1, s_1, 4, g_1), (m_9, s_9, 4, g_9), (m_3, s_3, 4, g_3), (m_4, s_4, 4, g_4), (m_6, s_6, 4, g_6), (m_7, s_7, 4, g_7), (m_8, s_8, 4, g_8), (m_2, s_2, 4, g_2), (m_5, s_5, 4, g_5)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_10
  · exact lb_15
  · exact lb_17
  · exact lb_13
  · exact lb_14
  · exact lb_11
  · exact lb_16
  · exact lb_12
  · exact lb_18
  · exact lb_0
  · exact lb_1
  · exact lb_9
  · exact lb_3
  · exact lb_4
  · exact lb_6
  · exact lb_7
  · exact lb_8
  · exact lb_2
  · exact lb_5
theorem sub_19 : ∀ b ∈ bds_19, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_19_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xba01dac4ad6016904b146d8212af25324b938b442b5f45ac8e36244312018606c2025d872ea056e0ea6225300298014c00a3065003230a0f05064281fe48535801500001 0x6c5000294001814002db004b68002d9000b6007cd6000b5000e9b00da600789500096401a5600293001a48000864022160018300220800181401a90004a3001a50008840070d6007b5000ed300db4800ed1004b4006c9500da4800e9100293001a4800183002208006b4001a9000ca3000605003b5c012d6003b54032d4005b48032d0003a5c0369401924400a5400694000a4c006920006140088400060c00882000605000c6e0ad1a8284660031880cc5e09d168244560331482336a088d982135a080d5806b4e01ad3406a6a00699801a5e01a94801a4e00693401a4c00692401a4500a90801a4100a90001a3e0068e406a320068c406a300225a80296600a5780895200a5380294d00a53001949006514019420065040194000a4f8029390224c8029310224c00292d0064a801926006494019240021b80686a074198008620681780685a060158068520361380684d0121300d83e00e0e80683900e0e00683201a0c4068300060b80282d0060780181d02ad6803b5600ed3807b4202a9680aa5600e91803a4500e8f80da3d02a568019560064f8029320064a40192102a1680285600a0f80183200a0a402821002d3c0ab4b02ad1c00b4300293c03a4b00e91c00a4300e8fc03a3b00e8dc03a3300253c0494b01a5280694702a5180094301a4fc0493b01a4dc0493300e4bc0392e01a4b40084f00a12c0a84a00a11c0284600210c0283f00a0ec0283700a0cc0282f00a0b80182b00609c018230060880281f00a06c0181700a04c00b4f02ad2c0ab47002d0c00a4f00e92c03a4700290c03a3f00e8ec03a3700e8cc0094f00652c0a94a00651c0194600250c0193f0064ec019370064cc0192f0064b80192b00649c0192300a4880084f01212c0884a02211c0a84600210c0883f0120ec088370120cc0382f00e0b80882d00607c0181b00605c0181300317c0ac5b02b15c00c53002d7c00b5e00ed6c0ab5a00ed5c03b56002d4c00b5200ed3c03b4e00ed2c05b4a00ed1c03b4600ed0c07b4200297c03a5b02a96803a5700e95800a5300e93c03a4b05892803a4700e91803a4300e8fc03a3e00e8f40095f00656c0a95a00655c0195600254c0194f00652c0194700650c0193f0064f80193d0064ec019390064dc019350064cc029320064c4029300064bc0192e0064ac0192900649c0192300e488019210544800085f00a16c0a85a00a15c0285600214c0284f00a12c0284700a10c0283f00a0f80283d0060ec018390060dc018350060cc018320060c40183000a0bc0282e00a0ac0282900609c0282300e088028210500800181f00606c0181700604c0086c0341900785c0161500784c01212009844012100110540201100583400314000b50040db004b600069b006a6000a5b00896003c1b004868016190048600021700c05401e13005844012d7004c5002097004a500065700695000a1700885001317800c5d016d7407b59016d5407b51002d340d349030d1400b4100297404a5900295400a5100293404a4901291400a410025740195900255400951002534019490065140094100217402859002154008510021340284900a1140084102097004a500065700695000a170088500128e000a3401a4e0009340220e000834028d3c0934b01cd1c0634300293c04a4b01291c04a430128fc04a3b0128dc04a3300253c0194b00651c019430064fc0193b0064dc019330064bc0192b00649c0192300213c0284b00a11c0284300a0fc0283b00a0dc0283300a0bc0282b00a09c0182300607c0181b00605c01813002d3c07b4b01ed1c00b4300293c04a4b01291c00a430128fc04a3b0128dc04a3300253c0194b00651c009430064fc0193b0064dc019330064bc0192b00649c0192300213c0284b00a11c0084300a0fc0283b00a0dc0283300a0bc0282b00a09c0182300607c0181b00605c01813002d3c05b4b016d1c00b4300293c04a4b01291c00a430128fc04a3b0128dc04a3300253c0194b00651c009430064fc0193b0064dc019330064bc0192b00649c0192300213c0284b00a11c0084300a0fc0283b00a0dc0283300a0bc0282b00a09c0182300607c0181b00605c0181300317c1245b03915c00c53002d7c04b5b012d5c00b53012d3c04b4b012d1c04b4300297c01a5b00695c00a5300693c01a4b00691c01a430068fc01a3b0068dc01a3300257c0295b00a55c0095300a53c0294b00a51c0294300a4fc0293b00a4dc019330064bc0192b00649c0192300217c0085e0121740085c01216c0485a01215c0b0560121540505400214c0085201213c0784e0121340404c01212c0484a01211c058460121140304401210c048420120fc0483e0120f40182f0060b80482d00a07c0281e01207400c5f62516d7e45700314c00b5f5e8d6d6f357002d4d6734f578d2d473474c0d0c00a5f00696d2525a00695c01a5600294c01a4f00693801a4b00691c01a4346c90801a3f0068f801a3b0068dc01a334448c80095f00a56d0415a00a55c0295600254c0294f00a5380294b00a51c029433c85080293f00a4f80293b00a4dc029333804c80192f00a4b40192b0064a801927006498019250064900085f0021780685b350168cf057224158008530021488004f1c01380684b1bc12862047178118068431341083d03f0b40f80683b0b00e81703704c0d8068330080c80182f0060b80282d00607c0181e00607400b4ffb8d2fd5347002d0c00a4ff4092fb724700290fa923fe548ef7f237d4c8cc0094fd0452c0194700250c0193fccc4ec01937bac4cc0192fb6c4ac01927a3848c0084f9c812c0284700210c0283f96c0ec0283780c0cc0282f7a80ac0282763408c0281f00606c0181700404c0001f 17 131071 7 127 11 2047 22 4194303
def cc_19_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc30d9dcb9d8099099881920d920092008a108a0088838801878187017d937d01721648d324491e8b1e011e001a08148b1401140010080d0608890586008a0001 0x100d7025a83f344194b8129601d2a04a50194981691014a806940030a0221006e354c4661b8b52d15805b70db6a946cc02d8865af0db5a926ac32d4835a706b4d0d4d4069980d2f06a520349c06924252101a410d480068f80d1e81a3c03472068d4151901a3105460225a814b30295e112a40653814a48494205282225000c9f0193d03278064e4149a8193203262064c014968192a0324c064940c920086e0d0d51419804314105e0d0b4f815834290684a0d0921a1206c23048420d082121006c1b0683507068060b814168181e0303accd5025a43c3440f4b8169503d2604a481348812900252c04b68686c8c8d11d13604a680b4c8129803d2605a44032d81a580143608860098bc03175c1aeb43556e4bc12974052704a490148402904251d05a36032b206544142c82851224b81a540442804a30094a0128f1aa2d34456666b4c8d5825a704b4d094b4bc959892704a4d0f47c128e4251904a3109460065240ca082849050821e940262f00c5d0b6ba1ed642daa87b51014ba12964052a80a510949202904251d2f236032ba065640caa81951050ba0a164142a82851018beed16dca2b80c53016be12d6c25ad04b576c6ac02d4c25a784b4b0969412d1d81a304b43014be02978252d84a5a094aeb8958052980a520949e1e938252584a4a0948e16918252184a420947e128f8251e8095f032b60655c04a98194f032960651c0ca18193f03276064e40c9b8193303262064bc0c968192b032520649c0c9281923032420217c142d82857010a60a13c14258284705086060fc141d828390506e0a0cc14188182f0305a060ac0c14828270504a0608c0c108181f030360605c0c0980c5f158b62b15c062980b5f076b60ed5c05a983b4f076960ed1c1da180a5f034b61a9680d2b81a56014a60693c0d2581a4703486068fc0d1f01a3b0346e068cc1d190095f052b62256814ab82956012a60a53c14a582947052860a4fc149f0193b0526e0a4cc1c990192f032560649c0c918085f010bc0e16c1c2d03857150ac0214c04290384f0f09c0e12c1c25038470b08c0e10c1c21038370706c0e0d40c178182e0705a0a07c140f0381d034781a8c0149e0893003248021b0f8320483c01070020d0041801924548d8331800d3602a60052d8065800c922906c0d470068d0449c0293403248701702c2a0483c0d070360d02c18019244cad0035800d2e02a50052b8065400c922505c0d460224c00c920484c0d0701a0c005b006a60112c0064901c3406860010b878150241e06a3811270064902426068380d0601ad4065a006a50112a0064901c2c068503609864110241e00a5c 16 65535 7 127 11 2047 19 524287
def cc_19_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xab63a708a700a583a4829d8e9d01998788a2888088808880858682866ea85aa846a822491e081989140b0e8b0e800d030b830709068106800680020902000004 0xc5f018bc1716c4e2d05c570b8ac0314c062900b5f0b6b626d682dab85b56016a616d3c2da705b4d014be2696c4d2b80a530b49e0e9342d2584a490b48e0e9142d2184a410b47f848f42d1d85a370b46a168cc04af8195b132b40655c0cab009530329e065380ca68194b032920651c0ca281943052840650414a00193f0327c064ec0c9c8193703266164c80c98e01300325e064ac0c9381923010be0a16c4c2d02857050ac0214c14278284e0509a0612c0c24818470308a0610c0c2101841030800a0fc141f0283b05072060dc141985832050637c0c014178282b0504e0a08c0c0f8181b0302e0604c043658064090980e110241e0683815068120c2982a5c044070680314005285b46c0f8c0069b035300296c112c1681b01c34038640d0c002172b82a0483c070680e97026285335c0f6a00657034a80285c110a01b178062e80b5d0f6b202d5405a880b4d0f6921ed1405a083a5d094b20e954252880a4db04935c91405208095d032b20255404a88094d032920651404a08085d050b20215404288084d050920a1140420d335c0f6a00657034a80285c110a01e93005220692801248220a0041200b4f0f6961ed1c3da1d524fa84974891e892187a3f0f4761e8dc3d198094f032960651c0ca18193f03276064dc0c998192f032560649c0c918084f050960a11c14218283f050760a0dc0c198282f050560a09c14118181f030360605c0c0980b4f0f6961ed1c05a180a4f094961291c052184a3f09476128dc25198094f032960651c04a18193f03276064dc0c998192f032560649c0c918084f050960a11c04218283f050760a0dc0c198282f050560a09c14118181f030360605c0c0980b4f0f6961ed1c05a180a4f074960e91c052183a3f074760e8dc1d198094f032960651c04a18193f03276064dc0c998192f032560649c0c918084f050960a11c04218283f050760a0dc0c198282f050560a09c14118181f030360605c0c0980c5f0f8b61f15c062980b5fba6b764d5c05a987b4f0f6961ed1c3da180a5f034b60695c052981a4f034960691c0d2181a3f03476068dc0d198095f052b60a55c04a98294f052960a51c0ca18293f052760a4dc14998192f032560649c0c918085f010bc1a174042e0685b0d0b41a15eb02b06855a00a80214c04290684f0f09c1a134341f8483e0d07b3c0f0341d8383a0d06e0e0d8341ace0340d066120c80c178182e0d05a0a07c140f0681d0d4c0225800c92068680d0c002172382a03834196801a94044a8019240d0b01a14220263f04407068069b035300296c112c006490043600868070c802180042e46054034b81a94014ae0895003248941702c2c038540d0a1081302c2204c500d2a022140062806950110a120db025b047354014d8029a01d3200a60014b918950251844354096910cd103d2e422540749812921292204a4009680128c034a008840 16 65535 7 127 11 2047 19 524287
def cc_19_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x80803e441dc2cee0074c4ba405c51ae2807081b8205c002df816f80b564d58a687c94105a060503007d883d431d824e1166d8634451a004cd065d921c258b4582d5a002d 0x3e2f00c5dfe6bc1ed7405a707b490168402d07f12ef62550747a0e8d40cac81951050b20a1443e2f00c5d016ba1ad6405aa80b510f69202d041d2e84a59074aa129443d1ef5235032ba065640caa81951050ba0a164142a82851e66a812d201da207a5cf64a81e93025240aa44094801ad203e3476464f26d80eda01db207b60e4488128e01d1a0196c0d2c00a1b044305c35c0d2a022140252804a3c094601e943ba2d764560f6b5d4d5ba1a707b4de64b5c89583d2707a4d0f47c128e43d1904a3109460065240ca082849050820317c3e2d87c5a0f8aff5158062980b5f016bc1ed6c3dad07b57f86ac02d4c05a906b4f0d69c1ad34052ffa25bf04ae0294c3d2787a4d0f4961e91f892287a430f47e0e8f43d1d84a390f46e0e8d43d1984a31012be0656c0cab809530329e0652c0ca48194703286065040c9f8193d03276064e40c9b8193503266064c40c978192b0324e0648c042f8285b050ae0214c0c278284b050920a11c1421828410307e060f40c1d818390506e0a0d40c19818310505e0a0ac1413828230303e0606c0c0b81813018be1716c2e2b80c53016be26d6c4dab80b530b69e16d2c2da385b43014be0696c352d01a57034ac0294c0d2781a4e034960691c0d2185a420347e068ec0d1b81a33012be0a56c44ad02957052ac0254c14a78294e032960a51c14a1859420527e0a4ec149b829330325e064ac0c9381923010be021782c2d8585a0b0ae261580429808520b08e161182c228583f0907c160ec1c1d058370706c160cc24190182f0305c160b4140f8281e0b03a0693035200294c11280064900436650640f0980212004220084003249b4db06db001a6c054c00a5b00cb001924d80d81a90044a0019240f0b81a120342000c600d4c0225800c92058680d0c002173202a0784c0d4900691044a402944032480e13024240c84407081000f01c1a06a4811290064903c2e068480d0801b1406da006a50112a0064902c2c068500f098fc0f0c81a00b5c0d8a002d400c0a00c6c0f8d003190063065458018a016db065b064354012c81a56014a006930010c8221600c200883003028035bb72b56b56601ac5a91ab4a3306c5e0d8bba0d746daca43551b6a39cd3731a286a6a034cc069780d2e81a5c034b206954152901a51054a0069380d2486a42034821a9000d1f06a32112d40a59814af0295d052b8065640caa81952032a20654014a702949112840a50444a00293e112640a4b40c95019260324a0649004370686ac60cc02188642f0685d0f0b8321382c25068490b0901a1083420868407c07c1a0e8c01b068320305c0a0b40c0f0181d138b4171584dad09b560b69c32d34252484a410b46c168d44cad019560329c0a5080c9c81931130b40a158142701842050720a0c405a785b4b0b68e02d0c052789a4b1348e0290c2d1f85a3b0b46e168cc04a78694b0d2941a51c4ca3009430b27e164f8349e8692f0d2561a49c34918084f0509626128142382846010860a0fc141f0183b0306e060cc0c190282f050560a09c14118281f050360605c140980b4f0b69616d1c05a180a4f134962691c052185a3f0b476168dc2d198094f03296265280ca38194601286064fc0c9f0193b0326e064cc14990192f032560649c0c918084f0f0962212844238984601086160fc2c1f0883d1105e1e0ac4413878230303e0606c0c0b81813 17 131071 7 127 11 2047 19 524287
def cc_19_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x8d018c818c01848f848080887f037f007e817e807e01778d77017485748074807401718571806f846a0b40d33c88370b32892d0b2d002b832a032589004b0000 0x4a4803b5c04c5005c6c07c6004b6803b649f3549e26c04a689d26404a6000a5c9c254069280192408828028249745406b5404b44952549224003a34009340083406c500695008850973409534003c6c9a46803c649946000c5c9845407b6805b649635404a6803a6494254912308f23403b5c9235004a588e2548c2448f24003b5004a508e234029500185004c508c234069500885005c6c07c6003b6c04b60913449026c04a688d26404a6000a5c8b25400c5f06c5e00c5dce35f05b5dcc35b07b59c935705b55c235307b5100b4f00b4d00b4b00b47ba34500b43b925f03a5db725b04a59b425703a55ad25304a5100a4f00a4d00a4b00a47a524500a43a023f9b23b932378a2330095f0095d0195b01959009570095500953009510094f0094b019490094700943009410193f0193b01937019330192f0192b01927019230085f0085d0185b01859008570085500853008510084f0084b028490084700843008410283f0283b02837028330282f0282b02827028230181f0181b018170081306a60089600192406868068600085c830540584401a6c06a600296c08960019240086c0086805864008600085c820540cb4006a5008950019240685806850058444403c1b03401a5c06a500295c08950019242505c0385803854048504303c0383406c50069500885000c5006950088508446c07c608345400b6c00b6805b6400b6000b5c823540cd6a8856600c6e0cc6a8746600c6206c5e06c5d0cb5d863550cb4d0db49853450cb4106a6a01a6601a5e01a5906a5201a5106a5001a4e01a4d01a4c01a4901a4502a4201a4102a4001a3e06a320896a029660195e029590795202951089500194e0194d0194c01949029450194201941019400293e089320292d0192a0192601925019240086e0686a81066008620685a06859068580c8560685206851068500c84606845058444103e0683a1a036068320182e0282d0181e0181d 16 65535 7 127 11 2047 20 1048575
def cc_19_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xf00ec2ec0e82b79aa6a81a04a009c288a8618608038007e178360c6006006005e15a25a05622592402212011e100f000 0x285cbc0500195cbc15007c5e06c5907c5206c5106c5000b5e00b5dc134e07b49bf34207b41be25d98255a423d962350195e01959bd15201951069500285e02859bb052028510885004c6c06c5800c50b826803a64ab254b2244b836c04b6003a644625403a5cb325004d6c1f46cb636cb536003a5cb12500196c029600286c018608f234b3350b225caf2348f24004a58af254aa24404b68b1364a935403a6c00a5c06a54b024cae24406928009240882800824aa2340285ca70500195ca715004c5e06c5904c5206c5104c50ac35d9835500a5e00a5dab24e04a49a924204a419f23a942360195e01959a815201951069500285e02859a6052028510885004b4803a5c03c5007c6805c64a4454a336c03b68a236403b6000b5ca135403a6c04a6006938019340883802834 12 4095 5 31 11 2047 20 1048575
def cc_19_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xfe15fc03d057981f301d02f9817300e503c0167e0ca0b8b13002ddc4964b260c4a0484210801f042a285400a01110622004008683011802000400001 0x6a4801a4408948029440785c058540384c06848df0440384006a3801a3408938029340484c038440483c06838dd0340483003844db56800d60d8340da05c0385803854068500784c058440483c038340483cd7034d7344d84540483c06838d60340483000c5f00c5b00c5700c5300b5f00b5b00b5700b53de34fdc34bd9347d534300a5f00a5b00a5700a5301a4f01a4b01a4701a4301a3f01a3b01a3701a330095f0095b00957009530294f0294b02947029430293f0293b02937029330192f0192b01927009230085700856068550684f0784e0684b0584a068470584606843068420683f0483e0683b0383a068370383606833048320182f0182e0682d0281f0281e0681d06a5800a540895800954019240085c0685800854008508404c0584406d6006a60089600192406868068600085c8304c6404406a5800a540895800954019240085c0485800854008504803c0383406d6006a60089600192406868068600085c4703c1e03406d6e00d6dd346d0cc696b4650cc6100c5dd2455d136d0db69283650db6100b5dd035500a6d02a6a01a6902a6800a6600a6500a6400a6100a5a01a5906a5800a5600a5101a4e06a4201a3e06a320096d0196a0196901968009660096500964009610095a029590895800956009510294e089420293e089320292d0192a0192601925019240086e0086d0086c0085e0085a06859068580085200851008508104e0684a63046068424503e0683a1d036068320182e0282d0181e0181d07c6c06c5800c50cd36805b64c1354c8344cd46c07c6005b648235405b5cc735007d6c6546c05b5cc6350cb26cca2600196c029600286c018608f234c835cc7250c42348f24007b58c4354c034407c68c6464bf45405b6c00b5c06b54c5238c323406938009340883800834c0234 15 32767 7 127 11 2047 20 1048575
def cc_19_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xc71fc583c580bf8cb319b300b104b002af02ae02ac839b2371d36d886d016c816b82650d559f540354004e0c419941803f843e823d823c823b0329a300530000 0xa5600d2a81e9380d4840fa3e03519002568012ac0294e014a68364f8112640692d0349501a4981124a119240042e81a1540d09a0584a02c2301a114130880282d004128060740b0340181600c0a8060500f6a0f61547a8a23f0529ec28c0293e014990064b8032440683d0341a81a0b40d04a0681d0340a81a969fa4ac07a4e035210068f80347a0895a7a0ab00a5380529a0493e0249901a4b40d2540692604492bec4900d09a068450341e81a0d40505a0282500c0e806054098a007b507c82e0260d0032a80b944015200065000f48004930025283d8551ea28807c5e0062e80ad64016a207b49005a0812964094a200a4d7c122806575ee2b40195600caa8065500129a0094a004a3006514032880193e03c990064b9e82440885d0442a8021341108a0883d02c1d0160d81106a0983400c0f00a074018be07c5b0662b80314c016bf0335b7f9ab802d4c0f69e0cb4b065a381ed0c014be01a5b7f12d00695c034ac00a5300d278069380349601a4700d2181e9080347e01a3e00d1d8068dc03466fa232004af81e56c112b408957798ab00254c0529e0294e014a68224fc1b27c0793b0449b81e4cc112640192f044968064ac032540192700c9300649403248019230042f81a16c110ae0085303c278221340d0960584a044238161181108a5f04400c218220fc0d07608837034198060bc0305c0282d00c0f8060740d0360581a00c0b8060580302a0181400c098069300d4800795c03ca6012500032480a83400c0a00e170032b803a5c738223c0db0096c001a6c035303bc5b0092c0e6154064a6006491dc0d8068600541a006050014ac01a550752701a9080947c04a32004ad0025581929c089420149f00a4f40d25a0692a03493022494232480085d0342a81a0f407074038360341a82a0d00505a0082500c0e80e0680302c0181500c0a012941c82a8e3144750a53905180327c019320149700a4880d07a068350341681a0940d03a068150352d3ac9580349c01a4d0251f0128c8112b4e215603ca701e5080527c0293d0349681a4a80d24c089257489201a1340d08a0683d0341a80a0b40504a0181d00c0a813140094a0e705c054120065501728801a40014a001e8c00928007b50720aa38c510098bc00c5d03dac81ed440169ae63450152c8029440949200a4100caeb94568032ac0195500caa002534012940094600ca28065100327ce213200c97012488110ba08855004268221141105a0382a01c13022094150480181e0140e80317de28b6ed45700629802d7c096b60db57005a9836d3c096960db47025a180297c034b6ec25a00d2b806958014a601a4f00d2700692c0348e01a43741210068fc0347c01a3b00d1b8068cc094640095f024ad822568112aee1156004a982253c1929c0494b044a381250c112840293f0149f00a4f40325e0892d00c958064a80324e0192600c92806490032460085f0342d82215c010a60884f0342582211c0d0860483f0441e81a0ec070740883701c1b0220d4280680183300c178060b80505a0181f00c0e81a06c070340181700c0b0060540302801813 16 65535 7 127 11 2047 21 2097151
def cc_19_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xf584f482e323b9d3b588b501b481b382ad0dad00ab04aa0298a36f536f006a896a80660965025e8d5d035c815b035689471f379f0cd60888080107810682000d 0x131400f6a11f05c04c1a00a5501d28806c5e0062e806d64016a207b49005a0812964094a200a4d8f12280a5763a2b402956014aa80a5500129a0094a004a300a514052880293e03c9900a4b9d62440685d0342a8021340d08a0683d02c1d0160d80d06a0983400c0f006074018be07c5b0762b80314c016bf2435b901ab802d4c0f69e0eb4b075a381ed0c014be06a5b0352d01a95e384ac00a5300d278069380349a06a3f07d1f01a8ec0d46e06a330351900257c052b70615a014ab80a558012a60294f014a700a52c0528e0294303ca100a4fc0527c0293b0149b80a4cdd02640292f0149680a4ac0d254029270149300a49405248029230042f81a16c0d0ae008530342781a1340d0960584a034238161180d08a600440142181a0fc0d076068370341980a0bc0505a0682b02c1500a09c0504c028250141200a08c0303e0181e00c0e81e9700f49804a40014a6022500052480a8340141200e170052b803a5c8a8a2464db0096c11826c025304509501d4980296c044b000a4922e0d8068600541a00a090098a004a508a82e02a090052a80f9440262f0031740f6b207b51005a6c50d14034b200a5102524802904052bb1315a014ab00a554052a80094d004a50025180528a029440149f3f44c80525c049220342e81a1540109a068450341680e0a80704c06825054120060780303a00c5f8d22dc5915c018a600b5f025ad83ed5c016a60fb4f025a583ed1c0968600a5f0252d81a9680d4af122560052981a93c1d49c04a4b0352381290c0d48401a3f00d1f0068f4012be0295b828ad00a55c052ac00953014a780a5380529602947014a1be85080527e0293e0149d80a4dc05266049320149780a4b4052560692a0149380a4980524a029240149180217c0d0b6068570042981a13c0d09606847034218120fc0d07a0683b01c1d01a0dc0706c068350a81a00a0cc0505e0282d0341580e0a80504e028260141280a090050460181f00c0f0060740d49001a44044a404a5100324809854034244401100102806a3800d1a0224e025268019240542201a0e21c0680081402c2a00e0d218ad000d60851a00069700d4a01295c044a8006490070b00385402c2200e0d001028019248481a002050030290934401490006052148a801a3c035180124f009260019240341c4200d00102800a5a0052b0069380349a0fa3e03519002558052aa0794e03ca10364f8112640692d0349501a4981124a129240042e81a1540d09a0584a02c2301a114130880282d02c1500a0980504a0282400c0e802054014b400a560752701a9080347c01a3d004ab00a5541929c089420249f0124c80d25a0692a03493022494252480085d0342a81a0f407074038360341a82a0d00505a0382a0141300a094050480181d0040a80317c018b600c5700629802d7c016b600b57005a9c3cd3e1a6970b347839a180297c014b600a5a0052b802958014a601a4f00d2700692c0348e01a43831210068fc0347c01a3b00d1b8068ce0a46400957004ab00a5541129e0c94e044a582251c11286089420449f8364f81127608937044998224c80325e0892d00c958064a80324e0192600c92806490012460085f0042f002174010b6008570442a80214c010a40884f034258221281108e09846034218220fc0d0760883a0441b82a0d80d0660182f00c1700a0b40303e0181d0040d8020680102e008160040a8020500102601a3c03518012530092780493000c92026150030280584c00cae016d71f20890246c03e300069b00d4c10116c03cb03e05501b278019248003601a1801308801814 16 65535 7 127 11 2047 21 2097151
def cc_19_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xa707a700a6819f8e9d84990999009900988198018d958d808d017530504a50004b894b80470946023f8d3e033d813c0337890cd60888080107810682000d0000 0x1a44014a20064927a0b88e054004262301127a4693e34400d3601a980034a80296c044b000a550032493c06c034342341900d0c00085c4582a006490090780282c00c0e4e91500347802a300149e0064c0032480483c0141600607005028018149992523891a7047d37232940a50065180327d3613200c9700a48a12094028460141f4d40c80505c018220140e8060680302c0181500c0a4ccd101969a0cb4a065a3036d166868800a5e9912d234958014a403a4e02d250169180748404a3e01d1d00e8d8094652715a00cab0065380f2840193e024990064b80325a0192900c9280a48803242029208402d00a1580509c078420141f0120c80505c0282d00c14806094030440182100c1000a074030340181600c0a806050198ba0cc5a0662b0371567e8a800b6e065b54ecd98016c40cb5e065ae836d381969b2626a00d330069780f4a401a4e025210068f80347a01a3c00d1c8068d40946401a310351841c5a8052cc0295e03ca900a538092840293e0149e80a4f005272029350249900a4c4112600292d00c950064980324a01924004373541a9140cc0086203c2f0161680b0ac078520242700e1280708c048420241f0320f4090780c83a0341c81a0e01906d390359881a0120c80d0620483000c1700a0b40303c0181d035240469101129002944014920261500d0912f0440041201a8e023468089380149a00a49015088068389681a0020900b0a80383495ab40035825268011a5c0352800a570112a00292401c2c00e1500b088038340041200a49250068008240140a4a0d10030400281494a2a0128f0094600293c0449800a4900d071270340041200317c018b600c5700629802d7c016b600b57005a9cb8d3e586972a347931a180295c014ac01a550352783a9380d49606a470352181a9080d47e0fa3e0351d81a8dc0d46606a32004af80256c012b400957004ab00254c0529e0294e014a580a51c05286fe1420149f80a4f8052760293701499bb04c80525e0292d0149581a4a80524e029260149280a490012460085f0042f002174010b6008570342a80214c010a40684f0342581a1280d08e098460342181a0fc0d0760683a0341b82a0d80d0660282f014168020ac010540082700413002094010480082300c0f8060780303a04a4c0251e0128c0052780893001492026150050480584c014ae016d723e2892346c03e304889b00d4c11e25407d1e00a5b0112c0029249083601a1801308802824 16 65535 7 127 11 2047 21 2097151
def cc_19_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x93cf8b118983820f7e087d81778c738873016d0c680a6585608a5d865a86598259805901590058814c984c0148081d561d001b83198417841682168014840029 0x1b8d5654660662f0371741b8aa0cc52005b7036daac86cc00b62b19ab036d541969c0cb4d96135006998034bc0ea5200d270129080347a0da3a00d1c81a8e00346c01a3500d1a0068c61a2d402966014af0325480529c049420149e8364e805272089380149b00a4d40526802931014968064a80324c0192500c920021b9b80d49b0660043101e1780b0b40585603c290121381b09a0484c01c2500e1184208a16044024210120f81b07a0483c06c1d01a0e40d0700d836b101ad7c0d00906406831024180060b80505a0181e00c0ecac9a00349806a40860b400a53011280019246d834002180ee0b8058544d02601a12013088068401a81e00e0d0032b80185c00c0a0069b00d4c00296c044b0006492b80d80386801c3201a180010b8980543b0260161106807803834065a00064929c0b80385403c26026110660780383402528003180018a00db6000c925641b00b0c80085c4b02a534130070883203c01c1a032d00032494c05c01c2a1cc1300b0880483c0541a01e940018c000c50065b0006492ac0d8038640042e25015296098038443901e0160d28868001a5c014ae54c540052480385801c2a016110070680282400c92016110070680282400c0a50cd00034b953250014ae006490070b00385402c2200e0d00302806c5c025a601ed000749804a40a1118006970054a00195c00ca8006490070a80195c0142e002d000168000c5e4d22d53d158018a54e35aa69ab012d340d69204b45035a0d3096a964ac03a4d0252480e914094820194d00ca4806514032820184d00c2480a1140308341230a01a00021b2920c82505c03c260121100907803834006b75755aab6acc00d62ad2355611981b8bc0dc5dab9b5554d98196bc0cb5d065a7036d24196840db419f9a04a89a8034cc01a5e00d2e806970034b201a55aa1290069440d4a001a4e075210068f81f4650b16a014b300a578052ba0295c014ac80a556a42a402951044a800a538192840293e06c9900a4b4032540192600c92806490010dcd906a4983300218aa20bd5005da502e00e1680d0b20385801c2b090154070a9480520342881a1400f09c8604d388260161280b08c6604502c2201e1080907c4b03d1801e00e0e80706c2003501c1a0120c80305c0282d00c0f006074032493803ca301a00a490070893603401412006490070893503400c0a4e08f0094600085ca082a0120f26e0680cb5a9f1ab514d381969b2925a00d2b00693a8848401a3e02519428568052ac0294ea18a100a4f8092640292d00c950064980324a019240042f360169220ac00852a102700e1280708d400420241f0320f4090780c83a0641b4e80d6680680483200c1700a0b40303c0181d 16 65535 7 127 11 2047 21 2097151
def cc_19_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xef53ef00e88de586be4fbd81b511b089ae84aa09a785a486959e9580920768d3688065075e8d5b865b805b804ba0244f240020871a0d130e1006100010000020 0xcd6e006b68031b8018da00c5e0662c803148018a38736d06db4d6cd941b6c36d34dac1a28069b8034da01a6c00d348069970c4c401a6103530002968014ac01a4e075210068fa2c4640296e014b680a5b0052d202965c20b100a584112c00095a004ab00a538192840293e7689900a4b4032540192600c92806493060dd8206dc08360161a80d0d20586802c331ac1940b0c97f0620343081a180010bc0085d0042e002168010acd20555d02a0021480f09c8804d3e8260161280b08c6904502c2201e1087207c0a83a0541b0380c80305c0282d00c0f006074034b806a50014ae022540032497d05c02c2c0161500d0a07b04c02c220120f01506801a3c0151800a4f003260019240241e0031b8018da0dc650063103716aae8ac00b6606db2832d781b6b57c356065a9002d380169a00a6a0053300697a484a401a4e025210068f80347a01a3c00d1c8068d40946401a31035180025a8012cc0295e818a900a538092840293e0149e80a4f005272029350249900a4c4112600292d00c950064980324a01924004370021a8010cc008623d02f026168130ac5d05202427036134090980384a01c2308c11415088048420241f0360f4090780a83a0341c81a0e01506d7b0350541a0120c80d0620483000c1700a0b40303c0181d01da601a960034a923240044ac00a5520428001924004362b01900b0b806858bc82a0161400b0905b0401c01e00e0d0034d80296cbb0b000a490070d0038645402a00e0d005048019245382a00a0900302801a6cbb13000a5b0032480386801c322981500706801814036b6013170018a000a5c005280069b0054c00196c00cb0006490070c800c5d0062c803154018a205b5d03dac816d540f6a200a5d0252c802954014a36623aab11b006574032b20195500ca88025280128c0193e90899006174030b20285500c288021280108c0283e800190a41b0010b804854b8826026110090780083406eb70035b6f08da0cc69ada32833184016dc00b6d005af036d64016a400b51b29a5554d18034dc01a6d00d360069a4034cb7726200d3081a980014b400a5600d274809080347c0fa32014b700a5b4052d802969014b2dd4588052c208960004ad0025580529cff1420149f0364c80525a0192a00c93006494032497406eb9836dc81b0070d40686901c3400e198500ca03864b803101a1840d0c00085e0042e802170010b4008566802aa94150010a47804e04c25026118b20840483e2601e8d80f007074038361101a80e0d0090640182e014168060780303a01924b7036016190010b8a405401c265a81100d4d001a64044b400a590032480a86c034342881900d0c00085c5082a01e1301308802a4800d22006520032880192401c2603316ad48ac00b5eb49ad288d58016a404b4e02da5016d18096840ca4a0652300e8f40947203a3502518cbc568032ac0194e03ca10064f4032720193500c98c40168050ac0284e03c2100a0f4030720183500c188335aadaacc00c6e066355b1198018c40cc5e0662e832d681b6b20cb56065a8832d1ac668b2e26a00d330069780f4a401a4d065250069240d49001a4600d228069100348201a3e07d1943c5a8052cc0295e03ca900a5341929402949044a400a5180528a02944014a080a4f81b2640292d00c950064980324a01924004373781a9400cc0086203c2f0321740f0b80585a02c2b19c154c20a80785201c27032134070980c84a0342481a1201908d6b045b402200e1080d082038400241f00e0e80706c0483200c1700a0b40303c0181d00c925981b0070c80085c4f82a0120f2c206806a6800d320225a0052c80192404c3601a1a13a0c8068600042e270150090780a834065a00069700d4a00295c044a80064904a0b80385801c2a01a1400f098058440241e00e0d00547001a3400c9c0064d0032480483c06dad584d581b69a0db450052f5809693a4ac00a520352700e9280748c06a420251f00e8e80746c04a32968ad0065580327c0493200c968064a40324a019218702d00a1580507c04832014168060a40304a01821 16 65535 7 127 11 2047 21 2097151
def cc_19_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xc1c3e080efc117d81be415e026ba6d33d390d2432a9f150d34b6803340019614a1d3415f1752cba00568d29c30b13c570223110f448721030121585094300e7807000007 0x76d802b6000d36042980052d803960cf83601e170090900484000630012d80112c00486802430002173340a80784c005ae013140016a000c6c03e34003190018c19b45800628016db01d6c19a354006b76815ab3cacc00d62cea35671198098bc04c5d01dae80ad64056aa02b51025a4812d04034ba0ba5900d2a82e9440349a01a45014ae80a564052aa02951014a480a5040527a0493a0149b00a4d40525c08922004370121ab320cc008620742f0121740f0b80e84e024250121240909004842024208121000507c0283d05c170060a80304c048220140f012074018be00c5e02e2d8271680b8ae05c5600629803148016be05b5b04dad016d5c0b6ac00b53025a7812d380969a00a5f0252d82695c014a605a4f01d2680a92c0549202a470152280a90c0548205a3f0251d8128e40546e04a330251880257c132b601957004a980653c0329a0594b02ca480651c0328a05943034a08064fc0327a0593b00c9b8064d40b2660192f06c9580649c092460085f0142d80a15c010a60284f0142680a12c05092028470142280a10c050820283f0141d80a0e40506e028330141880a0bc05056028270141180a07c030360181701409813178018ba00b5d03dac802d54016a200b4d03da481ed140168200a5d0252c802954014a200a4d02524812914014820195d034ac8065540d2a20094d05ca4806514012820085d0142c802154010a20084d0142480a114010820281e04409002d3c0f69607b4703da180293c0949604a47025218128fc0947604a370151980653c172960194705ca18064fc0f2760193703c998064bc09256019270249180213c05096028470142180a0fc05076028370141980a0bc05056028270141180a07c0503c0181b00c0b80a04c1102400b4f03da581ed1c0168600a4f0252581291c0148604a3f0251d8128dc054660094f034a581a51c012860693f0349d8064dc0d2660492f0249580649c092460084f0142580a11c010860283f0141d80a0dc050660282f0141580a09c050460281f0140d80605c0502600c5f03e2d81f15c018a600b5f025ad812d5c016a604b4f025a5812d1c0568600a5f05d2d80695c014a601a4f03d2580691c0f48601a3f0251d8068dc094660095f014ad80a55c012a60294f014a580a51c052860293f0149d80a4dc052660292f014970064ac0324e029230449100217c010bc0485d0042e01216c090b404857cb02b0121572a0a8008530042901213c0f09c0484d0241f8120f80907a0482f034170120b7280580182b00c1500609c0304c0482500c1201208c090440281f0140f0120740d49001a4403ca601a5201328806940c89b6012d800d4d001a6405cb60165a00b2c80696001436022180018bf9245bc822b80314c016be04b5b06dab802d4c1b69e04b4b06da3812d0c014be01a5b0352d00695c034ac00a5300d2780692c0d49401a4700d2300690c0347e01a3e00d1d8068dc0346604a32004af8025780d2b60695a034ab82e558012a600952034a781e5380d2960594a034a38165180d2860694200c9f8064f8032760193a00c9b8064d8052660293200c978064b80925a0085f0142d80a15c010a60284f0142580a11c050860283f0141d80a0dc030660182f00c158060a40304e018230141080607c0303a0181b00c0c80605c0302a028130140880317c158b60ac5700629802d7c076b603b57005a980ed3c0769603b4701da180297c154b601a570052980693c1749601a4705d218068fc0747601a3701d1980257c072b603957004a980e53c072960394701ca180a4dc0526c0293501c9782e4b8032560192701c9180e488010be0485b0242d01215c150ac008530242781212c0908e048430141f80a0f80507a0482f00c1580609c09046028170140b0020540102800c5ff422df6d15c018a600b5f025adf64d5c016a7d734f025a5f58d1c0968600a5fe992d80695c014a601a4fe892580691f9848601a3f06d1d8068dc094660095f014ad80a55c012a60294f014a580a51c052860293f0149e80a4ef1c274029370149b00a4d40525e0292e00c9580649c05246e01220042f802178090b7cb05ae402bebc158010a600852d4027e8813809097a104acc023e5c11809087930420141f80a0f80507a0b82fc78170060ac030540182700c1301208c040440281f0140f6380740349806a40014a6022500032480785c04c2a6301300709003844034200f00f00706801a4c0152000a530032800192403c260035b801ada0cd65006b1003198198ca00c5e0062e832d76b46aa0cb4d06da4e2cd141968200a6a005330069780f4a401a4e00d268069300349201a4503d210069040d48001a3e8d1190025a8012cc0295e03ca900a5380529a0294c014a480a5140f28402941044a000a4f9e22640292d00c950064980324a01924004370021a8010cc0086203c2f0321740f0b80585a02c2b1a8154130a80785203c270321340f0980984a0342481a1201308d8a04504c2201e1080d082068401d81f02a0e81506c1203200c1700a0b40303c0181d01d2e01a9a0034c919230044b400a591e02600192401c3601a1a3100c8038600042e2f8150fc0980584401c1c0400c0034d80296cc28b000a4900b0d0058645e82a01611005048019245e02a00a0900302801a6cc293000a5b0032480586802c322ec1500b08801814036b601f170018a000b5c005a80069b0054c00196c00cb00064900b0c800c5d0062c803154018a200b5d035ac802d54016a203a5d0252c80e954094a36e23dac91a806574032b20195500ca88025280128c0192e8b891006174030b20285500c288021280108c0282e770111b01b0010b80785403c26002113000780a834 17 131071 7 127 11 2047 21 2097151
def cc_19_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xe08ce080e001df81df01df00d11cce85cb86cb01c58bc580c305c104bb8b90578c87878a8780868285828109663666005d12521652004e0823d5034100060000 0x7c68e02326f11500b6d800b5c025aa0128e001469bf13800c9a0220e00106800a340262e00a1700f8bc04c5903e29013144098a000b5e005aeef4d380f693bc34203da0eec978094b3ba252025288129401547a0aa3500cae806554050bc02859dc82900a14415054028260140f398048034d806a6000cb202e551ca04006a6800d32006950032d80095c00caa0131400b8d807c6003534006990034a80c96c02cb40325900b2c00095cda8aa006d40054a00595001c28390040098a007b400252838c0400b8d807c6000d3601a983662d806968d90b201a580012b9b11547101000317c098bc00c5de39af816d778a6b607b59e19ab816d577c6a607b51005a7802d340169600b47dc1a2802d0c014be00a5d0152d80a964014ae00a55005298029440149e00a4b0252480291c0148600a410551f8128ec1546e04a3300caf8065776e2b60695900cab8065576c2a606951004a7802534012960094700ca280250c0327fb413b00c9bec04cc0325e0a92b00c9381248c010be0085d0142d80a164010ae00855004298021440109e0084b0142480211c01086008410141f80a0ec0506e028330141780a0ac15054028270141300208c0503e0281e00c0d80605c05026e1012025b0022580090d0048600042e6ac1500b08803b6c025b000a5b0112c00086c00434016190010c00085cd502a013140094a000c50025286b11b00f8c1ab454005b6002da00b6c800b60005ae6a8d501dad5ae5660063703b1ab5a8cc00c620262f013174096b204b51015a680ad240768a02b4100d2e8069540349a0ba4900d2282e904052b202951014a680a5240528a029410149e8124e80526c0293501497022488010dc0486ad4833002188090b4048590242c03a158090a4048510242803a1180908a058440141f00a0f41705c0182a00c130120880503c0481d03e2f0031774e6bc07b5d005a701ed240168400b410252c8129440547a03a3500cae806554050b2028510140f0320480f8bc00c5d005ae812d64016aa00b5103da4802d04074ba04a5901d2a812944032ba0695900caa81a544050ba028590142a80a1440503c0c812d223601f180256d803b6801db201ed800547003a340062f81f16c0f8b407c57d322b00314c016be00b5e03dad81ed680f6afa5356005a9802d480969e04b4e025a680297c094b7a32570052980a93c0949604a4903d2381290c0948202a3f0151e80a8ec0547207a3701d1a80a8cc054620095f064ad80655c012a60194f00ca681e52c0328e0194503ca18064fc0327a0793b0349c8064dc0326a07933034988064bc19256019270249180217c050b6028570042980a13c05096028490142380a10c050820283f0141e80a0ec05072028370141a80a0cc050620282f0141580a09c050460281f0140f00606c0302e028130640900317c0b8b605c5700629802d7c096b604b57005a9812d3c0569604b47025a180297c134b601a570052980693c0b49601a4702d218068fc0947601a370251980257c052b602957004a980a53c0529602947014a180a4fc05276029370149980a4bc03256019270149180217c010bc0485b0242d01215c130ac008530042901211c0b08c048450241f8120f80907a0482f034170060ac030540182700c1301208c090440281f0140f012074010d99b06403c260021200108800840 16 65535 7 127 11 2047 21 2097151
def cc_19_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xa74b53a02960f27489203432bdfd38e63165dab2e018f10a7415184214f10a007f8b3f809ba84a4722fc516430a024196e0986048081c100c04010a00800040000040000 0x3174018b200c5500628802d74096b200b55005a880a974054b203a55015288065740d2b201955034a880a174050b2028550142880a079de0259f06c0042e01e1500f09800844ee8160060901dadc00d6d006370031b4018bc0ec5900629003147ce6dc03b6df29b6012da4076cbe4362025b0812d801569a0ab4500d368429a4034ca10a61014b700a5b4052d802969014b2f84588052c2089600149e82a4e80526c02935014973b448bc00dddf06def0360161a8090d20486802c336781940b0c9dc06202430812180010bc0085d0042e002168010adc9055dc02a0021480f09dae04dd30260161280b08d9c04502c2201e1080507c0283dc80170060a80304c0e0220140f02a0740b0b8048580942a012143480980584401eb70035b7b48da03c6901e3283b184016dc00b6d005af00ed64016a400b51025a500ed18034da03a6900d32836984052da02969014b28025840527a0393a0149b00a4d40525c0d92201c370121b4250d80085e0042d002158010a5a304e02425026118090840283e0141e8360b803054018260241100a0780703a0ac5a0562b002d78156b40ab56005a900ad380969402b46015a100e9240748202a3d0151c80a8d4054620193d0349c8064d40d2620283d0141c80a0d4050620382a0141300a0781b0240ad6a056b30031b8078d40ac6600631013178078ba00b6e005b1012d68076b203b5601da880ed180768a01a4d06d24806914074820294d014a480a514052820293d01c9d00a4d80526a0292e06c910021b8090d40a8660043100a178090b4058560242900e1180908bd80440141f00a0f41b05c0182a00c130120880503c0381d006b702b5a807acc00d620563502b198078bc04c5d025b500ed98076bc03b5d01da700ed240968403b41025a0006974074b201a5506d2880e8e4094620295d014ac80a554052a20293d01c9d00a4d80526a0293401497036488010dc0486a05433002188070bc0485d0742e01e13809094028460242100a0f80507a0d82e00c15006098090440281e01c0ef54170090b005854024280321300b0880682c00c12002db8016da01b65005b1042d68036ac0ab4a00da3002998034ca0ea5e0852d7509581d4a404a4e01d2500e9180948400a3e0051e80a5341529402946014a28064f8032720193201498bb04c00525a029290149280a484010dc0086a00433002188190bc0985a04c2b02e1480509c0284d00c1f02e0f40d0780183a00c1b0060d403068018320341702e0b40d0580b82a024148120a02104c0b82508c1201a08809042048200140f02a074130d80486806432012180010b9b505403416006090216d401b6600daf006d74036aa0eb52005370429aba44cc00a6200d2b0069540949c03a4a01d230129080347c0ea3d014a682e5280528c0294500c9f0064c80525a029290149280a484010dc0b86ada0330021880f0bc0585a02c2b01e1480509c0284d00c1f02e0f40d0780183a00c1b0060d4030680183202c1702e0b40b0580b82a024148120a01904c0b8250641201608809042048200140f02e074076d804b60014b6022581d6241d006c024346c8190090c00085cd882a3a80800349a0ea4a00d23006914012bdce15ad90ab0025480329c0494a00ca30065080527c0393a0149b00a4c80325c0192a00c930064880507a0b83a0141b00a0d40305c0182900c1100a085d20400281d0140c80a0540502201b5d075ad006d58036aa00a6e0753573c998014c401a5e00d2e8129380749403a46025210068f81d47a0294d05ca500a5180528a0193e00c9c8064c805262e81300149680a4a40524a029210043702e1ab600cc0086203c2f0161680b0ac078520142700a1340307c0183a00c1b0060c80d05c0b82d0341602e0a809052048280741302e0979a04806822024108120800503c0b81d0062f80316c018ae00c53005af802d6c016ae00b53025a7812d2c0968e04b430052f80296c014ae00a5300d2782e92c0348e0ba4300d1f8128ec0346e04a33004af80256c012ae00953014a780a52c0528e029430149f80a4ec09274029370149b0024cc0525e0292e00c9580649c05246089220042b802158090aa0484f03c2701212c090940484702c2301210c090840483f0241f0120f40905e0682e00c158060a80304e01826024118120880503e0281e0240e802170090b000854004286b01300b08804d60025b0022580090d0048600042e6ac133340880a81c026b70035b7948da0ec69cf23283b184018bbc9455005b680ada4016ca00b61025ac802d44034da0ba6900d3282e984014ba01a55004b680a5a4012ca00961014ac8025440527a0493a0149b00a4d40525c08922004370021b4010d80085e0042d012164090b000852004288021435209c0484acc8230121080507c0283d05c170060a80304c048220140f0120741503807c6c0262c0031438c6d005b64de9aa708d138c8d807c6002db26a8d500b6b9c135003eb666d1b00b6b9c03500553600a980032d9c416001436022183846b9c1150 17 131071 7 127 11 2047 21 2097151
def cc_19_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x80619e1c077e11c3b86f82da03c5eb2d5a4156011578154e212c4f48060f8cf35d0caed1239048c04220205ed30e52c388106af0170705c000f1002c200a0202408050800a140005 0x295c0225400f85c00e1600585400e14000b6e002db401b65002d8810b5a006d5803b4a006d1800a660069940ea5e042969fe25603a94804a4e00e92803a4601290800a3e0028f40096a0025980294e00a5340294502a5080193900a4c40292d00a4a40292500a4840086e0021a8008660021880c85e0261680985602a1480284600a1140183e0060e8018390060e0018360060c80383101a0c00682e02a0b40682c02a0a80382900e0a01082602a0940f82401a0880382100e0800281e02a0740986c00e1a00c86400e18010b6a006d9801b5e006d7401b5503ad4800a6e0429a9fc26600298801a5600695404a4e00e92803a4601290801a3e03a8f40b96a00a5980294e00a5340294502e5080292d00a4a40292500a4840086e02e1a9f60660021880785e0161680585601e1480284600a1140183e0060e8018360060c80582e02e0b40582c02e0a80382900e0a00c82602e0940c8240160880382100e0800281e02e07403b6c012d800896800a5900295403e1b00386803e19003860002171f5054006d740eb5a006d5801b550029b80ea6a7e899800a6200697801a5d01293803a4a00e91804a420068f80ea3d02e5a80296600a5380294d00a5140b9420064e40293100a4b40b92a00a4a40892800a4980292500a490029210021b80b86a7d01980086201e1780585a0161580785200a118028450060f80183a0060d80183201a0b80b82d01a0b00b82a00e0a40382803a0980b82503e0900682200e0840382000a0780b81d00317c00c5b00315c00c53002d7c00b5b002d5c00b5300ed3c0ab4b00ed1c0ab4300297c00a5b00295c00a5300693c0ba4b00691c0ba430068fc03a3b0068dc0aa3300257c0095e0025740095b00255c0895500254c0095202253c0394b022528089470265180394300a4dc0293600a4d40892f02e4b80192b00649c03923022488008570021580285502213c0884b02211c088430220fc0483e0220f40083b00e0dc088350220cc048320220bc0182b00609c0882300207c0081d02206c0481a00205c008160020540081400204c00c5f00316c00c5700314c00b5f002d6c00b57002d4c03b4f00ed2c03b4700ed0c00a5f00296c00a5700294c01a4f02e92c01a4702e90c01a3f00e8ec01a3700e8cc0095f00256c0095700254c0294f00a52c0294700a50c0293f0024ec0293700a4cc0292f0064ac0192700a48c008570021580385500e13c0784e00e12c0384a00e11c0584600e10c0384200e0dc0383600e0d40382f01a0b80182b0060a8018270060980382300e0880281f00a0780381d02a5b0059680325900596000f1400a96c01a5a00f96401a5800095c7d45500881800a05000c5f00f17800c5d02ad7c05b5d02ad6c07b5902ad5c05b5502ad4c07b51002d3c00b4b002d1c00b4300297c00a5d00296c00a5900a95c02a5500294c00a5100293c00a4d00292c00a4700e91400a4300e8fc0aa3b00e8dc0aa3300657c0195d02a56c0695900655c0195502a54c0695100253c0094b00251c009430064fdf613b0064ddf41330064bc0392b00649c0a92300217c0085d00a16c0285900215c0085500214c0085100213c0084b00a1240084700210c0084100a0fc0283b00a0dc0283300a0bc0082b00a09c0282300a07c0181b00605c0281301f17800c5d002d7403b59002d5400b5101ed2400b4100e97404a5900e95404a5100e8f403a35006574069590065540695100a1740285900a154028510021340284500317c07c5b01f15c00c53002d7c00b5e01ed6c07b5a01ed5df2356002d4c00b5200ed3c03b4e00ed3400a5f02a96c03a5700294c03a4f00e93407a4b00e91c03a4500a90c02a3f00a8f407a3b0128e402a3700a8d402a3300a8c40095f03256c0195700254c0194f01e52c0194701e50c0193f0064f40793b01a4e4019370064d40793301a4c40192f00e4ac0192703248c0085f00a16c0285700214c0284f00a12c0284900a11c0284300a1040283f00a0f40283b00a0e40283700a0d40283300a0c40282f00a0ac0282700a08c0281f00606c0181700a04c00c5f01716c05c5700314c00b5f00ed6c03b57002d4c03b4f00ed2c02b4700ed0c00a5f02696c01a5700294c01a4f01692c01a4701690c01a3f00e8ec01a3700e8cc0095f00a56c0895a00a55c0295600254c0294f00a52c0294700a50c0293f00a4ec0293700a4cc0292f0064ac0192700a48c0085f0021780385b00e1680385702615800853002148038470161180384500e0dc0383600e0d40382f01a0b80182b0060a8018270060980382300e0880281f00a0780381d00317c00c5e01716c09c5a01715c05c5600314c00c52002d7c05b5b016d5c00b5300ed3c03b4e00ed3400a5f02696c03a5700294c02a4f00a93402a4b00a92402a4700a91405a4301290403a3f00e8f402a3b00e8dc03a350168cc0095f02656c0195700254c0194f0065340594b016524019470065140594301a5040193f0164ec019370164cc0192f00e4ac0192703e48c0085f00a16c0985a00a15c0285600214c0284f00a1340284b00a1240284700a1140284300a1040283f00a0ec0283900a0dc0283300a0c40282f00a0ac0282700a08c0281f00606c0181700a04c00c5f01f16c07c5700314c00b5f00ed6c03b57002d4c02b4f00ed2c03b4700ed0c00a5f02a96c01a5700294c01a4f01e92c01a4701e90c01a3f00e8ec01a3700e8cc0095f00a56c0295700254c0294f00a52c0294700a50c0293f00a4ec0293700a4cc0292f0064ac0192700a48c0085f0021780385b00e1680385702a158008530021480384f01e1380384d00e0dc0383600e0d40382f01a0b80182b0060a8018270060980382300e0880281f00a0780381d01e530069480265100694000edb00db600069b006a6002e5b0059680165900696000317ded45b7b115c00c53002d7c0ab5b00ed5c00b5300ed3c0db4b00ed1c0db4300297c01a5b00695c00a5300693c01a4b00691c01a430068fc01a3b00e8e801a370068d801a3300257c0095e01a56c0695a01a55c0b95600254c0095201a53c0794e01a52c0594a01a51c0594601a50c069420064fc0193e00a4ec0293a0064dc019360064cc019320064bc0192e00e4b40085f00a16c0b85a00a15c0285600214c0284f00a12c0284700a10c0283f00a0f80183b00a0dc0283302e0c80182f0060ac0182900609c0182300a0840181f0060740181b006064018170060540281300a04400c5f80916dff45700314c00b5f02ad6c03b57002d4c03b4f03ed2c03b4703ed0c00a5f7f496c01a5700294c01a4f7ec92c01a477e490c01a3f00e8ec01a3703e8cc0095f00a56df815a00a55c0295600254c0294f00a52c0294700a50c0293f00a4f80293d00a4dc0293500a4cd8e13200a4bc0192b00649c0292300217c0085e00e16df705a02a15df305600214c0085203e13df104e00e12df004a03e11def04600e10dee04200a0dc0283600a0d40b82f7ac0b80182b0060a801827006098038230b00880281f00a0798e01d01e13000d6e0035b40ed6500358800c6603b19400c5e0031740ab5d02ad5403b4d012d2403b45012d0401a4d04292401a4503a9040294d00a5240294500a5040293d02a4e80293600a4d40292e3c44880086e0021a8008660021880785e03a1740785c016168058566741540985401e1480784e03a1340784c02612804849012120098467a41140984401e108048410121000283e00a0f59202e0060a8018260480880281e02a07404d6c00a5b1e31600161a0058646ec1100583400a5780295d00a5540395200a4b8f012200e159e6055002128008460160e8058366440b81002200a0780381d00edb00296c78858004868016191ba054016110028340160d00381400a0d00581478cdb1e236000a5b005868016191b9054016110058140135b007c5c00314000b5c002d4002b6c00ad800296c00e58005864 18 262143 7 127 11 2047 22 4194303
def cc_19_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xb6455b202d7056a82b304d2cda96014708a3804f84a662d08d582c341602040f00837e443f005f604f6896ddb2c94d5e0caf0055052034cc37c3c4b101c07a0c3c02003c 0x5c6c01f1800296c0225800086c0021a0038640021800085c86c15004c5001ed4000c5001ed421d36c012d821c3540029b000a6800e99000a600029721b25403f1aa1f46601f17807c52002db80fb6a878d9800b6200ad7802b5a016d5802b5201ed3807b4d00693401a450068f40ba390068d40ba3100a5740795a00a5580295500a5240294100a4f40293900a4d40293100a4b8089220021b80786a8681980086200a1780285d01e1280784901e1200f846012108078410121000f83601e0d40383402e0b80182a0060980782200a0780781d860db004b6004a9b004a6800e99004a6000a93003a4401317800c5d01ed6407b5185897804a5d00293804a4900290800a4100a8e803a360065740195500a1640285100a0780d81201317800c5d00ed7407b5900ed5407b5100297404a5900295400a5101292400a41006574069590065540695100a1740285900a1540285100a0780d81200317c07c5b85d15c00c53002d7c04b5b012d6804b57854d5800b53012d3c07b4e00ad2c04b47012d0c04b4200297c00a5e01296c04a5a01295e1425600294c00a5200a93c02a4e00a92c02a4a01291c03a4600a90c02a420128fc04a3e0128f40095f03656c0195700254c0194f03252c0194701e50c0193f0064f40493b0064dc019350124cc0192f0064b40492b01a4a401927006494049230124840085f00a16c0285700214c0284f00a12c0284700a10c0283f00a0ec0283900a0dc0283300a0c40282f00a0b40282b00a0a40282700a0940282300a0840281f00a0780181b00605c028130360480086c8341900483c0020e0008340020c005c6c00b18001a6c0429800296c0165821106c0121300783801e0c007c60002d800896000e1a0078600021720c0540120f000a5c01f14000a50002db004b68002d9000b60834d6000b5000e9b00fa6083095000c6e8491aa1046600318802c5e01716802c5600b14a0f36a838d9807b5e01ed4807b4e01ed3401a4d02e92401a4502e90401a3d0068d40295d01e5680295600a5540294d00a5240294500a5040293900a4c40292e0224880086e01e1aa0b0660021880285e00a1740f84e01e1340484c03e0f80383a01e0e40383801e0c80783101e0c00b82e0060a80182601e0880281e01e07400c5f01f16c0ac5700314c00b5f002d7803b5b02ad6803b5700ed5800b53002d4802b4f00ad3803b4b012d2802b4700ad1802b4300ad0800a5f00e96c0aa5a00e95c03a5600294c03a4f00e93803a4b00a91c03a4301e90803a3f00e8f803a3d00257c0a95b00655c0095300653c0c94b00651c079430064fc0193d00e4ec039390064dc0193500e4cc069310064bc0192d00e4ac019270064940392300217c0285b00a15c0085300a13c0284b00a11c0284300a0fc0283d00a0ec0283900a0dc0283500a0cc0283100a0bc0282b00a0a40282700a08c0282100a07c0181b00605c0281301a8e001a340124f00693802a4d00493081d1b007c6001a9a001a6402e5b00396800e5900696000a1b00886000317c07c5b03315c00c53002d7e0835b818d5c00b5301ed3c0cb4b032d1c07b4300297c01a5b01a96801a5700695800a5300693c01a4e00692c01a4700690c06a420068fc01a3b01a8e801a370068d801a3300257c0095e01a56c0695a01a55c0b95600254c0095200653c0194e00652c0194a00651c0194600a50c0294201a4fc0493e01a4ec0393a01a4dc0393601a4cc049320064bc0192e01a4b40085f00a16c0285700214c0284f00a12c0284700610c0283f00a0ec0283700a0cc0182f0060ac0182900609c0182300a0840181f0060740181b006064018170060540281300a04400c5f01716c05c5700314c00b5f026d6c09b57002d4c05b4f016d2c05b47016d0c00a5f02696c01a5700294c01a4f01692c01a4701690c01a3f02e8ec01a3702e8cc0095f01656c0595700254c0294700a518029450164fc0593b0164dc059330164bc0b92e0064ac0192701648c0592200217c0785b01e168078570261580085300a13c0284e00a1340783f01e0ec0783701e0cc0782f0060ac0182701e08c0281700a0580081500205000c5f01f16e5945700314c00b5f95cd6e4a357002d4c07b4f920d2e4734701ed0c00a5f91096c01a5700294c01a4f03292c01a4701e90c01a3f9088ec01a378f48cc0095f00a56c0295700254c0294f00a5340294b8105280294700a5180294500a4fc0293b00a4dc0293300a4bc0292e0064ac0192700a48cf212200217c0085e01e16e3c05a8e415e2005600214c0085200a13c0284e00a1361903f84c0f80783b7b80ea0a0378240d80783364c0c80b82f8140b80182b0060a801827006098078231340880281f00a07a0401d0035b800d6d03b59400d620031980ec6500317800c5d00ed7403b5500ed3404b4900ed1404b4100693410a490069140ea410025a80096600a5340294900a5140294100a4f80293d00a4d40a9320021b80086a0021980086201e1780585a0161580785201e1380a84d01e1300984a00e124038480261180a8450261100784200e1040384000a0d8028357b40b80182a0060980a82200a0780a81d00edb00586801619003d6c03b5b800d6d0031b800c6d0031780ec5900314800c5102adb803b6d00edb004b6900ed9601362012d840fb6000ed3403b450069b410a6900699410a6100a5b40296900a594029610025680095600a4f80293d00a4d40a9328001b80a86d03e1b00586a00e1a4038680161980a8650161900a86200e184038600021780085a0021580085201e1380584a0161180784200a0d8028357b00b80182a0060980a82200a0780a81d 17 131071 7 127 11 2047 22 4194303
def cc_19_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8a1ac3989c58686820966b763866301610460025b0a5b005b005a025a00540c53815301530052815280449c42053f063e81390b3900368534842f0b03d70007 0x68f40fa3a0068d801a3500257a3f15a88c5580095200a5380494a00a518029420064f80393a0064d8019320064b80192a0064980192200a1340b84a00a118028450060b801829006088028213ec0800281d00a0640281500a04401b4d03ed2801b46006d1400a6e03e9aa4026600298807a5e01696805a5601e94801a4e00693401a3e03e8f40295d02e5680295600a5540193e0064e40193200a4c4fa13000a4b40292900a494029210021b80b86a8841980086200a1780285d0121380384a00e118048420060f80183a0060d8018320120b80b82d0120b00b82a01e0a40782803e0980b8258f80900482201e0840482000a0780b81d00317c00c5b00315c00c53002d7c00b5b002d5c00b5301ed3c07b4b01ed1c07b4300297c00a5b00295c00a5300693c07a4b00691c07a430068fc0ba3b0068dc0ba3300257c0095b00255c0095300a53c0294b01e5280294700a5180094300a4fc0293b00a4dc0293300a4bc0292e0064ac0192700a48c0892200215c0085601e1540784f01e1380784d01e0fc0483e01e0ec0383a01e0dc0383601e0cc0483201e0bc0682e0060ac0182a00609c0182601e08c0682200a07c0281e01e0740085c012160008540021421d03c00e0d007d6001f1800896001e1a0078600021721c03c8300d00981c01f5b800d6d0031b402c6900319400c6101f16400c518ecdb40fb69840d940fb61002d763a3550069b40ba690069940ba6100297401a550025b4029690025940096100a5640095100a5340794a00a5180294500a4b8089220021b80086d0021b00085e0021680785901e160008520021440085000a1380284d8680f80783a82c0d80783202e0b80182a0060980782200a0780781d02607004c6c01f16000c508dc9a003a648b0952332448dcdb004b6000e9921b25400e972322500135b20d46c026db002b6000e972312500065b23516000a1b0088608cc97232150012da2313648acd5003a6c00297007a5401e93000a448c04a0019240220a00082401ed700285c0028d004c5e01f16404c5201f14404c508b8d7807b598b4d4807b5101ed4000a5e0029762c24e0129262b24201290409a3a0268d80195d0065540285e00a1662a05200a1440983a00a0d80281e3e004801a6c01a9800196402e550f702001a9a001a640069500196c0025700195400f14003b6c012d8006a6800699001a540365b003968036590039600025722615400ad4001a5000e540058503d804004c5001ed4004a403d404003b6c012d8001a6c01a9822416c0125a2231640125800095c888550f402000317c07c5e00317400b5f002d7402b5b00ad6400b57002d5400b53002d4400b4f002d2c07b49002d1c00b43002d063825f00e9763625b0129663425700e9562f25301294400a4f00293400a4b00291e2924500290c07a3f0268ec09a3701e8cc0195f0065762815b01a564019570065562715301a5440094f0025340094b00251c0194500250c0193f0264ec0193701e4cc0192f8944ac0192788448c0085f0021740285b00a16400857002154008530021440084f00212c0284900211c008430021040283f00a0ec0983a00a0dc028360020cc0282f00a0ac0282700a08c0281f00a0780181b00605c028133cc04807c600225800786801e1800085c87015003834 16 65535 7 127 11 2047 22 4194303
def cc_19_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xb34258a2272a713cb88433e4bdf102dabc6b83b5c019e20cb086501324098a10c2856002ad4596a00b18746e41fe70ce624cb526401222050822408031e0180001160001 0x493c01a4e00a9340124c005c6c03318001a6c01a9800b96c00e5a00396401a58000c5f02716c05c5700314c00b5f978d6e5d357002d4c0cb4f016d2c05b47032d0c00a5f00696c01a5700294c01a4f00692c05a4a00691c01a4600690c01a3f0068ec01a370068cc0095f0025780695b01a5680695702e558009530025480194f0065380294b00a52801947006518019430065080693f0124f80693b00e4e80693700e4d8069330124c80192f0064b80592d00217c0285b02e1680285700a1580085300a13c0284e00612c0284700a10c0b84200a0fc0283b00a0dc028330060bc0182b0060a40182700608c0282100607c0181d00606c0181900605c0181500a04c0281100317c09c5b01715c00c53002d7e7135b9b8d5c00b5303ad3c05b4b016d1c0eb4300297e6c25b00695c00a5300693c05a4b00691c0ea430068fe6a23b0068de6823300257c0295b99c5680295700a5580095300a53c0294e00a5340294700a514029438105080293f00a4ec0293700a4cc0292f0064ac0192700a48c0085f0021780585b99816809857988158008530021480284700a1180284503a0fe6003e0160edf003a03a0de5f0360160cda103202e0be5c02e0060ac0182a00609c0182601608c6f02200a07c0281e8100740386c0121a01286400e1821803c00e0d005d6e0035b400c6e0031b400c5e01716400c520031465a36d016da405b6503ed8407b4d016d1401a6d0169a401a650329840296d00a5a4029650025840294d0165280294600a5140292e0324880586e01e1b41286c0021780085a0021580085200a1380284d85c0f80783a02a0d8078320320b80182a0060980782200a0780581d0120f000c6e0031b40fc6500318809c5a02715800b6603ed9407b5e016d6805b5601ed4800b4e002d3401a3d0428e401a3503e8c40295d0265680295600a5540293d00a4e40293500a4c40292e40c4880086e0021a8008660021880285e00a1740484e03e1340484c00e1280384683c1140a8440121080483e03e0f40483c02a0e80783901e0e00a8369600d40a8340120c8078310120c20802e0060a8018261740880281e02607407c6c00a5b25216000e1a0038648b81500383400a5380294d00a5140594200a4b9021220021680085601611a5504500e0e80383681c0b85b02200a0780581d0171b00296c9445800386800e1922d05400a1100383400e0d00381400a110038149491b25146000a5b00386800e1922a05400e0d00381401f5b004c5c00314000a5c00294002c6c00b1800296c0165800386400317400c5900315400c5100ad7402b5900ed5402b5100297404a5900295400a51006574069590065540695100a1740285900a1540285100a079010128441b00085c0121500483c0020d24c02c0060900fd6e0035b65646e0171b65446c01f1a405c6594d18807c6101f18000b6e002db400b5e03ed6400b52002d4409b4a026d1801a6d0429a401a650429840296e00a5b40296c00a5a402965940588029610225800294d0265280294600a5140292e3fc48a4f06e9381b64d06c00e1a80786900e1a0038668401940386492c1880786101e1800085e0021740085c002168008568e8156290540021480284e00a1340483e87c0f61503c00e0e8038368380d4038340120ca0602e0060a8018261640880281e02607409b5a026d5805b4e016d0800a5e02696809a5600294802a4e00a92802a4600a90802a3e00e8e802a3600a8c80192d01a4a40192501a4840584a00a1180282d00a0a40282500a0840281e03204800d6e00358809c6a02719805c5e01f17405c5501714800b6e016da809b66002d8805b56016d5407b4e016d3401a3d0328e401a350168c40295d0165680295600a5540293d00a4e40293500a4c40292e0324880086e01e1a8098660021880285e00a1740284e00e128038460121080583601e0d6490340320b80182a0060980782200a0780581d0035b809d6a01759800d6201f1a805c6601717805c5d026da809b66016d7807b5d016d3805b49016d0807b4101ed0001a5d01696401a5503294405a4901e9040295d00a5640295500a5440294d0165280294600a5140294400a4b80c9220021b80786a026198008620161780785d03e1700284e00a1340483e00e0e8028360120c80c82e0060a80182601e0880281e0160764604c00e1200384401e1000d83c00e0d00682c00609000b6e002db401b65002d8809b5a006d5810b4a006d1800a6600699407a5e01696805a5601e9480fa4e04292a4524603e90800a3e0028f40295d0265680295600a5540193e0064e40193200a4c4fe13000a4b40292900a494029210021b80086a0021980086200a1780285d0361380a84a02a1180b8420060f80b83d01a0f00183a0060d8018350060d00183201a0b80b82d01a0b00b82a01e0a4078280420980b8250460900682201e0840682000a0780981d02a1b007868036190078600021722605401a0b001824042da801b66006d3801b4d006d140fb420029b810a6a90c99800a6201e97805a5a01695807a5200691801a450068f80fa3d00a5740b95a00a558029550064f80193200a4b40292900a494029210021b80b86a8941980086200a1780285d0121380384a00e118048420060f80b83d01a0f00183a0060d8018350060d00183200e0b80b82d00e0b00b82a01e0a4078280360980b8250360900382201e0840382000a0780b81d0171b007c6000a5b0089603f44824106c01e1a22306401e1800085c888150fc020 17 131071 7 127 11 2047 22 4194303
def cc_19_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xfe2b7e41bf201f508e6e7f2a1b8f0dc780e184f0c037f0f984fb867d52e2a60752819a5e4c61a23810f8479dc3b82da078aacb4520a20110f0283882e2794060519e0051 0x317c00c5b00315c00c53002d7c00b5b002d6800b57002d5800b53012d3c04b4b012d1c04b4300297c00a5e00296c00a5a00295c00a5600294c00a5201293c07a4e01292c04a4a01291c05a4601290c04a420128fc04a3e0128f40095f00256c0095700254c0194f03652c0194703650c0193f0124ec019370124cc0192f0064b40492b01a4a401927006494049230124840085f00216c0085700214c0284f00a12c0284700a10c0083f00a0ec0483a00a0e40283700a0d80283300a0c40082f0020b40082b0020a8008290020a00282700a0980282500208c0082100a07c0281e00606c0181700a04c0d81200693006a400325300394800e510059409f05300394800e5100694003e4f0039340220600281400317c00c5b00315c00c53002d7c00b5e002d6c00b5a002d5c00b56002d4c00b5200ed3c03b4e00ed2c05b4a00ed1c03b4600ed0c07b4200297c00a5b00296800a5700295800a5300e93c03a4b00e91c03a4300e8fc03a3e00e8f40095f00256c0095700254c0194f9f452c019479ec50c0193f0064f40393b00e4e4019370064d40393301a4c40192f00e4ac0192700e48c0085f00216c0085700214c0284f00a12c0284700a10c0283f00a0f40083b0020e4008370020d4008330020c40282f00a0ac0282900209c0282300a0840281f00606c0181700a04c0394c01a5200b94400e5000884800a1100493c01a4e00b9340124c00883800a0d2775680035827534000697006a5002e5700395800e550069509d515006a380068d00493c01a4e00b9340124c000c5f00316c00c5700314c00b5f002d6c00b57002d4e7934f9e0d2e763479d0d0c00a5f00296c00a5a00295c00a5600294c01a4f00692c01a4700690c01a3f0068ec01a370068cc0095f0025780095b00256800957002558009530025480694f01e5380694b016528069470165180694301a5080693f0124f80693b00e4e80693700e4d8069330124c80192f0064b80692d00217c0085b00215c0085300a13c0284b00a11c0284300a0fc0283b00a0dc028330020bc0182b0060a40182700608c0282100207c0081d00206c0081900605c0181500204c0081100317c00c5b00315c00c53002d7c00b5b002d5c00b53a34d3e8c34ba28d1e8834300297c00a5b00295c00a5300693e8724b00691e862430068fe8523b0068de8423300257c0095e0025740095700a554009530025480294f00a52e6714a00a51c0294600a50c0293f00a4edf813a00a4dc0293600a4cc0292f00a4b80192b00649c02923410488008570021580285504a13e8304e02212e6604a04a11e7f04602210e3c04204a0fe7e03e0220edf703a04a0de7a0360220cdcb03202e0be7302e0060ac0182a00609c0182602208cd402200207c0081e00207400c6e0031b40fc6500318805c5a01715800b6603ed9407b5e016d6805b5601ed4800b4e002d3401a3d0428e401a3503e8c40096a0025980295e00a574029550265480293d00a4e40293500a4c40086e0021a8008660021880285600a1540484e00e128038460121080483e0260f40483c0260e8058390160e00a8360260d40a8340120c8058310120c25e02e0060a8018260260880281e02607405c6c00e1a0038640175b00fd6e0035b409c6e0171b405c6c01f1a405c659c118807c6103b18000b6e002db400b5e03ed6400b52002d4405b4a016d1801a6d0429a401a650429840296d00a5a40296500a5840095a0025580294e00a5340294502650a6f06e0261b40e86c00e1a80586900e1a00386602619403864026188058610161800085e002168008560021480284600a1140483e00e0e8038360120ca5d02e0060a8018260260880281e0260740294c0225000e84c00e1200384401610000b6e002db401b65002d8805b5a006d5810b4a006d1800a6600699407a5e01696805a5601e9480fa4e04292a6d24603e90800a3e0028f40096a0025980295e00a574029550265480193900a4c40292d00a4a40292500a4840086e0021a8008660021880285600a1540d84e0261280a8460261080183e0060e8018390060e0018360060c80583101a0c00682e0260b40682c0260a8058290160a0108260260940e82401a088058210160800281e0260740a86c0161a00d86401618010b6a006d9801b4e006d3401b4503ed0800a6e0429aa6b26600298807a5e01696805a5601e94801a4600691401a3e03e8f40b96a00a5980295e00a5740295502e5480292d00a4a40292500a4840086e02e1aa650660021880285600a1540484e00e128038460121080183e0060e8018360060c80382e02e0b40382c02e0a8058290160a00d82602e0940d82400e0880582100e0800281e02e07405c6c01f1800896800a5900295403a1b00586803a1900586000217264054006d340fb4a006d1801b450029b80fa6a9a499800a6201e97805a5a01695807a5200693801a4d0068f80fa3d02e5a80296600a5780295d00a5540b9520064e40293100a4b40b92a00a4a40892800a4980292500a490029210021b80b86a98c1980086200a158028550121380384a00e118048420060f80183a0060d8018320120b80b82d0120b00b82a0160a40582803e0980b82503a090048220160840482000a0780b81d00317c00c5b00315c00c53002d7c00b5b002d5c00b53026d3c05b4b016d1c09b4300297c00a5b00295c00a5300693c05a4b00691c09a430068fc0ba3b0068dc0ba3300257c0095e0025740095b00255c0895500254c0095200a51c0294600a5140893f0164ec0893a0224dc0a9360164cc0892f02e4b80192b00649c05923022488008570021580285502213c0784e0221340084b01611c0884502210c078420220fc0883b0220dc088330220bc0182b00609c0882300207c0081d02206c0781a00205c008160020540081400204c00c5f00316c00c5700314c00b5f002d6c00b57002d4c05b4f016d2c05b47016d0c00a5f00296c00a5700294c01a4f01692c01a4701690c01a3f02e8ec01a3702e8cc0095f00256c0095700254c0294f00252c0294700a50c0293f00a4ec0293700a4cc0292f0064ac0192700a48c008570021580585501611c058460161140583f0120f80583b00e0e80583700e0d8058330120c80582f01a0b80182b0060a801827006098058230160880281f00a0780581d0265b003968036590039600131400996c0125a00e9640125800095c9905500881800a05000c5f01717800c5d002d7c00b5d002d6c00b5900ad5c02b55002d4c00b51002d3c00b4d002d2c00b47016d1400b4302697c03a5d02696c04a5902695c03a5502694c04a5100293c00a4b00291c00a430268fc05a3b0168dc09a3300657c0195d02656c0695900655c0195502654c0695100253c0094b00251c009430064fc0593b0064dc099330064be6512b00649e6312300217c0085d00a16c0285900215c0085500214c0085100213c0084b00a1240084700210c0084100a0fc0083b00a0dc0283300a0bc0282b00a09c0282300a07c0181b00605c0281301317800c5d016d7403b59016d5403b5100297404a5900295400a5101292400a410128e805a36006574069590065540695100a1740285900a154028510021340284500317c09c5b01715c00c53002d7c04b5b012d5c00b53012d3c04b4b012d2804b47016d1802b4300297c00a5e01296c04a5a01295e6125600294c00a5201293c03a4e00a92c02a4a00a91c02a4600a90c02a420128fc04a3e0128f40095f03656c0195700254c0194f01652c0194703650c0193f0124ec019370124cc0192f0064b40492b01a4a401927006494049230124840085f00a16c0285700214c0284f00a12c0284700a10c0283f00a0ec0283900a0dc0283300a0c40282f00a0b40282b00a0a40282700a0940282300a0840281f00606c0181700a04c00c5f02716c05c5700314c00b5f002d7803b5b02ad6803b5700ed5800b53002d4802b4f00ad3802b4b00ad2802b4700ad1803b43012d0800a5f00e96c03a5700294c02a4f00e92c05a4a00e91c03a4600e90c03a3f00e8f803a3d00257c0a95b00655c0095300653c0594b00651c0e9430064fc0193d00e4ec039390064dc0193500e4cc069310064bc0392b00649c0392300217c0285b02a1680285700a1580085300a13c0284b00a11c0284300a0fc0283d00a0ec0283900a0dc0283500a0cc0283100a0bc0282b00a0a40282700a08c0282100a07c0181b00605c02813 17 131071 7 127 11 2047 22 4194303
def cc_19_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xa780e9a08a66069882a5026793693f4e3da48a2aa14a87bd2dd03e73419cd00720299ed35e52d59404e5012d974291cfa2036afcbac0269047a40167042ed60ae182b8009e20004f 0x795c0125200494000318004b6001a980049680125800095ca6c5500794c002d7004c50002d4000c6c01f1a000c640031829c45800314005b6c032d829b3540035baa156aa7d59800d62a791aa9d46601317804c5d00ed7401b59006d5401b51012d2404b4100697401a5900695401a5100692401a410068f404a3a0068d801a350025b80496aa68598009620325780495d01e5700c94e0125280494901252004942012504049400064f80193d0064b80492d00a1740b85900a1540b85100a134028450060a40682100a0740f81900a0540481100317c00c5e01716c09c5a01715c05c5600314c00c52002d7c05b5b026d6805b57016d5800b53012d3c04b4e012d3400a5f01296c09a5700294c05a4f00e93401a4b00692401a4700691401a4300690405a3f0128ec04a390068dc04a330128c40095f00656c0195700254c0194f0065340194b00652401947006514019430065040193f0064ec019390064dc019330064c40192f0064ac0192700648c0085f02616c0285700214c0284f00a1340584b0161240284700a114058430221040283f00a0f40583b00a0dc028350160cc0282f03e0ac0282701208c0181f00606c0181700604c04c5e00317400b5d01ed6400b55002d4400b4d01ed2407b45002d0400a5d01296400a5500294400a4d01292404a450029040095d006564009550025440094d006524019450025040285d022164028550221440084d03a124028450021040181901a04400b4f01ed2c07b4701ed0c00a4f01292c04a4701290c04a3f0128ec04a370068cc0094f00652c0194700650c0193f0064ec019370064cc0192f0064ac0192700648c0284f03a12c0284703a10c0283f01e0ec0283701e0cc0282f0120ac0282701208c0181f00606c0181900605c0181301a04400b4f01ed2c07b47002d0c00a4f01292c04a4700290c04a3f0128ec04a370068cc0094f00652c0194700250c0193f0064ec019370064cc0192f0064ac0192700648c0084f02212c0884700210c0783f01e0ec0283701e0cc0482f0120ac0282701208c0181f00606c0181700604c00c5f01f16c07c5700314c00b5f012d6c04b57002d4c04b4f012d2c04b47006d0c00a5f00696c01a5700294c01a4f00692c01a4700690c01a3f0068ec01a370068cc0095f0025780495d0025700495b01256804957a5c55804955a58550009530025480494f01e5380494d0124fc0493e0124f40192f0064b80492d00217c0e85b00a15c0085300a13c0784b00a11c0784300a0fc0483b00a0dc048330060bc0182b0060a40182700608c0682100a07c0281d01206c0481a0220669501800a05c0481600a0540281401204c0481100317c0ac5b02b15c00c53002d7c03b5b00ed5c00b5300ed3c03b4b00ed1c03b4300297c03a5b00e95c00a5300e93c03a4b00e91c03a430068dc01a360068d40095f01256c0495a01255c0a95600254c0494f01252c0494701250c0193f0064f80193d00649c019260024940092400217c0a85b00a15c0085300a13c0f84b00a11c0f84300a0fc0383b00a0dc0383300a0bc0382b0360a40282700e08c0382100a07c0481b00a05c048130225200294401e1300884802611007840a44db004b600069b006a600225a00296403e1b0058680161900886000317e9245ba4115c00c53002d7c04b5b03ed5c00b5303ed3c04b4b03ed1c04b4300297c01a5b00695c00a5300693c01a4b00691c01a430068fc01a3b0068dc01a3300257c0295b0225680295700a5580095300a53c0294b0225280294700a5180294300a4fc0293e0064ec0293700a4cc049320064bc0192e0064ac0192700648c0192200217c0085e02216c0885a02215c0f85600214c0085202213c0784e02212c0584a02211c0584602210c078420060fc0183e0060ec0183a00a0dc028360060cc018320060bc0182e0060ac0182a00609c0182600608c0182200a07c0281e01207400c5fb6516ecc45700314c00b5f012d6eca357002d4ec834f012d2ec7347012d0c00a5f00696c01a5700294c01a4f00692c01a4700690c01a3f0068f401a3ba4c8e801a370068d801a3500257c0095e01256ec615ab0c55eb015600254c00952aa453ea314e01252ea214aa6451e9814601250e941420064fc0193e0064f40192f0064ba9312d00217e8405b00a15c0085300a13e6804b00a11e3d04300a0fc0f83b00a0dc048330060bc0182b0060a40182700608d1102100a07c0281d03e06e8f01900a05c0281501204c020110035a800d660031b800c6a00319800c6203b1780ac5d026d680ab59026d580ab51026d1809b4500693410a490069140aa410025b80096d00a594009620265680295600a5340a94a00a5240894800a5180294500a5100294100e4e80293600a4b90f1220021980286501e1780585a0161580785200e1380a84d00e1300a84a0221240884802a1181284504a11003842022104038400120f80383a00e0d8048329e40b80182a006098de0220020780081d0031a800c660271780ac5d02715409c52002db800b6a002d9800b62026d5809b5503ad3809b4d0068f410a390068d409a310025b80096d00a594009620165680295602a5280294600a4f40993a00a4e40893800a4d80293500a4d00293100a4b90d1220021980286501e1780585a016158078520121380384a00e118048420120f80983d0120f00983a0220e4088380260d81283504a0d0048320220c4048309e00b80182a006098dc0220020780081d0165680295600a5340994a00a5180294500e4e80293600a4b90c1220161680585600a1340384a00a1180284500a1100383a00e0da7702e36c0880081e00207400d6e0035a809d69a2d5a000d6600358800d6100358000c6a00319809c5e02717400b6a002d9809b5e02ad7409b4e026d2409b4202ad068934000697409a5900695410a510025b80096d00a5940096200a5740395a00a5640895800a5580295500a550029510165280294600e4e80293600a4b90b122002198028650261781285d04a1700385a0221640385800e1580985500e150098520221440885001e1380584a016118078420120f80383a00e0d8048329d80b80182a006098d90220020780081d02716400c51002d6800b56026d380eb4d0025780095d00a5540095200e5280294603a4e80293600a4b90a122002158028550261380384a00e118098420120f80e83a03a0d8048329d40b80182a006098d80220020780081d02b17409c5a0271580ac55a2515000b6e002da800b66002d880ab5e02ad7409b4e026d3401a3d0428e401a3503a8c40096e0025b4029650025880995a00a5580a94a00a5180293d03a4e8029390224e00293600a4d40293400a4c40292e41c4880086600a1940785e0161680585601e1480484e00e128038460121080483e03a0f40483c03a0e8088390220e00e83604a0d4128340120c8088310120c27402e0060a8018263540880081e00207400b6a002d9801b5e006d7401b55026d4800a6e0029a800a6600298801a560069540fa4e0269280aa4602690801a3e0268f40096e0025b4029650025880595a00a5580b94a00a5180193e0064c80292e00a4b40292c00a4a402925016488029210224800086600a1940785e0161680585601e1480d84e02e12a7d04602e1080183e0060e8018360060c80582e0260b40582c0260a8088290220a00982602e0940c824016088088210160800081e00207401b5d026d6801b56006d5400a6e0029a800a6600298801a5e0069740fa4e02a9280aa4603a90801a3e0268f40096e0025b4029650025880995a00a5580b94a00a5180193e0064e40193200a4c50613000a4b40b92a00a4a40892800a4980292500a490029210021980286501e1780585a016158078520361380b84a9ec1180b8420060f80183a0060d80183201a0b80b82d01a0b00b82a0220a40882803a0980b82504a09006822022084068200020780081d002da800b66006d3801b4d006d140ab420029b800a6a00299800a6203a97809a5a0269580aa5200691801a450068f80aa3d0025b80096d00a5940096202e5680295600e528029460064f80193200a4b80292d00a4b00292900a4940392200a48408920002198028650321780b85aa081580b8520121380384a00e118048420060f80183a0060d80183200e0b80a82d00e0b00a82a0220a40882802a0980b82503609003822022084038200020780081d006d340ab4a006d1801b450029b800a6a00299800a6203a97809a5a0269580ea5200693801a4d0068f80aa3d0025b80096d00a5940096202e5680295602a528029460064f8019390064c8029314144c00292d02e4a8029290224a00292600a4940292400a4840086600a1940c85e02e16a8005602e1480484e00e128038460121080183e0060e8018360060c80482e02e0b40482c02e0a8088290220a00f82602e09412824012088088210120800081e00207400c5f00316c00c5a00315c00c5600314c00b5f002d7800b5b002d6800b57002d5800b53002d4807b4f01ed3807b4d00297c00a5b00295c00a5301e93c07a4b01e91c07a4301e8fc03a3d01e8ec04a3901e8dc03a3501e8cc04a3100257c0095b00255c0095300653c0794b00651c079430064fc0193d01e4ec069390064dc0193501e4cc069310064bc0c92b00649c0c92300217c0085b00215c0085300213c0284b01e1280284900a11c0284600a10c028410020fc0083d0020ec0083a0020e40083800a0dc0283600a0d4008330020c40282f00a0ac0282700a08c0281f00a0780181b00605c0281303204801a5c01a9400d95c00e5600595400e5428115c012560059540125400e94c0165100881800a05000c5f00317800c5b00316800c5700315800c5300314800b5f002d6c00b5a002d5c00b56002d4c05b4f016d3805b4d00297c00a5b00295c00a5301693c03a4d01692c04a4901691c03a4501690c04a410168fc05a3b0168dc05a3300257c0095b00255c0095300653c0194d01652c0594900651c0194501650c069410064fc0593b0064dc059330064be8212b00649e8012300217c0085b00215c0085300a13c0284d00212c0084900211c0084500210c0084100a0fc0283b00a0e40083700a0cc0283100a0bc0282b00a09c0282300a07c0181b00605c02813 18 262143 7 127 11 2047 22 4194303
def cc_19_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xdb0adb00db00da02da00d40cd400d381d301d281d280c49cc205bf0693d790078b0a8b008a028902848969b669806092559655805188275506c1038603800007 0x1f5b29c46c016d72bb35002a9b001a600065b00696000a1b2bf060af4d72bc05001f1a2bb464add15005b6c002d7004b540128e000a3401a4e000934ae80e0028340028d004c5c00657007c5e01316407c5201314404c50002d7800b5dae0d3807b49adcd0807b41ad897804a59ad494804a510129400aa3d02a8d40195e006566b41520065440a92a0064980285d00a154018194500440296c0225811312000a1900f8540225a00296400a5500286c0021700285400317c04c5e003176c235f016d76c035b01ed66be357016d56b935301ed4400b4f002d3400b4b002d1eb3345002d0c00a5f00297401a5b00696400a5700295400a5300294400a4f00292c04a4900291c00a430029040aa3f0128ec0aa370128cc0095f0025740195b00656400957002554009530025440094f00252c0194900251c009430025040193f0064ec019370064cc0192f0064ac0a92a00649c0192600248c0285f00a176b205b0221640285700a156b10530221440084f0021340084b00211c0284500210c0283f9a40ec028379000cc0282f02a0ac0282701208c0181f00606c0181900605c0181344804404b6001a980049680125800095cab05500594400edb004b600069b006a600025b00096801659000960002572ab15401314004a5000314004a50ab51b007c60ab115000b6c002da005b64002d8000b5caacd500cd6aabd59800c6e0331aaae46600318804c5e01317404b59012d4401b4d006d2403b45006d0401a5900694401a4d00692401a4500690401a3d0128e801a360068d40096e0125aaaa1660025880495a012564049580325580495201254404950032518049450165100193e0064f40192e0124b40285d00a1540284d02e1240284502e1040182901a0840281d03e0640281501204407c5e003176a835e01ed7400b4e01ed2400b42002d0404a5901294401a3d00e8d4019590065440285d00a1540181903a04407c5e00317400b5d012d6400b55002d4407b49002d0403a5d01296403a550129440195d006564019550065440285d022164028550221440181903a046a546c01f18011b6c00eda003b6401ed8001a3800e8d000c5f01f16c07c5a01f15ea745600314c00b5f002d7807b5b01ed6807b57a98d5800b53002d4804b4f012d3804b4d00297c04a5ba9095c00a5300693c04a4b01292407a4701290c04a410068fc01a3d0068ec01a3901e8dc03a350068cc01a3100257c0195b00655c0095300653c0194b0065240194700650c019410064fc0193d0064ec019390064dc019350064cc019310064bc0192b00649c0192300217c0e85b00a15c0085300a13c0284d01e12c0284700a1140784300a0fc0283d01e0ec0883900a0dc0283501e0cc0783100a0bc0e82b00a09c0482300607c0181b0060640181700604c0e81100317c05c5b01715c00c53002d7c04b5b012d5c00b53012d3c01b4b012d1c04b4300297c01a5b00695c00a5300693c01a4b00691c01a430068fc01a3b0068dc01a3300257c0095e01256c0495a01255c0995600254c0095201251c059460125140493f0124f80493d0064bc0192e0124b40085f02616c0285700214c0284f01612c0284701610c0283f0120ec028370120cc0182f0060ac0182700608c0281f00a0740481b0220640281700a054048130120440096ca705900794c0025200094400250003b6c006d8001a6c00e982a016c00a1b00b860 16 65535 7 127 11 2047 22 4194303
def cc_19_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xb3025882271a7134b8940bd2f1e20ef100748839421c804e3026f8437215b40acf16678032e1d4f90a48646979fc70cd624c3514e289a18441206b701c300c0402080002 0x1e130088480261100784000edb00db6000a5b0089600421b0058680161900886000317ede45bb7515c00c53002d7c0ab5b00ed5c00b5300ed3c0db4b00ed1c0db4300297c01a5b04296801a5700695800a5300693c01a4b00691c01a430068fc01a3e0068ec01a370068cc0da3200257c0295b00a55c0095300a53c0294b00a51c0294300a4fc0293b00e4e80293700a4d8019330064bc0192e0064ac0192700648c0192200217c0085e02216c0885a02215c1085600214c0085202213c0784e02212c0584a02211c0584602210c0784200a0fc0283e0060ec0183a0060dc018360060cc018320060bc0182e0060ac0182a00609c0182600608c0182200a07c0281e00e07400c5fba916ee745700314c00b5f02ad6c03b57002d4c03b4f036d2c03b47036d0c00a5f00696ee625a00695c01a5600294c01a4f00692c01a4700690c01a3f0068f801a3d0068dc01a350068ce9323200257c0095e00e56ee515a02a55ee415600254c0095203653ee214e00e52ee114a03651ee014600e50edf1420064dc019360064d40192f0064ba9312d00217e8505b00a15c0085300a13e6a04b00a11e4204300a0fc0383b00a0dc0d8330060bc0182b00609c0182300a07c0281d03606edc01900a05c0281500e04c2c01101e53000d6e0035b40cd6500358800c6603319400c5e0031740ab5d02ad5403b4d012d2403b45012d0401a4d00692401a4500690401a3d02a8e801a360068d40096e0025a8009660025880795e0325740795c01656805956a785540995401e5480794e0325340794c0265280494901252009946b685140994401e508049410125000193e0064f40192e02a4b40284d02e1240284502e104018294680840281da480640281504804404d6c0069b2d42600165a005964ad85100593400697801a5d00695403a5200e55ad7155002528009460164e8059360064b80392d0060a519021a440641001100edb001a6cb4c98004968016592b5154016510019340164d0039240064d005924b50db2d33600069b005968016592b4154016510059240135b007c5c00314000b5c002d4001b6c006d8001a6c00e9800596400317400c5900315400c51002d7404b59002d5400b5100697401a5900e95401a51006574019590065540195100a1740885900a1540885100606518011a805b00095c01e5500794c002512ce01800a0500cd6e0035b400c6e0031b400c5e03316400c52003146d836e00edb6d636c012da403b65b54d8804b61012d800ab4d02ad1401a6e0069b401a6c0069a401a65b4898801a6101a98001a3d02a8e801a360068d6d116eb405b6cf16c0165a8049690125a005966a7c59405964b34588049610125800095e0025740095c00256800956b10556b31540025480794eabc536a714c01652805946a745140594401e5080193e0064f40192e02a4b40286d02e1a40286502e184018294580840281da40064028150380440595c01256011954012542a514c01651003d6e0035b6cb46d00f1a403c6503318400b6e002db400b5e00ed6400b52002d4404b4a00ed1801a6d0069a401a6500298401a3d00e8e801a360068d40396e0125b41196c0025780095a00255800952a905380494a026518049420064f80193d0064b80392d00a1b40386900a1940b8610060a40f82100a0740f81900a0540481102b1680ac56002d780ab5a02ad5800b52006d3804b4a006d1801b4200e92403a410068f401a390068d401a310064f4019390064d40193100e4a80192600a0f40883900a0d4088310060640f81102b5a80ad660031b803c6a02b19800c6201317803c5d002db800b62012d6803b5900ed5803b5100ed1803b4500693401a4900691401a410068f403a3a0068d801a350025b80496a02a598009620065780495a0165580495200e51804945b245100193e0064f40192e00e4b40284d02e1240284500e1040182903e0840281d03e0640281501204400d6e02b5a803d660035880ac6a02b19803c5e01317404b6a00ed9803b5e00ed7403b4e00ed2404b4200ed0404b4000697401a5900695401a510068f403a3a0068d801a350068d00096e0125a80a9660025880395e0125740c95c01e5380494a006518049420064f80193d0064b80392d00a1740385900a1540b85100e0e4048310060a40f82100a0740f81900a0540481100317c00c5b00315c00c53002d7c00b5b002d5c00b53012d3c04b4b012d1c04b4300297c00a5b00295c00a5300693c01a4b00691c01a430068fc01a3b0128e801a370068d800a3300255c009560125540494f01e5380494b01252804947016518049430125080493f0124f80493d0064bc0192e0124b40085f00216c0085700214c0284f03e12c0284703e10c0283f0120ec028370120cc0182f0060ac0182900609c0182301a0840281f00a0740481b0220640281700a054048130120440095c01256000954002542ad14c01651004d60012d8006a600125a004960002572ac14ca6c5100a92c0135b800d6db151b40cc69a7d1940cc61003176c4455002db401b69002d9400b61012d6400b510029b401a6900299400a6100696400a510068f404a3a0068d801a350025b80096d0025b00095e002568049590125600095200254400950aa85380494aa68518049420064f80193d0064b80492d02a4b00286d02e1a40286502e1840085d00a1540182901a0840281d03e0640281501204407c6c01316000c50b04da005b64ae0d52bd344b051b007c60016d92ab354016d72bc350 17 131071 7 127 11 2047 22 4194303
def cc_19_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x94a0249928fa5a14558441a11008361e0c0382022078181a0a020979cd9bdd367af99b8666e01968a5b54d47cb4aee12a034a6050bbc3992cc5c12793c92181ab3c4943083440041 0x4c5e00317407b5901ed46fe25e01297400a4e01292400a4200290401a3a00e8d8019590065440285d00a1540181903e04404c5e00317403b5d01ed6403b5501ed4400a5d01296400a5500294404a490029040195d006564019550065440285d022164028550221440181903e04400c5f01f16eff45700314c00b5f012d6c04b5a012d5efd356002d4c04b4f01ed3801b4b012d1c04b43012d0800a5f00297804a5b01296804a57bf095800a5300294801a4f00693801a4b00692804a4700e91801a4300690804a3f0128f804a3d00257c0195b00655c0095300653c0194b00651c019430064fc0193b0064e4019370064cc019310064bc0192d0064ac0192900649c0192500648c0192100217c0f85b00a15c0085300a13c0e84b00a11c0784300a0fc0283d0120ec0283700a0d40483300a0bc0282d0120ac0882900a09c0282501208c0482100607c0181b0060640181700604c0f8110025b2f51640124f0009380024d0009300171b001c600069b005a60be45b00286c02e1800494c01a4e00693001f18000b6001a9800396801a5800095cbd05500493c00297006c5000294000b6c012da000b64002d82f5358002d4003a6c036982f42540031bafa46abe119800c6200717805c5a00715801c52bdcdaaf636601ed7807b5201ad3806b4d00697406a5a00695801a5500693401a4900691401a410068e401a310025b80696abcc598009620065780195d0365380694d0125300d93e00e4e80693900e4e00693201a4c4069300064b80692d00a1340b84900a1140b84100a0f4028350060a40682100a0740e81900a0540681100317c07c5b02b15c00c53002d7c00b5e00ed6c0ab5a00ed5c03b56002d4c00b52006d3c01b4e00ed2c04b4a006d1c01b46006d0c01b4200297c03a5b02a96803a5700e95800a5300e93c03a4e00e92c01a4700e90c07a4200e8fc03a3e00e8f40095f00656c0195700254c0194f00652c0194700650c0193f0064f40193b0064e4019370064d4019330064c40192f0064ac0192900649c019230064840085f02a16c0285700214c0284f03a12c0284701e10c0283f00a0f40383b00e0e40283700a0d4038330220c40282f00a0b40382b00a09c0282500e08c0181f00606c0181700604c00c5f01716c05c5700314c00b5f026d6c09b57002d4c05b4f016d2c05b47016d0c00a5f01696c05a5700294c01a4700691801a450168fc05a3b0168dc05a3300257c0695b01a568069570265580095300653c0194e0065340693f01a4ec0693701a4cc01927006498009250024900085f02616c0285700214c0284f01612c0284701610c0283f03a0ec0283703a0cc0282f0160ac0c82900a09c058230160840281f01a06c0281701a04c0893800a4d00483c0220e00a8340120c2ee46c01f18001a6c01a9800896800a5900e86c00e1a00386402218000c5f01f16c0ec5700314c00b5fbbcd6eed357002d4c07b4f03ad2c0eb4701ed0c00a5f00696c01a5700294c01a4f00692c01a4700690c01a3f0068ec01a370068cc0095f00a56c0895a00a55c0295600254c0294f00a5380194b00a51c0294301e5080293f00a4ec0893a00a4dc0293600a4cc0192f0064b80192b00649c019230064880085f0021780885b0221680885703a158008530021480184f0061380184b0061280284700a118018430061080883f0120f80883b00e0e80883700e0d8088330120c80182f0060b80182b0060a801827006098018230060880281f00a0780681d00317c07c5bcc515c00c53002d7f2f35bc88d5c00b5301ed3f2034bc7cd1c07b4300297c01a5b00695c00a5300693c01a4d00692ef024a00691c01a4600691401a3f0068ec01a370068cc0095f0025780695bc7856b1b157c20558009530025480194f0065380194dc044fefb13e01a4eedf13abc84def113601a4ce941320064bc0192ebc04b40085fa1816c0285700214c0284f03a12c0284701e10c0283f7e40ec028377300cc0182f0060ac0182900609c0182346c0840281f00a0740e81bbb00640281700a0540681313404400d6e0035b40cd6500358800c6603319400c5e00317403b5d00ed5403b4d012d2403b45012d0400a6a00299801a4d00692401a4500690401a3e0068f401a3502a8c80096e0025a8009660025880795e0165680595601e5480794e02a5340794c0265280394900e5200994602a5140994401e5080394100e500019360064d40192e02a4b40284d02e1240284502e1040281db780640281502a04403b6c0165a00596400f5b00cd6e0035b400c6e0031b400c5e03316400c520031440ab6e00edb403b6c012da403b65ba4d8804b61036d8003b4d00ed1401a6d0069a401a6500698400a5a00295801a3e0068f401a3502a8cae816e02a5b40d96c0165a80396900e5a00596602a5940596402a5880396100e5800095e002568009560025480794e0165280594601e508019360064d40192e02a4b40286d02e1a40286502e1840281db740640281502a04400c5f00316c00c5700314c00b5f002d6c00b57002d4c03b4f02ad2c03b4702ad0c00a5f00297800a5d00296c00a5701a95400a5300294806a4f00e92c06a4a01a91c09a4600e90c01a370068d801a3500255c009560065540694f01a52c0694701a50c0693f0124f80693d0024ec0393701a4d4069330124c80092f0024b40692b0124a800927002498009250024900092300217c0085b00215c0085300a13c1084b00a11c1084300a0fc0383b00a0dc0a83300a0bc0682b0420a40282700e08c0682100a07c0681b00a05c0681300317c00c5b00315c00c53002d7c00b5b002d5c00b5300ed3c03b4b00ed1c03b4300297c00a5b00295c00a5300693c01a4b00691c01a430068fc00a3b0068dc01a3300255c0095600e5540394f01e5380394b00e528039470165180394300e5080393700e4d8039350064bc0192e00e4b40085f00216c0085700214c0284f04212c0284704210c0283f00e0ec0283700e0cc0182f0060ac0182700608c0281f00a0740381b0220640281700a0540381300e04400c5f00f17800c5d02ad7c05b5d02ad6c07b5902ad5c05b5502ad4c07b51002d3c00b4b002d1c00b4300297c00a5d00296c00a5900695c01a5500294c00a5100293c00a4d00292c00a4700e91400a4300e8fc0aa3b00e8dc0aa3300257c0095d00656c0195900255c0095500254c0095100253c0094b0065240094700250c009410064fc0193b0064dc019330064bc0092b00649c0192300a17c0285d02a16c0885900a15c0285502a14c0885100213c0084b00211c0084300a0fe6b03b00a0de4303300a0bc0382b00a09c0a82300607c0181b00605c0181301f17800c5d002d7403b59002d5400b5101ed2400b4100e97404a5900e95404a5100e8f403a3500657401959006554019510025340194500a1740885900a1540885100317c07c5b01f15c00c53002d7c00b5e01ed6c07b5a01ed5ee3356002d4c00b5200ed3c03b4e00ed3400a5f02a96c03a5700294c03a4f00e93407a4b00e91c03a4500690c01a3f0068f407a3b0128e401a370068d401a330068c40095f00656c0195700254c0194f00652c0194900651c019430065040193f0064f40193b0064e4019370064d4019330064c40192f0064ac0192700648c0085f03a16c0285700214c0284f01e12c0284701e10c0283f00a0f40783b0220e40283700a0d40783301e0c40282f00e0ac0282703608c0181f00606c0181700604c00c5f01716c05c5700314c00b5f00ed6c03b57002d4c03b4f00ed2c01b4700ed0c00a5f00696c06a5a00695c01a5600294c01a4f00692c01a4700690c01a3f0068ec01a370068cc0095f0025780395b00e5680395702655800953002548039470165180394500e4dc0393600e4d40192f0064b80392d00217c0985b00a15c0085300a13c0584b00a11c0584300a0fc0383b00a0dc038330060bc0182b00609c0182300a07c0281d00e06c0881900a05c0281500e04c0381100317c00c5e01716c09c5a01715c05c5600314c00c52002d7c05b5b016d5c00b5300ed3c03b4e00ed3400a5f02696c03a5700294c01a4f00693401a4b00692401a4700691405a4301290403a3f00e8f401a3b00e8dc03a350168cc0095f00656c0995a00655c0195600254c0194f0065340194b00652401947006514019430065040193f0064ec019390064dc019330064c40192f0064ac0192700648c0085f02616c0285700214c0284f00a1340584b0161240284700a114058430221040283f0160ec028370160cc0282f00e0ac0282703608c0181f00606c0181700604c00c5f01f16c07c5700314c00b5f00ed6c03b57002d4c01b4f00ed2c03b4700ed0c00a5f00696c01a5700294c01a4f00692c01a4700690c01a3f0068ec01a370068cc0095f0025780395b00e5680395702a558009530025480394f01e5380394d00e4dc0393600e4d40192f0064b80392d00217c0a85b00a15c0085300a13c0784b00a11c0784300a0fc0383b00a0dc038330060bc0182b00609c0182300a07c0281d00e06c0881900a05c0281500e04c03811 18 262143 7 127 11 2047 22 4194303
def cc_19_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xa445a1069c8981377e067d817b847a82758a75807580748274806e8c6e016d816d806d016d005f1c5c8559862e572a87258a2580248223821f09043604000008 0xc5f00316c00c5700314c00b5f002d6c00b57002d4c07b4f01ed2c07b4701ed0c00a5f00296c00a5700294c01a4f00692c06a4a00691c01a4600290c01a3f0068ec01a370068cc009570025580695501a53c0794e01a5340693f0124f80693b00e4e80693700e4d8069330124c80192f0064b80692d00217c0085b00215c0085300a13c0784b00a11c0784300a0fc0e83b00a0dc0e8330060bc0182b0060a40182700608c0682100a07c0281d01a06c0881900a05c0281501a04c068110025700495800255000950c144f00393401b58007c6001a9800696801a5800095cc104f2f41340264b006d6e0035b400c6d0071a400c6500318407c590031471d36d036da6f8365036d8400b5dc70d5400a6d0069a400a6500298401a5900294401a4d01a92801a460069140096e0025b40096c0025780095a01a56406958002548009510025400194e0065370213e01a4eaf313601a4c80192e01a4b40992c00a1b40b86900a1940b861002174028550060a40682100a0740e81900a054068110131b006c580031431926800e9930e254c549131936c012d8003a64c0c95003a5cc5094004d6cbd51b009b6c006d8003a5cc4c9400196c01a5800286cc5c1831525cc5014004b68c4cd930d35400e9b000a5c01a95007a4c002910069280024931202800a09007b5c00657000a3401317806c5901314806c510131431035e01ed670f35201ed4407b5000297800a5dc3893804a49c3490804a410268e809a3600657801959c30548019510264e80193600a174028550060651e01100a5b0089604744800286403a1500896800a5900295400a1b00085c00a15000c5f01b17800c5d002d7c00b5d006d6c01b59002d5c00b55002d4c00b51002d3c00b4b01ed2400b47002d0c00b41c6897c03a5dc6096c04a59c5895c03a55c4494c04a5100293c00a4d00292c00a47c2c91400a4301e8fc09a3b0268dc07a3300257c0095d00656c0195900255c0095500254c0095100253c0094b0065240094700250c009410064fc0193b0264e8019370064d8009330064bc0192b00649c0192300a17c0285dc2816c0885900a15c02855c2414c0885100213c0084d00212c0084700a1140084300a0fc0983b00a0dc0783300a0bdfa02b00a09dcf02300607c0181b0060640181700604d1c01101f18006a6001a5a0069600025730415400e4d005c6c01f18001a6c01a9800096c0025a0039640025800095cc0c55004c5001ed4000c5001ed430536c012d83043540029b000a6800e99000a60002973032540371ab0746601f17807c52002db80db6ac18d9800b62006d7801b5a016d5801b5201ad3806b4d00697406a5a00695801a5500692401a410068f401a390068d401a310025b80696ac08598009620065780195d01a5280694901a5200d946012508069410125000d93601a4d4039340064b80692d00a1340284500a0f40b83900a0d40b8310060a40682100a0740e81900a05406811c00db004b600469b004a6800e99004a6000693003a44 16 65535 7 127 11 2047 22 4194303
def cc_19_25 : Nat → List (Nat × Nat) := unpackCursorV4 0x80e05e5bc7012d9fc15e13d6c185133d1c514681116083b34cc74b31018acaf2b0048e3c22a1c8a8020a407e881f6087c821e22076051ce1468961a200650710520331c06ac40035 0x175b00dd6e0035b409c6e0171b405c6c01f1a405c65cfd18807c6103318000b6e002db400b5e036d6400b52002d4405b4a016d1801a6d0069a401a6500698400a5a00295801a4e00693401a4502690b3e16e0265b40c96c00e5a80596900e5a00396602659403964026588059610165800095e00256800956002548019460065140493e00e4e8039360124c80192e0264b40286d02e1a40286502e1840281dcd40640281502604400c5f00316c00c5700314c00b5f002d6c00b57002d4c09b4f016d2c05b47026d0c00a5f00297800a5d00296c00a5701a95400a5300294801a4700691801a4501a8fc05a3b01a8e806a3702a8d805a3300255c009560065540694f01e5380694d00252c0594701a5140694301a5080693f01a4ec0693701a4cc0092f0024b40692b01a4a800927002498009250024900092300217c0085b00215c0085300a13c0584b00a11c0984300a0fc1083b00a0dc1083300a0bc0682b0420a40282701608c0682100a07c0681b00a05c0681300317c00c5b00315c00c53002d7c00b5b002d5c00b53016d3c05b4b016d1c05b4300297c00a5b00295c00a5300693c00a4b00691c01a430068fc01a3b0068dc01a3300255c0095601655405947016518059450164fc0493e0164ec0393a0164dc039360164cc049320064bc0192e0164b40085f00216c0085700214c0284f01612c0284701610c0283f0420ec028370420cc0182f0060ac0182700608c0281f00a0740581b0220640281700a0540581301604400c5f01717800c5d002d7c00b5d002d6c00b59006d5c01b55002d4c00b51002d3c00b4d002d2c00b47016d1400b4302697c03a5d02696c04a5902695c03a5502694c04a5100293c00a4b00291c00a430268fc05a3b0168dc09a3300257c0095d00656c0195900255c0095500254c0095100253c0094b0065240094700250c009410064fc0093b0064dc019330064bc0192b00649c0192300a17c0285d02616c0885900a15c0285502614c0885100213c0084b00211c0084300a0fc0583b00a0dc0983300a0bdfc02b00a09dd202300607c0181b00605c0181301317800c5d016d7403b59016d5403b5100297404a5900295400a5101292400a410128e805a3600657401959006554019510025340194500a1740885900a1540885100317c09c5b01715c00c53002d7c04b5b012d5c00b53012d3c04b4b012d2804b47016d1801b4300297c00a5e01296c04a5a01295f3925600294c00a5201293c03a4e00692c01a4a00691c01a4600690c01a420128fc04a3e0128f40095f00656c0195700254c0194f00652c0194700650c0193f0064ec019390064dc019330064c40192f0064b40192b0064a401927006494019230064840085f03e16c0285700214c0284f01612c0284703210c0283f0120ec028370120cc0282f00a0b40482b0220a40282700a094048230120840181f00606c0181700604c00c5f02716c05c5700314c00b5f002d7803b5b02ad6803b5700ed5800b53002d4801b4f006d3801b4b006d2801b47006d1803b43012d0800a5f00e96c03a5700294c01a4f00e92c05a4a00e91c03a4600e90c03a3f00e8f803a3d00257c0195b02a568019570065580095300653c0194b00651c019430064fc0193d0064ec019390064dc019350064cc019310064bc0192b0064a40192700648c0192100217c0a85b00a15c0085300a13c0584b00a11c0c84300a0fc0283d00e0ec0383900a0dc0283500e0cc0883100a0bc0382b00a09c0382300607c0181b00605c018130120f00883802a0d0048300171b00cc6000a5b0089600421b00386800e1900886000317c09c5b01715c00c53002d7f3635bcd4d5c00b53032d3c05b4b016d1c0cb4300297c01a5b04296801a5700695800a5300693c01a4e00692c01a4700690c0ca420068fc01a3b0068dc01a3300257c0295b00a55c0095300a53c0294b0165280294700a5180194300a4fc0293b00a4dc029330064bc0192e0064ac0192700648c0192200217c0085e02216c0885a02215c1085600214c0085200a13c0284e00612c0184a00611c0184600610c018420220fc0483e0220ec0383a0220dc038360220cc048320060bc0182e0060ac0182a00609c0182600608c0182200a07c0281e01607400c5f02716c05c5700314c00b5fd00d6f3d357002d4c0cb4f016d2c05b47032d0c00a5f00696f3c25a00695c01a5600294c01a4f00693801a4d00691c01a4500690ef02420068fc01a3b0068dc01a3300257c0095e01656f3b15a02655f3a15600254c0095200651c019460065140c93fce04f80593bb844e80c937cdc4d805933a884c80192f0064baf012d00217e8705b00a15c0085300a13c0584b00a11c0c84300a0fdfb03b00a0ddd10330060bc0182b00609c0182300a07c0281d03206f3401900a05c0281501604c6f01100e5b00496804659003960c004f0039340175b800d6d0031b800c6d00317805c5900314800c51cc8db405b69016d940db6101ed3405b450069b401a6900699400a6100693405a4a00691801a450165b80796d0465b00095e002568009560025480194e006536ff13e01e4e80a93601e4c80192e0164b40286d0161a40286502e1840182903a0840281d03a0640281501e0440493c0031b800c6d03719400c6202716809c56002d980db6501ed7805b5a016d5807b52002d3800b4d00697409a5a00695801a550068f401a390068d401a310025b80096a002598009620065780195d0125380d94d0125300394a00e51af714502a510049420124f80d93d0124f00a93a01a4e40693802a4db3013502a4d00493201a4c4049300064b80992d00a0f40b83900a0d40b8310060a52402100a076ef01900a0545d01101f1b001a6cca89800396800e5931015400e4d001a4e00693401a450169080095a00255805946cb45140393a00e4d80192e0164b40182948c086ee01916c04405c6c0069b32926000e5a003964c3c5500194400e4d00393400e4900194400e4932a46cca518001a6c00e5a003964c305500393400e49006d6c01317000c5000297000a500071b001c600069b005a6000e59000c5d00316400c5500314401b5d006d6403b55006d4400a5d01296400a550029440195d006564019550065440285d0221640285502214401819488046f916c002570049540124f000934c90060028140375b800d6dcb91b805c6dcb11b007c690171972b46201f18407c60002db800b6d002d780db59002d4800b51026d2809b460069b801a6d0069b001a690069972826200698406a6000693409a4a00691801a45c9c5bb2616dc945b00396a01a5a40396800e59af816500e5932316201a584069600025780095d0025700095a00255b1c155c2c550009520065380194d0124fb0713dbf44f00393a00e4daf613500e4d0049320064b80992d00a1b40b86900a1940b8610060a52002100a076ed01900a05459011026d6809b56016d3805b4200297809a5a02695800a5200693801a4a00691801a420068f803a3a0068d801a32016528019460064b4019290064940192100a0b40882900a094088210060640e8110035b800d620271a809c6601717807c5d01715405c52002db805b6a026d9800b62016d5805b5501ed3805b4d00697405a5a00695801a550068f401a390068d401a310025b80796a026598009620065780195d0065380394a00e518049420164d807935c844d00192e0164b40283d02e0e4028350160c40182903a0840281d03a0640281501e04400d6e0275a805d6600358807c6a01719805c5e01717409b6a026d9805b5e01ed7405b4e016d2405b4201ed0407b4000697401a5900695401a5100693405a4a00691801a450069100096e01e5a8099660025880595e01e5740d95c0065380194d0124f80393a0064d8049320064b80592d00a1740585900a1540b851016124078410060a40e82100a0740e81900a05407811 18 262143 7 127 11 2047 22 4194303
def cc_19_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xc10170204bfa1ed2d8ab52e8ebd9a52e54a98d8f60cd378d4dbe4a679017e405ca5d4f474fc811fbf3d358cd4f289587acf1de1874861d20070091c0006c871153c1dcf006e00003 0x35f34400a5b00896000a1900e85400a5500294400213002844d74d100896800a5900295400a1b00085c00a15000c5f01317800c5d002d7c00b5d01ed6c03b59002d5c00b55002d4c00b51002d3c00b4b01ed2400b47002d0c00b4100297c00a5d01296c04a5900295c00a5500294c00a5100293c00a4b01292400a4700290c00a4101e8fc0aa3d0128ec09a3a0268dc09a3602a8d7642340028cc0195f0065776215b01a564019570065576015301a5440094f0025340094b00251c0194500250c0193f0264ec0193701e4cc0192f02a4ac0192701248c0285f00a1775e05b0221640285700a1575c0530221440084f0021340084b00211c0284500210c0283f0260ec0283701e0cc0282f02a0ac0282701208c0281f00606c018174ec04c00c5f01f16c07c5a01715c0ac5600314c00b5f002d7803b5b00ed6803b5702ad5800b53002d4803b4f012d3803b4d00297c03a5b00e95c00a5300e92c05a4a00e92403a4700e91803a4300e90403a3700e8d803a3500257c0a95b00655c0095300653c0594b00651c079430064fc0193d00e4ec069390064dc0193500e4cc039310064bc0392b00649c0392300217c0a85b00a15c0085300a13c0584b00a11c0784300a0fc0283d00e0ec0883900a0dc0283500e0cc0383100a0bc0382b00a09c0382300a07c0181b00605c0c81300317c03c5b00f15c00c53002d7c03b5b00ed5c00b5300ed1c03b4600ed175734400297c04a5b01296804a5702a95800a5300e91c03a4600291400a4400e8fc03a3e0128f40095f02a56c0195700254c0194f00e52c0194700e50c0193f00e4ec0193700e4cc0192f0124ac0192701248c0085f02a16c0285700214c0284f00e12c0284700e10c0283f00e0ec0283700e0cc0282f0120ac0282701208c0281f00606c0181703204c00c5f01716c05c5700314c00b5f012d6c04b5a00ed5c09b56002d4c03b4f016d3803b4d00ed1c03b45012d0c04b4200297c00a5e01296c04a5a01295c09a5600294c00a5200e91c03a4600e91404a3f0128f804a3d00257c0995b00655c0095300653c0594b00651c059430064fc0393b0064dc049330064bc0192d0124ac0692900649c0192501248c0492100217c0985b00a15c0085300a13c0584b00a11c0584300a0fc0383b00a0dc0483300a0bc0282d0120ac0882900a09c0282501208c0482100a07c0181b00605c0d813002d3c03b4b00ed1c00b4300293c04a4b01292804a4702691800a4300e8fc03a3e0128f40094f02652c0194700250c0193f00e4ec0193700e4cc0192f0124ac0192701248c0084f02612c0284700210c0283f00e0ec0283700e0cc0282f0120ac0282701208c0281f00606c0181703204c00c5f01716c05c5700314c00b5f012d6c04b57002d4c04b47016d1804b45d5cd1000a5f01296c04a5a01295c09a5600294c04a4f01693804a4d0128dc04a360028d400a3400257c0995b00655c0095300653c0594b00651c059430064fc0493b0064dc049330064bc0492b00649c0492300217c0985b00a15c0085300a13c0584b00a11c0584300a0fc0483b00a0dc0483300a0bc0482b00a09c0482300a07c0181b00605c0c81300317c07c5b03315c00c53002d7c04b5b036d5c00b5301ed3c04b4b032d1c01b4300297c01a5b01a96801a5700695800a5300693c01a4e00692c01a4700690c06a420068fc01a3e0068ec01a370068cc04a3200257c0095e01a56c0695a01a55c0c95600254c0095200653c0194e00652c0194a00651c0194601a50c039420064fc0193e0064ec0193a0064dc019360124cc049320064bc0192e0124b40085f04216c0285700214c0284f03212c0284701e10c0283f0360ec028370120cc0182f00a0b40182b00609c0182500608c0281f00a0740681b0220640281700a0540681301a04400c5f01f16c0ec5700314c00b5f012d6c0fb57002d4c07b4f012d2c0eb4700ad0c00a5f02e96c01a5700294c01a4f02e92c01a4701e90c01a3f02e8ec01a370128cc0095f00a56c0895a00a55c0295600254c0294f00a5380294b00a51c0294301e5080293f00a4f80293b00a4dc029330124c80292f0064ac0192a00649c0192600a48c0085f0021780885b0221680885703a158008530021480284f00a1380284b00a1280284700a1180784300e1080283f00a0f80283b00a0e80283700a0d8048330120c80882f01a0b80182b0060a8018270060980882301a0880281f00a0780481d00317c07c5bdf915c00c53002d7c04b5bdf4d5c00b5301ed3f5934d012d2f5634adecd1f79346ddcd176934400297c00a5e01296f6725ad9495f5b25600294c00a5201e93f5a24ed6493404a3fd608fb5623d00257f4d15b00655c0095300653c0c94b00651c079430064fc0d93b0064dc049330064bc0192d0324af5512900649c0192501248e9412100217e8805b00a15c0085300a13c0e84b00a11c0784300a0fc0f83b00a0dc0483300a0bc0282d03a0af5402900a09c0282501208d9302100a07c0181b00605d300130035a800d660031b800c6a00319800c620331780ac5d026d680ab59026d580ab51026d1809b450029b800a6d00699400a6202696801a560069340aa4a00692406a4800691801a4500691001a4100e8e801a360025980196501e5780595a0165580795200e5380a94d00e5300a94a01a5240694802a518119450465100394201a504039400124f80393a00e4d8049320024b80092d00a1340b84900a1140a8410060a52e02100a0774801900a054de0110031a800c660271780ac5d02715409c52002db800b6a002d9800b62026d5809b55032d3809b4d0029b800a6d00699400a6201696801a5602a92801a460068f409a3a0068e406a380068d801a350068d001a310025980196501e5780595a016558079520125380394a00e518049420124f80993d0124f00993a01a4e4069380264d8119350464d00493201a4c4049300024b80092d00a0f40b83900a0d4098310060a52c02100a0774701900a054dc01101696801a5600693409a4a00691801a4500e8e801a36016568059560065340394a006518019450065100393a00e4d80092e0024b4018294ac0874601936c04400d6e0035a809d69d415a000d6600358800d6100358000c6a00319809c5e02717400b6a002d9809b5e02ad7409b4e026d2409b4202ad074e3400029b800a6d00699400a6200697403a5a00696406a5800695801a5500695001a5101692801a4600e8e801a36002598019650265781195d0465700395a01a5640395800e5580995500e5500995201a5440695001e5380594a016518079420124f80393a00e4d8049320024b80092d00a1740985900a1540b8510060a52a02100a0774501900a054d901102716400c51002d6800b56026d380cb4d00297800a5d00695400a5200e92801a460328e801a36002558019550265380394a00e518099420124f80c93a0324d8049320024b80092d0060a52902100a0774401900a054d801102b17409c5a0271580ac55d3915000b6e002da800b66002d880ab5e02ad7409b4e026d3400a6e0029b401a6500298809a5a0069580aa4a00691801a3d0328e801a3901a8e001a360068d401a340068c4009660065940795e0165680595601e5480494e00e528039460125080493e0324f40493c0324e80693901a4e00c9360464d4119340124c8069310124c00092e0024b40283d02e0e40283502e0c4018294980840281dd0c0640281535404400c5f00316c00c5a00315c00c5600314c00b5f002d7800b5b002d6800b57002d5800b53002d4806b4f01ad3806b4d00297c00a5b00295c00a5301e93c07a4b01e91c07a4301e8fc03a3d01e8ec04a3901e8dc03a3501e8cc04a3100257c0095b00255c0095300253c0194b01e5280194900651c0194600650c019410024fc0093d0024ec0093a0024e4009380064dc019360064d4009330024c40192f0064ac0192700648c0085f00216c0085700214c0284f01e12c0284701e10c0283f00a0f40783b0220e40283700a0d40783301e0c40282f03a0ac0282703a08c0181f00606c0181900605c0181303a04400c5f00317800c5b00316800c5700315800c5300314800b5f002d6c00b5a002d5c00b56002d4c05b4f016d3805b4d00297c00a5b00295c00a5301693c03a4d01692c04a4901691c03a4501690c04a410168fc05a3b0168dc05a3300257c0095b00255c0095300653c0194d00252c0094900251c0094500250c009410064fc0193b0064e4009370064cc019310064bc0192b00649c0192300217c0085b00215c0085300a13c0284d01612c0584900a11c0284501610c0884100a0fc0583b00a0dc0583300a0bdfe02b00a09dd402300607c0181b00605c0181300317c00c5b00315c00c53002d7c00b5b002d6800b57002d5800b53012d3c04b4b012d1c04b4300297c00a5e00296c00a5a00295c00a5600294c00a5201293c07a4e01292c04a4a01291c05a4601290c04a420128fc04a3e0128f40095f00256c0095700254c0194f00652c0194700650c0093f0064ec0493a0064e4019370064d8019330064c40092f0024b40092b0024a8009290024a0019270064980192500248c0092100217c0085b00215c0085300a13c0f84b00a11c0f84300a0fc0483b00a0dc0483300a0bc0282d0120ac0882900a09c0282501208c0482100607c0181b0060640181700604c0f81100317c00c5b00315c00c53002d7c00b5e002d6c00b5a002d5c00b56002d4c00b5200ed3c03b4e00ed2c05b4a00ed1c03b4600ed0c07b4200297c00a5b00296800a5700295800a5300e93c03a4b00e91c03a4300e8fc03a3e00e8f40095f00256c0095700254c0194f00652c0194700650c0193f0064f40093b0024e4009370024d4009330024c40192f0064ac0192900249c019230064840085f00216c0085700214c0284f9b412c0284791410c0283f00a0f40383b00e0e40283700a0d4038330220c40282f00e0ac0282700e08c0181f00606c0181700604c06a480069100384c0221201084400e10006a380068d00483c0220e0108340120c3465680035834434000a570089500421700385800e15008850d111500893800a4d00483c0220e0108340120c000c5f00316c00c5700314c00b5f002d6c00b57002d4f4834fd1cd2f45347d0cd0c00a5f00296c00a5700294c01a4f00692c01a4700690c01a3f0068ec01a370068cc0095f00256c0095a00255c0095600254c0294f00a52c0294700a50c0293f00a4ec0293700a4cc0192f0064b80092b00649c019230064880085f0021780085b00216800857002158008530021480884f01e1380884b016128088470161180884301e1080883f0120f80883b00e0e80883700e0d8088330120c80082f0020b80082b0020a801827006098008230020880281f00a0780681d00317c00c5b00315c00c53002d7c00b5b002d5c00b53d48d3f5134bd3cd1f4d34300297c00a5e00297400a5700695400a5300294801a4f00692f3c24a00691c01a4600690c01a3f0068eee623a0068dc01a360068cc009570025580195504653f4c14e01a52f3b14a04651f4b14601a50f1e1420464ff4a13e01a4eee513a0464df4913601a4cec61320024bc0092e0024b40085f00216c0085700214c0284f9b012c0284791010c0283f7f40ec0283774c0cc0182f0060ac0182900609c018234940840281f00a0741081bd080640281700a0540681335004400c6e0031b40dc6500318805c5a01715800b66036d9407b5e016d6805b5601ed4800b4e002d3400a6a00299801a5e00697401a5502694801a3d0068e401a350068c40096e0025a800966002588019560065540494e00e528039460125080493e0264f40493c0264e8059390164e00a9360264d40a9340124c8059310124c00192e0264b40283d02e0e40283502e0c40281dcd80640281502604405c6c00e5a003964 18 262143 7 127 11 2047 22 4194303
def cc_19_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xe0176a4bb147d69c1aa554c3223754f7c872d239405c902e40171c0b3ca59c04cd025cd3ae6015340a9804cd0214a4e44c4f461e13082dc125e0881030281010010e0001 0x175b800d6d0031b800c6d00317805c5900314800c5100314003b6d012da403b65002d8407b4d016d2805b46016d1405b440169b807a6d02a9b000a5e00296800a5600294805a4e01e9340aa4c0168f805a3d0065b4059690065940c9610064b40c9290064940792100a1b40586900a1940e86100a0b40e82900a0940782100f5b800d6d0171b403c6900f19400c61002db800b6d002d7803b59002d4800b51002d4003b4d012d2803b4600ed1403b4400e9b804a6d0269b000a5e00296800a5600294803a4e00e93403a3e0128f409a3c0065b4039690065940d9610064b40d9290064940492100a1b40386900a1940f86100a0b40f82900a0940482100317809c5a02715800c52002d7807b5a016d5800b5200ed3803b4d00ed2803b4900ed1803b4500ed0803b4100297804a5a00e95800a5200e93803a4d01292803a4900e91803a4501290803a4100e8f803a3d0128e803a3900e8d803a3500e8d004a3200e8c404a3000653406949006514069410064f4059390064d4079310064b4039290064940492100a1340884900a1140884100a0f40583900a0d40783100a0b40382900a094048210035b809d6a00f59800d620031b807c6a01719800c6200f17804c5d002db804b6a00ed9800b6200ed7803b5d00ed3803b4d00ed3004b4a00ed2404b480029b804a6a02699800a6200e97804a5ddf097003a4e00e93403a3e0128f40195d00e564019550325440194d0165240194501e5040193d00e4e4019350124c40192d0324a4019250124840285d00e1640285503a1440284d0161240284501e1040283d00e0e4028350120c40282d03a0a40282501208400b4f026d2c09b47002d0c00a4f01692c05a4700290c04a3f0128ec04a3a00e8dc03a3600e8cc0094f02652c0194700250c0193f0324ec019370324cc0192f0164ac0192701648c0084f02612c0284700210c0283f03a0ec0283703a0cc0282f0160ac0282701608c0281f00606c0181703204c00c5f01716c03c5700314c00b5f002d7805b5b01ed6805b57016d5800b53002d4804b4f012d3804b4d00297c04a5b01e96807a5702695800a5301693c05a4e01e9377a24c00e8fc03a3e00e8f40095f02656c0195700254c0194f00e52c0194701650c0193f0064f40593b0164e4019370064d40593301e4c40192f01e4ac0192701248c0085f02616c0285700214c0284f00e12c0284701610c0283f00a0f40583b0160e40283700a0d40583301e0c40282f01e0ac0282701208c0281f00606c0181703204c00b4f02ad2c0ab47002d0c00a4f00e92c03a4700290c03a3f00e8ec04a3a00e8dc03a3600e8cc0094f02a52c0194700250c0193f0364ec019370364cc0192f00e4ac0192700e48c0084f02a12c0284700210c0283f03e0ec0283703e0cc0282f00e0ac0282700e08c0281f00606c0181703604c00c5f00f16c03c5700314c00b5f002d7803b5b012d6803b5700ed5800b53002d4803b4f00ed3803b4d00297c04a5b01296804a5702a95800a5300e93c03a4e0129377824c00e8fc03a3e0128f40095f02a56c0195700254c0194f00e52c0194700e50c0193f0064f40393b00e4e4019370064d4039330124c40192f0124ac0192701248c0085f02a16c0285700214c0284f00e12c0284700e10c0283f00a0f40383b00e0e40283700a0d4038330120c40282f0120ac0282701208c0281f00606c0181703604c00c5e02716803c5600314800b5e026d6809b56002d4800a5e01296809a560029480194d00e524019450325040193d0324e4019350324c40192d0324a4019250124840284d00e1240284503a1040283d03a0e40283503a0c40282d03a0a40282501208401a3c0065300293c00a13000b4f00ed2c03b47002d0c00a4f02692c09a4a02691c09a4600290c03a3f00e8f804a3d00253c0994b00651c009430064fc0393b0064dc039330064bf7512b00649f7412300213c0984b00a11c0084300a0fc0383b00a0dc0383300a0bf7302b00a09f7202300a07c0181b00605d4501300291000a34002d0000a34002d3f7034bdbcd1c00b4300293c04a4b01291c00a4300e8dc03a3600e8d40094f03252c0194700250c0193f0324ec019370324cc0192f0124ac0192701248c0084f03a12c0284700210c0283f03a0ec0283703a0cc0282f0120ac0282701208c0281f00606c0181703204c00c5e00314809b5a026d5803b4e032d3400a5e00294801a4d00e92801a460069140ca3a0068d80095e026568099560025480194e0065340193e0324e8019360064c80192e00e4b4018295100840281ddb40640281550004400c5e00314809b5a026d5803b4e03ad340095e0025480294d00e5280294600a5140e93a00a4d80292e50c4880085e026168098560021480284e00a1340283e03a0e80283600a0cb6b02e0060a8018265000880281e00e07400b4f026d2c03b47002d0c00a4f01292f6824ad9891f6424600290f7623fdc48fb6e23d00253f4e14b00651c009430064fc0393b0064df6c1330064bc0c92b00649c0492300213e8904b00a11c0084300a0fc0383b00a0df6a03300a0bc0e82b00a09c0482300a07c0181b00605d3f013002d3c00b4b002d1c00b4300291c00a4601291404a3f0268f804a3d00253c0094b00251c009430064fc0393b0064dc099330064bc0492b00649c0492300213c0084b00211c0084300a0fc0383b00a0dc0983300a0bc0482b00a09c0482300a07c0181b00605c0c81300317c00c5b00315c00c53002d7c00b5b002d5c00b53012d3c04b4d012d2c04b4a012d1c07b46012d1768344002d0c00a5700295804a5501293c07a4e01293404a3f0128f804a3d00257c0095b00255c0095300653c0794b00651c079430064fc0493b0064dc049330064bc0192d0124ac0692900649c0192501248c0492100217c0085b00215c0085300a13c0784b00a11c0784300a0fc0483b00a0dc0483300a0bc0282d0120ac0882900a09c0282501208c0482100a07c0181b00605c0c81301317800c5d002d7409b59002d5400b51026d2400b4100297800a5d00293800a4a01292404a4800290800a410268f804a3d0065740c9590065540c951002534019450064b40c9290064940492100a1740e85900a1540e8510021340284500a0b40e82900a094048210135b800d6d0031b403c6900319400c6101f16400c51002db404b69002d9400b61012d6400b51012d3404b4a01ed1804b45d98d1000a6e0029b400a6c00297800a5a01296404a5800294800a5100294007a4e0129340aa4c0128f804a3d0268f00196d0325a4019650325840095d0065540192d0324a4019250124840286d03a1a40286503a1840085d00a1540282d03a0a40282501208400b4f012d3800b4d00293c09a4b02692400a4700290c00a410028fc00a3b0268e400a370028cc00a3100653f6314b00651f611430024fc0093d0024ec009370064d4009330064bc0392b00649c0992300a13f5f04b00a11f5d0430020fc0083d0020ec0083700a0d40083300a0bc0382b00a09c0982300a07c0181b00605d3e013032513633440069b006a600065900c95400695001a4400253001944d84d1006a6800699001a540065b00095c0065500e844 17 131071 7 127 11 2047 22 4194303
def cc_19_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xe1af368bcd1d0f1ed1bdf3ae81fb0d2a99d39c14e4acb8854e0d287e4a1d4c96cf099f295e72d58c2510a51ecb3fcfcdfbf3701cbfb92bc8485d3204247d87184e450a109d4c004e 0xc5f01716c05c5700314c00b5f00ed6c07b5a01ed5c09b56002d4c04b4f012d3804b4d00297c04a5b01695c00a5300e91c03a4600e91405a3701e8d805a35de88d00095f02656c0195700254c0194f01652c0194701650c0193f01e4ec0193700e4cc0192f0164ac0192701248c0085f02616c0285700214c0284f01612c0284701610c0283f01e0ec0283700e0cc0282f0160ac0282701208c0281f00606c0181703204c00c5f00f16c03c5700314c00b5f00ed6c03b57002d4c03b4700ed1803b4500297c04a5b01296804a5702a95800a5300e91c03a460129177824400e8fc03a3e0128f40095f02a56c0195700254c0194f00e52c0194700e50c0193f00e4ec0193700e4cc0192f0124ac0192701248c0085f02a16c0285700214c0284f00e12c0284700e10c0283f00e0ec0283700e0cc0282f0120ac0282701208c0281f00606c0181703604c00c5f00316c00c5700314c00b5f002d6c00b57002d4c04b4f012d3400b4b012d1c04b45012d0c00a5700295804a5501291c05a4601291404a3f0128f804a3d00257c0095b00255c0095300653c0594b00651c059430064fc0493b0064dc049330064bc0192d0124ac0692900649c0192501248c0492100217c0085b00215c0085300a13c0584b00a11c0584300a0fc0483b00a0dc0483300a0bc0282d0120ac0882900a09c0282501208c0482100a07c0181b00605c0d81300317c04c5e00317400b5f002d7400b5b002d6405b5700ed5400b53002d4400b4f002d3400b4b002d1c05b45002d0c00a5f00297404a5b01296400a5700295400a5300294400a4f00292c04a4900291c00a4300290409a3f02a8f400a3b0168dc09a350128cc0195f0065740995b01a564019570065540995301a5440094f00252c0094700250c0193f0164ec019370264cc0192f02a4ac0192701248c0285f00a1740985b0221640285700a154098530221440084f00212c0084700210c0283f0160ec028370260cc0282f02a0ac0282701208c0281f00606c0181759004c00c5f00317803c5b02716803c5700f15800c5300314800b5f016d6c09b5a016d5c05b56002d4c03b4f00ed3804b4d00297c03a5b02696803a5700e95800a5300e93c03a4e00e93403a3f00e8f803a3b00e8e403a330168c803a31d5c8c00095f02656c0195700254c0194f0065340394b00e524019470065140394301a5040193f0164ec019370164cc0192f00e4ac0192700e48c0085f02616c0285700214c0284f00a1340384b00e1240284700a114038430221040283f0160ec028370160cc0282f00e0ac0282700e08c0281f00606c0181758c04c04c5e00317400b5d00ed6400b55002d4407b49002d0400a5d00296400a5500294404a4900290403a3d0028e805a3600e8d409a3400657406959006554069510025340194500a1740885900a154088510021340284500317c07c5b01715c00c53002d7c04b5b00ed5c00b5300ed3c03b4d012d2c04b4a00ed1c05b4600ed175734400297c00a5e01296c04a5a01295f9925600294c00a5200e93c03a4e00e93404a3f0128f804a3d00257c0c95b00655c0095300653c0594b00651c079430064fc0393b0064dc049330064bc0192d0124ac0692900649c0192501248c0492100217c0e85b00a15c0085300a13c0584b00a11c0784300a0fc0383b00a0dc0483300a0bc0282d0120ac0882900a09c0282501208c0482100a07c0181b00605c0c81300317c09c5b01715c00c53002d7c04b5b036d5c00b53032d3c01b4b016d1c04b4300297c01a5b01a96801a5700695800a5300693c01a4b01692801a4700691801a430068fc01a3e0068ec01a370068cc04a3200257c0095e01a56c0695a01a55c0d95600254c0095200653c0194e01652c0394a00651c0194600650c019420064fc0193e0064ec0193a0064dc019360124cc049320064bc0192e0124b40085f04216c0285700214c0284f01612c0284703210c0283f0360ec028370120cc0182f0060ac0182900609c0182301a0840281f00a0740681b0220640281700a0540681301a04400c5f02716c05c5700314c00b5f012d6c0fb57002d4c0eb4f00ad2c05b47012d0c00a5f02e96c01a5700294c01a4f01692c01a4702e90c01a3f02e8ec01a370128cc0095f00a56c0895a00a55c0295600254c0294f00a52c0594a00a51c0294600a50c0293f00a4f80293b00a4dc029330124c80292f00a4b80192b00649c029230224880085f0021780885b0221680885703e158008530021480284f00a1380584b00e1280284700a1180284300a1080283f00a0f80283b00a0e80283700a0d8048330120c80882f01a0b80182b0060a8018270060980882301a0880281f00a0780481d00317c09c5b01715c00c53002d7c04b5bea0d6ba6357e80d5800b53e7cd3f9e34ee74d3405b47e24d1404b43d58d0800a5f00297804a5be7096809a57e6c95800a5300294805a47e6891b892450128ff9823ed588f40095fd4456c0195700254c0194f01652c01947c8050c0193f0364ec019370124cc0192f0064b40d92be5c4a40192700649404923a884840085fa3016c0285700214c0284f01612c0284792010c0283f03e0ec028370120cc0282f00a0b40f82be580a40282700a094048236840840281f00606c0181757804c00c5f00317400c5b00315c05c5500314c00b57002d5803b55002d3c00b4e016d2c04b4a002d1c00b46002d0c00b4200297c00a5d00296c00a5700e95400a5300e93c05a4b00291c09a4300e8fc03a3d0028ec00a390028dc00a350028cc00a3100257c0095bd405640095700254c0095100653c0594b00651c099430064fc0193d0264ec069390064dc019350264cc069310064bc0392b00649c0a92300217c0085ba2c1640085700214c0085100a13c0584b00a11c0984300a0fc0283d0260ec0883900a0dc028350260cc0883100a0bc0382b00a09c0a82300a07c0181b00605d5d013002d3c00b4b002d1c00b4300293c00a4b00291c00a4300e8fc03a3b0028dc03a3300253c0094b00251c009430064fc0593b0164dc059330064bc0392b00e49c0392300213c0084b00211c0084300a0fc0583b00a0dc0583300a0bc0382b00a09c0382300a07c0681b00a05c06813002d3c00b4b002d1c00b4300293c00a4b00291c00a4300e8fc03a3b0028dc03a3300253c0094b00251c009430064fc0593b0064dc059330064bc0392b00649c0392300213c0084b00211c0084300a0fc0583b0160dc0583300a0bc0382b00e09c0382302207c0181b00605c0881300317c03c5e00317403b5f00ed7805b5d002d3c00b4b002d1c00b4300e97c03a5e00e97400a4f00292c00a4700290c03a3f00e8ec00a3700e8cc0195f00e5780195d0065700395b00e564019570065540395300e54806951e4c5400094f00252c0094700250c0193f0164ec019370164cc0192f00e4ac0192700e48c0285f00e1780285d00a1700385b00e1640285700a1540385300e14808851e481400084f00212c0084700210c0283f0160ec028370160cc0282f00e0ac0282700e08c0281f00606c0181756c04c00c5f00317800c5b00315c00c5300314800b57002d5805b55026d3c09b4e026d3400a5f00296c00a5a00295c00a5600294c03a4f01e93807a4d00e8fc07a3e0268ec04a390028dc07a3301e8c804a31da08c00095f00256c0095700254c0194f00e52c0194702650c0193f0264ec0193701e4cc0192f00e4ac0192702a48c0085f00216c0085700214c0284f00e12c0284702610c0283f0260ec0283701e0cc0282f00e0ac0282702a08c0281f00606c0181756804c00b4f002d2c00b47002d0c00a4f00292c00a4a00291c00a4600290c04a3f0168f804a3d00253c0094b00251c009430064fc0393b0064dc059330064bc0492b00649c0492300213c0084b00211c0084300a0fc0383b00a0dc0583300a0bc0482b00a09c0482300a07c0181b00605c0d81300317c05c5e00317400b5f002d7805b5b012d6400b57002d4c00b52002d4400b50002d3c00b4e002d2c05b49002d1c00b43002d0800b41002d0003a5f01697805a5b01296400a5701694c05a520129478f25000293c00a4b00292800a4700291800a4300e8fc05a3e02a8f40195f01656c0195701654c0094f00252c0094700250c0193f00e4ec019370164cc0192f00e4ac0192702a48c0285f01616c0285701614c0084f00212c0084700210c0283f00e0ec028370160cc0282f00e0ac0282702a08c0281f00606c0181756004c00c5f00317800c5b00315c00c5300314800b5f002d6c00b5a002d5c00b56002d4c04b4f012d3804b4d00295c00a5600e95409a4f0269380aa4d0268fc07a3e0128ec04a390028dc04a3301e8c804a31da08c00095f00256c0095700254c0194f00e52c0194702650c0193f0164ec019370264cc0192f02a4ac0192701248c0085f00216c0085700214c0284f00e12c0284702610c0283f0160ec028370260cc0282f02a0ac0282701208c0281f00606c0181755c04c00b4f002d2c00b47002d0c00a4f00292c00a4a00291c00a4600290c03a3f00e8f807a3d00253c0094b00251c009430064fc0393b0064dc039330064bc0792b00649c0792300213c0084b00211c0084300a0fc0383b00a0dc0383300a0bc0782b00a09c0782300a07c0181b00605c0c81300317c03c5e00317400b5f002d7803b5b00ed6400b57002d4c00b52002d4400b50002d3c00b4e002d2c03b49002d1c00b43002d0800b41002d0003a5f00e97803a5b00e96400a5700e94c03a5201e9478c25000293c00a4b00292800a4700291800a4300e8fc03a3e0268f40195f00e56c0195700e54c0094f00252c0094700250c0193f00e4ec0193700e4cc0192f0164ac0192702648c0285f00e16c0285700e14c0084f00212c0084700210c0283f00e0ec0283700e0cc0282f0160ac0282702608c0281f00606c0181755404c00c5f00f16c03c5700314c00b5f016d6c07b5a016d5c05b56002d4c03b4f00ed3805b4d00297c03a5b00e96803a5702695800a5300e93c00a4e00293400a4c00e8fc05a3e00e8f75723c00257c0995b00655c0095300653c0394b00651c039430064fc0593b0064dc059330064bc0392b00649c0392300217c0985b00a15c0085300a13c0384b00a11c0384300a0fc0583b00a0dc0583300a0bc0382b00a09c0382300a07c0181b00605c0c81300317c03c5b00f15c00c53002d7c03b5b012d6803b5700ed5800b5300ed3c03b4e00ed3400a5f01296c04a5a01295c09a5600294c03a4f00293800a4d00293003a3f00e8f804a3dd5c8f00095f02656c0195700254c0194f00e52c0194700e50c0193f00e4ec0193700e4cc0192f0124ac0192701248c0085f02616c0285700214c0284f00e12c0284700e10c0283f00e0ec0283700e0cc0282f0120ac0282701208c0281f00606c0181703604f6d34000a570089500061700185800a150018500035b809d6a00f59800d620271a805c6600f17805c5d026da803b6600ed7803b5d00ed3803b49016d0803b41db0d0000a6e00298801a5d00e96801a5900e96001a5600695401a5401692801a4600e8e801a360025b80996a026598009620065780195d0065700194e012528019460065080193e00e4e8019360064c80192e00e4b40285d00e16402855e10144018295500840281de200640281552004406c5e00317405b5d006d6401b55006d4403a5d00696401a550069440095e00257401959002554009520025440095000253801949002508009410164e80193600e4a80192600a1740885900a15408851002134028450060640681100317c09c5b01715c00c53002d7c0ab5b00ed5c00b5300ed3c05b4b006d1c0cb4300297c00a5e00696c01a5700294c00a5200693c01a4b01692801a4700691801a430068fc01a3b00e8e801a370068d801a3300257c0095e01a56c0695a01a55f8615600254c0095200653c0194e01652c0494a00651c0194600650c019420064fc0193e00e4ec0393a0064dc019360064cc019320064bc0192e00e4b40085f04216c0285700214c0284f01612c0284703210c0283f00e0ec028370360cc0182f0060ac0182900609c0182301a0840281f00a0740681b0220640281700a0540681301a045531300224a00292401a0f00183400a0b00182800609001820dacd0001a5c01a9400195c0065600195400a54000d6e0275a803d6600358809c6a01719803c5e01717409b6a00ed9803b5e00ed7403b4e00ed2405b4200ed076a34000697403a59006957842510025b80096200a5740395a00a5640395800a5580295500a5500594a00a5180393a00a4d80292e5484880086e0261a8098660021880285e00a1740285c00a1380484a00a1180284200a0f80383a00a0d802832e0c0b80182a0060994802200a0780381d02317800c5d016d7402b5900ad5402b5100e97402a5900a95402a510065740695900655406951002534019450021780085d00a16400855002148008510021400084e00a124008420021040583a00a0d80382a00a0980281e02204800c5f02716c05c5700314c00b5f02ad6c03b57002d4c03b4f016d2c02b4703ad0c00a5f02e96c01a5700294c01a4f01692c01a4702e90c01a3f00e8ec01a3702e8cc0095f0025780295b00a55c009530025480294f00a52c0594a00a51c0294600a50c0293f00a4ec0393a00a4dc0293600a4cc0292f00a4b80192b00649c029230224880085f0021780885b02216808857e04158008530021480284f00a1380584b0121280284700a1180284300a1080283f00a0f80383b00e0e80283700a0d80283300a0c80882f01a0b80182b0060a8018270060980882301a0880281f00a0780381d00317c00c5e02716f9445a00f15f9145600314c00c52002d7c09b5be40d6805b57e38d5800b53016d3f8934ed60d3400a5f02a96f8d25a00e95f8b25600294c03a4fe2893b5a24d00e8ff8a23e0168ef89239dec8cf79232ddc8c76923000257f4f15b00655c0095300653c0194d00e52ee114900651c01945e1c50f851410064fc0593b0064df1f1330064bc0392b00649ec712300217e8a05b00a15c0085300a13c0284d00e12df004900a11c02845e0810f8004100a0fc0583b00a0de4703300a0bc0382b00a09dd602300a07c0181b00605d47013 18 262143 7 127 11 2047 22 4194303
def cc_19_29 : Nat → List (Nat × Nat) := unpackCursorV4 0x9222e44099100240088f41a22367e34dd34b6bf1d9e2360add7b8e5ee017a825ea01798256cf539c344544e7d32f94c98cb1d51c63a3120dc410e104004002100003f02082f40041 0xed5000b449445400894800a5100785c0261500284c0161200284400a101761300224a00292401a0f00183400a0b00182800609001820ef11b007c6000adb002b6800ed9002b6000a8e003a340069b006a600065b0019680065900296000f5b800d6defd1b403c6900f197be461002db800b6d002d7803b59002d4800b51e84d2803b460069b403a69006997bd26100a5b40396a00a5a40396800a5980296500a5900095a0025580294e9405080393a00a4d80292e5d44880286e00a1b40286c0021780085a00215800852eec1380984a02611a4b04200a0f80083a0020d800832ee80b80182a0060997002200a0780381d00317c00c5b00315c00c53002d7c00b5b002d5c00b5300ed3c0fb4b00ed1c0fb4300297c00a5b00295c00a5300693c0ba4b00691c0ba430068fc03a3b0068dc0ba3300257c0095b002568009570025580095300a53c0294e00a52c0294700a50c0894200a4fc0293b00e4e80293700a4d80093300a4bc0292e0064ac0192700a48c0892200217c0085e00216c0085a00215c0085600214c0085202213c0784e02212c0584a02211c0584602210c0784200a0fc0283e0020ec0083a0020dc008360020cc008320220bc0682e0060ac0182a00609c0182602208c0682200a07c0281e00e07400c5ff1d17800c5df34d7fcc35d00ed6fad35900ed5f91355f24d4fc8351002d3c00b4b002d1c00b4300297c00a5e00297400a4f00293800a4bf1c92400a4300290800a4100e8ffa623be808e803a37e2c8db7d23300657c0195d00e56ee515900655c01955f0454fc015100253c0094b00251c009430064ff3d13b0064df221330064bc0392b00649eca12300a17c0285d00e16df705900a15c02855ee414fb805100213c0084b00211c0084300a0fe6e03b00a0de4a03300a0bc0382b00a09dd902300a07c0181b00605d6f01300317c00c5e00317400c5b00315c07c5500314c00c52002d5c00b5601ed5400b4f002d3407b4b012d2800b47002d1800b45002d1000b4300297c00a5b00295c00a5300e91c07a4602691400a3f01e8ec07a3a0128e403a3701e8d807a330128c40095f00256c0095700254c0194f01e52c0194700e50c0193f01e4ec0193701e4cc0192f00e4ac0192702a48c0085f00216c0085700214c0284f01e12c0284700e10c0283f01e0ec0283701e0cc0282f00e0ac0282702a08c0281f00606c0181703204c00c5e00316800c5600314800b5a016d6400b56002d4400b4d002d2800b49002d1800b45002d0400a4d01292400a4500290400a3d0168e805a3600e8d405a3400653406949006514069410164e40793100a1340884900a114088410160e4078310175b800d6d0031b800c6d00317800c5a01716407c5800314800c51016db807b6ded4db000b5e002d6800b56002d4805b4e01ed3400a6d0129a403a6501298405a4a01692405a4600e91405a4401e90405a360168d40196d0165a4019650325840194d0165240194501e5040193d0324e40193501e4c40286d0161a40286503a1840284d0161240284501e1040283d03a0e40283501e0c405c5e00317400b5e002d7400b4e002d0800a5d00e95400a3d0028d405959ec854405859ec0147b246c006993b046c00a59000c5f01f17800c5d02ad7fb335e02ad7400b4f002d3800b4b002d1c00b43002d0800a5f01696c04a5900e95c0aa5301294400a4f00292c00a4700290c03a370168d805a3500657c0595b00655fb115300253c0094b00251c009430064fc0a93b0064dc039330064bc0392b00649c0a92300a17c0585b00a15faf05300213c0084b00211c0084300a0fc0a83b00a0dc0383300a0bc0382b00a09c0a82300a07c0181b00605d6d01300317c00c5b00315c00c53002d5c00b5600ed5403b4f01ed3803b4d00297c00a5b00295c00a5300293c03a4b01e92803a4700e91803a4300e8dc03a3600e8d40095f00256c0095700254c0194f01e52c0194701e50c0193f0064f40393b01a4e4019370064d40393300e4c40192f00e4ac0192700e48c0085f00216c0085700214c0284f01e12c0284701e10c0283f00a0f40383b0220e40283700a0d40383300e0c40282f00e0ac0282700e08c0281f00606c0181703204c00c5f00f17800c5d002d7c00b5d01ed6c04b59002d5c00b55002d4c00b51002d3c00b4b01ed2400b47002d0c00b4100297c00a5d00296c00a5900e95c03a5500294c00a5100293c00a4d00292c00a4700e91400a430028fc09a3b0268e803a370268d807a3300657c0195d02a56c0695900655c0195502a54c0695100253c0094b00251c009430064fc0993b0064dc079330064bc0392b00649c0a92300a17c0285d02a16c0885900a15c0285502a14c0885100213c0084b00211c0084300a0fc0983b00a0dc0783300a0bc0382b00a09c0a82300a07c0181b00605d6c01300317c07c5b03315c00c53002d7c0ab5b00ed5c00b53006d3c0cb4b00ed1c07b4300297c01a5b01a96801a5700695800a5300693c01a4e00692c01a4700690c06a420068fc01a3b00e8e801a370068d801a3300257c0095e01a56c0695a01a55c0c95600254c0095200653c0194e00652c0194a00651c0194601a50c049420064fc0193e00e4ec0393a0064dc019360064cc019320064bc0192e00e4b40085f04216c0285700214c0284f03212c0284701e10c0283f00e0ec028370360cc0182f0060ac0182900609c0182301a0840281f00a0740681b0220640281700a0540681301a04400c5f01f16c0ec5700314c00b5f02ad6c03b57002d4c02b4f03ad2c03b4701ed0c00a5f02e96c01a5700294c01a4f02e92c01a4701e90c01a3f00e8ec01a3702e8cc0095f00a56c0895a00a55c0295600254c0294f00a5380294b00a51c0294301e5080293f00a4ec0393a00a4dc0293600a4cc0292f00a4b80192b00649c029230224880085f0021780885b0221680885703a158008530021480284f00a1380284b00a1280284700a118078430121080283f00a0f80383b00e0e80283700a0d80283300a0c80882f01a0b80182b0060a8018270060980882301a0880281f00a0780381d00317c07c5bed916bb4457eb915800c53002d7c00b5e00ed6fad35a02ad5fac356002d4c00b5201ed3f9834ed64d3400a5f02a96c03a5700294f9f24be7892b9d24900e91f8a24601e90f5924100e8df8a236e688d40095fd4856c0195700254c0194f03252c0194701e50c0193f0064f40c93beac4e4019370064d403933b7c4c40192f00e4ac01927b2048c0085fa3416c0285700214c0284f03a12c0284701e10c0283f00a0f40e83bea80e40283700a0d4038337b80c40282f00e0ac0282775c08c0281f00606c0181759c04c00c5f00316c00c5700314c00b5f002d7800b5d002d6c00b57012d5400b53002d4804b47026d1804b4500295c00a5601295404a4f01e93804a4d00292c04a4701291404a4301290800a3f0028f404a3b0128e800a370028d800a350028d000a3300257c0095b00255c0095300653c0594b00651c099430064fc0493b0064dc049330064bc0492b00649c0492300217c0085b00215c0085300a13c0584b00a11c0984300a0fc0483b00a0dc0483300a0bc0482b00a09c0482300a07c0181b00605c0d81300317800c5a00315800c52002d3403b49002d1400b4100296803a5900295800a5100293400a4a00292400a4600291400a4100e8f400a3a00e8d803a3500e8d00194d01a5240194501a504039290124840284d022124028450221040382901208403d6e0035b400c6d00f1a403c6501f18400b6e002db400b5e002d6803b59012d6000b52002d4403b4e00ed3403b4600ed1403b44012d0803a6e0129b7a726c00297800a5a00295800a5200e91803a4500e8f804a3d0065b4039690065940d9610064f4039390064d4049310064b40d9290064940492100a1b40386900a1940f86100a0f40383900a0d40483100a0b40f82900a0940482100f17800c5d002d7800b5d002d3800b4200297403a550028f400a3500e567a415100e167a2051e90db001a64e88db00296400317c04c5e00317400b5f00ed6c07b5900ed5c09b5301ed4400b4f002d2c00b47002d0c09a5fe9497809a5d00293c00a4e00292c00a4700290c00a4200e8dc03a3600e8d40195f00e56c01957e8c54c0094f00252c0094700250c0193f0164ec019370264cc0192f0264ac0192701248c0285f00e16c02857e8414c0084f00212c0084700210c0283f0160ec028370260cc0282f0260ac0282701208c0281f00606c0181759404c00d6e01f5a805d6600358800c6e00f1a809c6600318804c5e00f17400b6e012da803b66002d8803b5600ed5403b54012d4803b51012d4003b4600ed1400a6e0129a809a6600298803a5600e95403a460129177c24400e8f804a3d00657405959006554079510065340c949006514039410064f4039390064d4049310064b40c9290064940492100a1740585900a1540785100a1340e84900a1140384100a0f40383900a0d40483100a0b40e82900a09404821 18 262143 7 127 11 2047 22 4194303
def cc_19_30 : Nat → List (Nat × Nat) := unpackCursorV4 0x97b4e5a099522e5009940024c089241a2e368134ddf4b6d5518dcf5993d3ecf4652d140a43c28f1bb3214cc50630818a4bb1e1645a3c15624500b140004c08124182e360134c0009 0x317c00c5b00315c00c53002d7c00b5b002d5c00b53032d3c05b4b016d1c0cb4300297c00a5b00296800a5700295800a5300693c01a4b01692801a4700691800a430068fc01a3e0068ec01a370068cc06a3200257c0095e00256c0095a00255c0095600254c0095200653c0194e00252c0094a00251c0094600250c0094201a4fc0493e01a4ec0393a01a4dc0393601a4cc049320064bc0192e0164b40085f00216c0085700214c0284f01612c0284703210c0283f0420ec028370420cc0182f0060ac0182900609c0182301a0840281f00a0740681b0220640281700a0540681301a0440896800a591e313000a1b00486800a19002860f680f00383401715000b547885000893800a4d00484c02a1100283c00e0e00283400a0c1851300224a00292401a0f00183400a0b00182800609001820f68db004b6000a9b002a6800e99002a6000a93005a440069b006a600065b001968006590029600175b800d6d0031b800c6d00317805c5900314800c51f74db405b69016d97dc361ebcd3405b450069b405a69006997db26100a5b40596a00a5a40596800a5980296500a5900095a0025580594a00a5180293e7844c80292e6104880286e00a1b40286c0021780085a0021580085200a1380084a00211800842f640f80a83a02a0d9dc032f600b80182a0060997f02200a0780581d00317c00c5b00315c00c53002d7c00b5b002d5c00b5303ad3c05b4b016d1c0eb4300297c00a5b00295c00a5300693c05a4b00691c0ba430068fc0ba3b0068dc0ba3300257c0095b002568009570025580095300a53c0294b0165280294700a5180094300a4fc0293e00a4ec0293700a4cc0893200a4bc0292e0064ac0192700a48c0892200217c0085e00216c0085a00215c0085600214c0085200a13c0284e00212c0084a00211c0084600210c008420220fc0483e0220ec0383a0220dc038360220cc048320220bc0682e0060ac0182a00609c0182602208c0682200a07c0281e01607400c5ffb517800c5d002d7c00b5e002d7400b4f002d3800b4bfb4d2400b43002d0800b41fa897fe925d01696f9c25901695f91255f9894fe525100293c00a4b00291c00a43ed08ffae23d0168ec05a37e388d77e23300657c0195d01656f3b15900655c01955f7c54fde15100253c0094b00251c009430064fc0593b0064df311330064bee712b00649ecc12300a17c0285d01616e6605900a15c02855f5c14fd605100213c0084b00211c0084300a0fc0583b00a0de5903300a0bdff02b00a09ddb02300a07c0181b00605d7e01300317c00c5b00316800c5700315800c53002d7c00b5e002d6c00b5a002d5c00b56002d4c00b52012d3c04b4e012d3400a5f00296c00a5700294c00a4f01292c07a4a01292407a4701e91804a4301290400a3f0028f400a3b0028e800a390028e007a3701e8d803a350028cc00a3100257c0095b00255c0095300653c0794b00651c079430064fc0193d01e4ec069390064dc0193501e4cc069310064bc0a92b00649c0492300217c0085b00215c0085300a13c0784b00a11c0784300a0fc0283d01e0ec0883900a0dc0283501e0cc0783100a0bc0a82b00a09c0482300a07c0181b00605c0c81300317c00c5e00316c00c5a00315c00c5600314c00c52002d7c00b5b002d6800b57002d5800b53012d3c04b4e012d3400a5f00296c00a5700294c05a4f00e93400a4b00292400a4700291400a4300290405a3f0128ec04a390028dc04a330128c40095f00256c0095700254c0194f0065340594b016524019470065140594301a5040193f0164ec019370164cc0192f02a4ac0192701248c0085f00216c0085700214c0284f00a1340584b0161240284700a114058430221040283f0160ec028370160cc0282f02a0ac0282701208c0281f00606c018175f004c00c5f00316c00c5700314c00b5f002d6c00b57002d4c0ab4f012d2c0ab47012d0c00a5f00296c00a5a00295c00a5600294c01a4f00692c01a4700690c01a3f0068f800a3b0068dc01a330128c80095f0025780095b00256800957002558009530025480694f01e5380694b016528069470165180694301a5080093f0024f80093b0024e8019370064d8009330024c80192f0064b80492d00217c0085b00215c0085300a13c1084b00a11c1084300a0fc0a83b00a0dc048330060bc0182b00609c0182300a07c0281d01a06c0881900a05c0281501a04c0681100317c00c5b00315c00c53002d7c00b5b002d5c00b5302ad3c04b4b02ad1c04b4300297c00a5b00295c00a5300693c0ba4b00691c0ba430068fc0aa3b0068dc04a3300257c0095b002568009570025580095300a53c0294b00a51c0294300a4fc0293e0024ec0293700a4cc0493200a4bc0192b00649c0292300217c0085e00216c0085a00215c0085600214c0085202213c0784e02212c0584a02211c0584602210c078420020fc0083e0020ec0083a00a0dc028360020cc008320220bc0682e0060ac0182a00609c0182602208c0682200a07c0281e01207400c5f00316c00c5700314c00b5f002d7800b5d002d5fc7355002d4c00b5202ad3c04b4bea0d280ab47e34d1804b4300295c00a56f1c9540aa4ff5093804a4be709280aa47f4c91804a43d9c90800a3f0028f800a3d00257c0095b00255c0095300653f4014b00651f2f1430064fc0a93b0064dc049330064bc0192d02a4afd212900649c0192501248ec612100217c0085b00215c0085300a13e7104b00a11e5704300a0fc0a83b00a0dc0483300a0bc0282d02a0afd102900a09c0282501208dcb02100a07c0181b00605d7a0130069b006a600065b001968006590069600025700d9540124f00393400a5b00896000a1b00286800a190078600021700f8540120f00383400f5b800d6d00f1b809c6d01f1b000c5e00316800c5600314803b6a00eda403b6800ed9803b6500ed9009b61002d6800b5600ed1803b450029b800a6d00297803a5900294800a5100293800a4d00293003a4900291400a4200290400a4000e8f400a3a00e8d803a3500e8d00196d00e5a401965f185840194df3c5240194502650409939cb84c40286d00e1a402865efc1840284df3812402845026104098399580c400c5f00317800c5b00316800c5700315800c5300314800b5f002d6c00b5a002d5c00b56002d4c03b4700ed1803b4500297c00a5b00295c00a5300293c00a4d01692c04a4900291c00a4500290c00a4100e8fc03a3d0028ec03a3700e8d405a3300257c0095b00255c0095300653c0194d01652c0694900651c0194501650c059410064fc0593b0164e4019370164cf2c1310064bc0392b00649ecb12300217c0085b00215c0085300a13c0284d01612c0884900a11c0284501610c0584100a0fc0583b0160e4028370160ce5403100a0bc0382b00a09dda02300a07c0181b00605d780130069b006a600065b0019680065900596000a5b00896000a1b00286800a1900586000f5b800d6d0271b403c6a00f1a403c6800f19803c6500f19000c5a00315803b6e026db405b6c002d7800b5a002d5800b5200ed3803b4d0029b800a6d00297803a5900294800a5100e93409a4a00e91803a4500e91000a3d0268e803a390268e000a360028d400a340028c40196d00e5a401965f145873f149cac5040193df2c4e401935c8c4c40286d00e1a402865ef81867004994c1040283df280e40283592c0c400c5f00316c00c5a00315c00c5600314c00b5f002d7800b5b002d6800b57002d5800b53002d4803b4f00ed3803b4d00297c00a5b00295c00a5300e93c03a4d01e92c07a4a00e91c07a4600e9178c24400290c00a3f0028f407a3b01e8e804a390028dc00a360028d400a340028cc00a3100257c0095b00255c0095300653c0794b0325240194701e50c079410064fc0193d01e4ec069390064dc0193501e4cc069310064bc0392b00649c0c92300217c0085b00215c0085300a13c0784b03a1240284701e10c0784100a0fc0283d01e0ec0883900a0dc0283501e0cc0783100a0bc0382b00a09c0e82300a07c0181b00605c0c81300f17c03c5b00f15c03c53002d7c00b5e002d7403b4f00ed2c04b4a00ed1c03b4600ed0c00a5f00297800a5d00297004a4f01292c04a4701290c00a3f0028f800a3d00657c0395b00655c0395300653c0d94b00651c0d9430064fc0393b0064dc039330064bc0492b00649c0492300a17c0385b00a15c0385300a13c0f84b00a11c0f84300a0fc0383b00a0dc0383300a0bc0482b00a09c0482300a07c0181b00605c0d81301a96001a54ca89000195c01a56001954006543c414c01651003b54002d132925001a92001a4401e570099540065300594800651001940f111b007c60006db001b6800ed9001b600068e003a3400a5b0089600061b00186800a1900186000f5b800d6df191b403c6900f197c5461002db800b6d002d7803b59002d4800b51e8cd2803b460069b403a6a0069a403a6800699801a6500699000a5a00295801a4eca090803a3a0068d80196e0065b40196c0025780095a00255800952f0c5380994a02651b231420064f80093a0024d8009320064b80392d00a1b40386900a197bd0610060a57702100a077c201900a0557001100317c00c5b00315c00c53002d7c00b5b002d5c00b5300ed3c0db4b00ed1c0db4300297c00a5b00296800a5700295800a5300693c01a4e00692c01a4700690c06a420068fc01a3b00e8e801a370068d800a3300257c0095e00256c0095a00255c0095600254c0095201a53c0794e01a52c0594a01a51c0594601a50c069420064fc0193e0024ec0093a0024dc009360024cc009320064bc0192e00e4b40085f00216c0085700214c0284f04212c0284704210c0283f00e0ec028370360cc0182f0060ac0182900609c0182301a0840281f00a0740681b0220640281700a0540681301a0440895800a5525214000a1700785800a15002850ef013005844 18 262143 7 127 11 2047 22 4194303
def cc_19_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xc3aa57f3e709f10cf75a5b34f19014c30a52dd9f14cf20c76062c5d8b1644f12220b110007820360c0036 0x317c00c5b00315c00c53002d7c00b5b002d6800b57002d5800b53012d3c07b4e012d3400b4b012d1c04b45012d0c04b4200297c00a5e00296c00a5a00295c00a5600294c00a5200293c00a4e00293400a4c00292c00a4a01291c03a4601291400a4300290804a3f0128f804a3d00257c0095b00255c0095300653c0994b00651c079430064fc0493b0064dc049330064bc0192d0124ac0692900649c0192501248c0492100217c0085b00215c0085300a13c0984b00a11c0784300a0fc0483b00a0dc0483300a0bc0282d0120ac0882900a09c0282501208c0482100a07c0181b00605c0d81300317c00c5b00315c00c53002d7c00b5e002d6c00b5a002d5c00b56002d4c00b52002d3c00b4e00ed2c04b4a002d1c00b46002d0c00b4200297c00a5b00296800a5700295800a5300e93c03a4e00e92c00a4700e90c07a4200e8fc03a3e00e8f40095f00256c0095700254c0194f02652c0194701e50c0193f0064f40393b00e4e4019370064d40393301a4c40192f00e4ac0192700e48c0085f00216c0085700214c0284f02612c0284701e10c0283f00a0f40383b00e0e40283700a0d4038330220c40282f00e0ac0282700e08c0281f00606c0181762c04c00c5f00316c00c5700314c00b5f002d6c00b57002d4c07b4f026d2c09b4701ed0c00a5f00296c00a5a00295c00a5600294c01a4f00693800a4b00691c01a4301a90801a3f0068ec01a370068cc0095f0025780095b00256800957002558009530025480094f0025380094b00252801947006518009430025080693f0124f80693b00e4e80693700e4d8069330124c80192f0064b80692d00217c0085b00215c0085300a13c0984b00a11c0784300a0fc1083b00a0dc108330060bc0182b00609c0182300a07c0281d01a06c0881900a05c0281501a04c0681100317c00c5b00315c00c53002d7c00b5b002d5c00b5301ed3c09b4b026d1c07b4300297c00a5b00295c00a5300693c09a4b00691c07a430068fc0ba3b0068dc0ba3300257c0095b002568009570025580095300a53c0294e00252c0294700a50c0794200a4fc0293b00a4dc0293300a4bc0192b00649c0292300217c0085e00216c0085a00215c0085600214c0085200213c0084e00212c0084a00a11c0284600210c008420220fc0483e0220ec0383a0220dc038360220cc048320220bc0682e0060ac0182a00609c0182602208c0682200a07c0281e01e07400c5f00317800c5d00315fed45500314c00c52002d5c00b56fb4d5400b4f002d3800b4d00297c00a5b00295c00a5301e93fb624d02692c09a47e4091407a4301e8ffad23d0268eff22390268dff123501e8cf6723100257c0095b00255c0095300653c0994b00651c079430064fc0193d0264eff01390064dc0193501e4cf1e1310064beea12b00649ed912300217c0085b00215c0085300a13c0984b00a11c0784300a0fc0283d0260efef03900a0dc0283501e0ce3c03100a0be0202b00a09de802300a07c0181b00605d8901300317c00c5e00317400b5f002d7800b5d002d7000b4f002d3800b4d01697c05a5b01695c05a5301693c07a4d01692c05a4701691405a4301e8fc07a3b01e8dc07a3300657c0595b00655c0595300653c0594b00651c059430064fc0793b0064dc079330064bc0c92b00649c0c92300a17c0585b00a15c0585300a13c0584b00a11c0584300a0fc0783b00a0dc0783300a0bc0e82b00a09c0e82300a07c0181b00605c0c8130069b006a600065b001968006590049600025700c95401e5300594400a5b00896000a1b00286800a190048600021700e85401e130058440175b80ad6d0135b005c6e0031b400c5d00316400c5500314400b6e002db400b5e002d7400b5c016d6400b55002d4800b51002d4000b4e016d2400b42002d0405a6a0169a405a6801699803a6500e9900aa6101695805a5500292800a460028f405a3a0168d803a350168d00196d0165a401965f905840195dfb05640195502a5440a929b604840286d0161a402865f741840285dfac1640285502a1440a82979c08400c5f00317400c5b00316400c5700315400c5300314400b5f002d7403b5b012d6400b57002d5400b53002d4400b4f002d2c00b47002d0c03a5700e95803a5500293c00a4b00292800a4700291800a430028fc03a3b0168e803a3700e8d803a3300657c0195d00e56c0695900655c0195500e54c0395100253c0094b00251c009430064fc0593b0064df321330064bc0392b00e4a40192700e48ed612100a17c0285d00e16c0885900a15c0285500e14c0385100213c0084b00211c0084300a0fc0583b00a0de5a03300a0bc0382b00e0a40282700e08de502100a07c0181b00605d870130069b006a600065b0019680065900396000a5b00896000a1b00286800a190038600175b800d6d0031b800c6d00317805c5900314800c5102adb405b6a012da404b68016d9805b65016d9000b5a002d580ab4d016d2805b46016d1405b440169b80aa6d00e9b000a5e00296800a5600294805a4e02a9340aa4c00292800a4600291400a4400290805a3e0168f40196d0165a401965f8c586e9139b544c40192dfa04a401925b344840286d0161a402865f70186010397900c40282df9c0a40282577008400c5f00316c00c5700314c00b5f002d6c00b5a002d5c00b56002d4c04b4f012d3404b4b012d2804b47016d1804b45e3cd1000b4300297c00a5e00296c00a5a00295c00a5600294c00a5201293c03a4e01293400a4b00292800a4700291800a4500291000a4300290804a3f0128f804a3d00257c0095b00255c0095300653c0594b00651c0d9430064fc0493b0364e4019370124cc049310064bc0192d0124ac0692900649c0192501248c0492100217c0085b00215c0085300a13c0584b00a11c0f84300a0fc0483b03e0e4028370120cc0483100a0bc0282d0120ac0882900a09c0282501208c0482100a07c0181b00605c0d81301a9a001a64b508c00196c0125a001964006583e213c00e4d005c54002d52d324001a8e001a340125300a9440064f0039380064d001930f88db004b600069b001a6800e99001a6000693005a4400a5b0089600061b00186800a190018600175b800d6d0031b800c6d00317805c5900314800c51f90db405b69016d97e3361ec4d3405b450069b405a6a0069a405a6800699801a6500699000a5a00295805a4a00691801a3eb488c80196e0065b40196c0025780095a002558009520065380094a00251800942f844f80a93a02a4dacd1320064b80592d00a1b40586900a197db0610060a58602100a077e001900a0557f011 17 131071 7 127 11 2047 22 4194303
def cur_19 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_19_31 (Nat.sub p 992)) (cc_19_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_19_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_19_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_19_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_19_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_19_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_19_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_19_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_19_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_19_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_19_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_19_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_19_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_19_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_19_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_19_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_19_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_19_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_19_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_19_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_19_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_19_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_19_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_19_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_19_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_19_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_19_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_19_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_19_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_19_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_19_0 p) (Nat.blt p 32)
def f_19 : Nat → Nat × Nat := unpackForestF 0x7de8e7ef46bf7939fbc1c802d2fd6693f5959fac2cfac97fd64bbf3929f9c14fac94fd64a3f036df81b0fc4db3e027df0019f58a9fac547d86dbec361f6130fb4db3d807dec02ef5829fac1440168fe8a4ef45237a24a7d105200a4bf38a4f9c127b86bfdc35df289cf940e7b86a7dc351ee124f851b7c28c3e246cf08a7784067b82a7dc151eea36f75187ba4c3de46cee8277740bbb80a7dc05100523f5516bb56d9d5457ebdaf7651b3af2a7d846cebc29f5515baa6b5d5356ea89cf540e40147fcb35ae9d3672cd5fa14bdd236ce84a9f44db3a10a7cb356e59a7f2cd3b9669bcb25ae592b72c91b994adcb23ee5894f2c0a401477c045ae48a8724143808adc035ae3d28700d5b804b5c6250e012b7008fb80473c4019e00a1f0c55b80283c1a51e0c1770010f810adc00410051bea915f546afbe25cd51a3ef49335468dbc24cd51a2ed48ff72257b9123dc815ee408f6a47db7b4bdbda3ed48f76d033b5133dac176d40cf54689b4344d512d6ccd13544afae234d8da26b856f61689ae153d7da26b816f5d689ae053d512b6a893b5449baa23ed5da26a88f754253aa02900519e84d3f42697a8568d09a3e9d15342687a114ed08a36844fb4226da1b4fd0da5e8d5a34368fa2454d0da1e84064012979a35bcfa3167c5bb346af9a25acd0ad66855b394ad9a13ecd09b66ad6f356af9a0190049de64db6ec8af98135bb1ade471bb2d28b91c6cc8e316531b3298c191a62c8cb76465b7232d992018c8cb15d8d5f212697634bbb1a3dd856b1c6db8e355bb0abe1297f196d984a5bc5c3061295f144b98a050c49b26240a3094a78635ec31a961893b0c48586152c2522e1216f090a776156c0a33604d9b036d981b54c0d2a60459aec27f8036cbf22bdfc97afc6ad7e256bb09f5e71aaf92d979c66bcdb55e6d9af46b17a254bccb35d84deec26d7612dbb5adddd1b2ed6af7601900499db916ee86c57416eb722bdb896adc2b56e156b8dab5b853adc2956e146b70a15bb16edd8af6e01900495db45168f8b766b6eb5caad9adb2cd6c569b6cb4db059a98acd2dd6696db34b659c062cd2c547c57b2e36d1ed5ec928947b4fa3da3d1e56ac48db62455a3cabd62d7ec18d958b5bafc30562d5ebc6b95e050aea325740e2b16a75a34ead1a156897ab44a55a152ac5a2d6216eb10a747956aaab355519aab8d955c54aadaa55459a8f29f5435ea922b548d5aa58d952257a3ca751e52a9aad55016ca6ab35351aa9a8cd4dc58a6daa53459a8f28f47946a54ab52a5529503147942a3c96d2116e916d948457a3c0c80248e7369f39b4ba2eb44e6d1e898a939b439cd25ce690e7347739a339cc275004ae812b9401239cc234e60fa7b2973e14c9eca1ce60da7469f3a34b9deb44e8d1e758a93a3439cc1700212e5c6b737c629bc374b8d5e6d48d2e25b9ad334b88ee694cd2e233970ad4b816a632573215498c91cb815a614ad2e03e9701b4bad6e5d6af2e02e0041dcb4db6048af2c035811adc971ba5508b25c6c92e314a31b2518c12596292c374961b64b0d92602c92c31408d5e490690234b811a3c8c1324548d0225b90d334088ee410d91f2668fcad47c092044670205a8e9b6c74d56040af10a5f8ddb644296e352c110a578c92e464542306c91812888529c54d7a2a6a51524e8a92145414a2148b1095b884a9c4c552212571116c888b2444552212470205686a33434d9a1b6d90db5486d2a43419a0407f0c36c8522bc2c97a146ad0a2568101f4171aa110d905c6682db5416d9a0c6b10625482c334080de0406d0335b81e3640cd5e0405d0201d00419bd716e006c50006e7ae2bbfc959eb4b6fe2667ad25bf4999eb486f595a7ac2d3e84edf52a8fa1337ac2b3e4d59eb09cf584a7ac233d6109ec8b6f64577ac170020ade908ac745b771b73cc155dc6d8ee362789b63c4d81dc2c4ee06e77036bb81b1dd058ee06263a2bbb51b58e6aeec044639a7b1cd1dd50b8ea2566392dba49998e496e806c7353339c569cd048c72436382d3931b5c98aac70576c1afb8d1b1b06b6e21606c1abb82d71c12a0dfc646fc9c360d4db969cdcb426e52f372949b90a4d83456c0adb6054db52a8d813b6c4b6362591b12a8d81336382b353599a98ccd546c6aa2a354d51a90ccc704f69daf347159a36acd246c68d2bb1c1398e094ccd6a67c36333599998d4ccc6666a2c334d51990ccc704763823328159940a8ca02c6382132116d916d8c84576381731c07401046c604c629a2b14114028b6c40645fdb6afe989854c0bf9625fc372fe1b57f0d8c003c5fc3100515d7d0b8bdb565ec1a804d6d790a8b846d5c1312ec981702c4b806e5c036ae01b171098b8062009abadc1b168accb44665a022ad3159696b4b4044009a7acc1b15f8ccafb6657dab2be0d5606acb025a57c1a004d2d48ad4ae06c522b32911a9590d8a4466521b52ac1b1486cca425254d28290549480bca405d52e2b296d694b6aca5a5a52d2b290171490c8a4052009a3a8c0d14069ca0242500a1280139410a8a00424c62a278d113d4689e06c4c5b32751513106a9aa3e4d51926a4c935064993444cda226496931068013434bc2224cd3d2d0689334b4aeb424cd1d278a89434449c1a24cd0c024b48e35b486362429b1210d88e35747c2e23a9151d2b48e2560092122516d176d88ba6c45c3622515d150b889b4544cad2249580246488044415a7a1c0d10569686568415a3a111510968884034415a1a0a909054640115a3cdada011b1002d88006c3cdab9e6968fb4ac7e14a3ec921e68c8f90b87a2453d0ad1ea550f52887a1223ccab004508e18b67736c3b8b61dc1b0e18ae70a5a3a52b1d4528e924870a4239c2e1c4d14e22b47195438ca21c44c8e12ac0113237c221aad3cdd0686ab4b36ab41b4170d568e6b45435da21ac0d0d56860105a342369a1154d06da683550082b914d7ccd8d84535b329361949808a6ae63b5c31d28187190c34706235430d1a114d4cbb69c602342eda1176974bb2a45e1502ec29114d148a4be5c36c2292d96adb0b56c0452572c9a8164970ae6c85724c2bd2a15c9108a4a65335d299271548d0a64845315229ca814c1488a48a50c54285b6142d90a16a84523f271aa1389b09c4c84e2542291d9291a0948c04a45425da0128d50956804a2542291b924d408b68845a6c23d2011c8d08b4c84623422d2a1148cc020ac40d6620633102d548168a4146c20a2a104d50810cc0104f1f9af0fc974718ac38b561ed2a0e296c796d838a571ca2d0e5158726ac3934e1c92d0e49587148a0104e008250c75a86c6d83606c18eb30c71a8638cc31b5d18da68c6d14648b03235418c3300411c5f47a2f93017c180041184e6b62e04416a360b41b04e6ae2ba4915d2289c1585149e28a4b14dae0a291c51486270541381e09c0d0020841f4660fa2b07cd983e6ac2336c119aa08c9503e0cc21354109a20849503e0bc1fb5c0fda207c1580207e1e3440ba2d8749b02e8ae1bb5d0dd2f05cd58318b418c560c5ad062d583149c173460bd1b05c9580207c0103a062350531b0290d80c4660622d04b5a0250b80c456061b5030d98186b40c356079ac03c950180cc0db5806d2a030178194880c0560081b828928142400a0200081b00716c110a807b6c03c3600715c0c6920634500c2b00cd3c066960425c019a380cd0c030a80184c00c220040c8010260001f 10 11
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 1011 bds_19 (dagTraceF m_19 s_19 9 f_19) (cur_19 0) s_19 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_0 : treeBlockF 0 32 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_1 : treeBlockF 32 64 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_2 : treeBlockF 64 96 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_3 : treeBlockF 96 128 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_4 : treeBlockF 128 160 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_5 : treeBlockF 160 192 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_6 : treeBlockF 192 224 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_7 : treeBlockF 224 256 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_8 : treeBlockF 256 288 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_9 : treeBlockF 288 320 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_10 : treeBlockF 320 352 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_11 : treeBlockF 352 384 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_12 : treeBlockF 384 416 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_13 : treeBlockF 416 448 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_14 : treeBlockF 448 480 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_15 : treeBlockF 480 512 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_16 : treeBlockF 512 544 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_17 : treeBlockF 544 576 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_18 : treeBlockF 576 608 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_19 : treeBlockF 608 640 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_20 : treeBlockF 640 672 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_21 : treeBlockF 672 704 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_22 : treeBlockF 704 736 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_23 : treeBlockF 736 768 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_24 : treeBlockF 768 800 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_25 : treeBlockF 800 832 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_26 : treeBlockF 832 864 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_27 : treeBlockF 864 896 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_28 : treeBlockF 896 928 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_29 : treeBlockF 928 960 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_30 : treeBlockF 960 992 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_31 : treeBlockF 992 1011 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
theorem nj_19_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_19_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_19_1 h1 h2)
theorem nj_19_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_1 (fun _ h1 h2 => treeBlockF_at nb_19_2 h1 h2)
theorem nj_19_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_2 (fun _ h1 h2 => treeBlockF_at nb_19_3 h1 h2)
theorem nj_19_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_3 (fun _ h1 h2 => treeBlockF_at nb_19_4 h1 h2)
theorem nj_19_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_4 (fun _ h1 h2 => treeBlockF_at nb_19_5 h1 h2)
theorem nj_19_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_5 (fun _ h1 h2 => treeBlockF_at nb_19_6 h1 h2)
theorem nj_19_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_6 (fun _ h1 h2 => treeBlockF_at nb_19_7 h1 h2)
theorem nj_19_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_7 (fun _ h1 h2 => treeBlockF_at nb_19_8 h1 h2)
theorem nj_19_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_8 (fun _ h1 h2 => treeBlockF_at nb_19_9 h1 h2)
theorem nj_19_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_9 (fun _ h1 h2 => treeBlockF_at nb_19_10 h1 h2)
theorem nj_19_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_10 (fun _ h1 h2 => treeBlockF_at nb_19_11 h1 h2)
theorem nj_19_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_11 (fun _ h1 h2 => treeBlockF_at nb_19_12 h1 h2)
theorem nj_19_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_12 (fun _ h1 h2 => treeBlockF_at nb_19_13 h1 h2)
theorem nj_19_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_13 (fun _ h1 h2 => treeBlockF_at nb_19_14 h1 h2)
theorem nj_19_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_14 (fun _ h1 h2 => treeBlockF_at nb_19_15 h1 h2)
theorem nj_19_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_15 (fun _ h1 h2 => treeBlockF_at nb_19_16 h1 h2)
theorem nj_19_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_16 (fun _ h1 h2 => treeBlockF_at nb_19_17 h1 h2)
theorem nj_19_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_17 (fun _ h1 h2 => treeBlockF_at nb_19_18 h1 h2)
theorem nj_19_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_18 (fun _ h1 h2 => treeBlockF_at nb_19_19 h1 h2)
theorem nj_19_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_19 (fun _ h1 h2 => treeBlockF_at nb_19_20 h1 h2)
theorem nj_19_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_20 (fun _ h1 h2 => treeBlockF_at nb_19_21 h1 h2)
theorem nj_19_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_21 (fun _ h1 h2 => treeBlockF_at nb_19_22 h1 h2)
theorem nj_19_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_22 (fun _ h1 h2 => treeBlockF_at nb_19_23 h1 h2)
theorem nj_19_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_23 (fun _ h1 h2 => treeBlockF_at nb_19_24 h1 h2)
theorem nj_19_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_24 (fun _ h1 h2 => treeBlockF_at nb_19_25 h1 h2)
theorem nj_19_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_25 (fun _ h1 h2 => treeBlockF_at nb_19_26 h1 h2)
theorem nj_19_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_26 (fun _ h1 h2 => treeBlockF_at nb_19_27 h1 h2)
theorem nj_19_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_27 (fun _ h1 h2 => treeBlockF_at nb_19_28 h1 h2)
theorem nj_19_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_28 (fun _ h1 h2 => treeBlockF_at nb_19_29 h1 h2)
theorem nj_19_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_29 (fun _ h1 h2 => treeBlockF_at nb_19_30 h1 h2)
theorem nj_19_31 : ∀ i, 0 ≤ i → i < 1011 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_30 (fun _ h1 h2 => treeBlockF_at nb_19_31 h1 h2)
theorem nc_19 : ∀ i, 0 ≤ i → i < 1011 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := nj_19_31
theorem lb_19 : LowerBin m_19 s_19 g_19 10 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def g_20 : Nat := 0x1517177f17371fff
def ep_20 : Nat := 0x220088000000268000008c800020068002000e00406060806040e0010121220123210001514144014041000
theorem epk_20 : ep_20 = edgePack fullMask g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_19, s_19, 10, g_19)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_19
theorem sub_20 : ∀ b ∈ bds_20, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x7f 1 1 1 1 6 63 7 127
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 fullMask g_20 ep_20 0 bds_20 (dagTraceF fullMask rootStock 10 f_20) (cur_20 0) rootStock 10 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 fullMask g_20 ep_20 bds_20 0 (dagTraceF fullMask rootStock 10 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin fullMask rootStock g_20 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def wg : List Gate := [⟨GateOp.or, [2, 3]⟩, ⟨GateOp.and, [6, 0]⟩, ⟨GateOp.and, [3, 2]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.or, [4, 8]⟩, ⟨GateOp.and, [7, 9]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.or, [0, 2]⟩, ⟨GateOp.and, [13, 10]⟩, ⟨GateOp.and, [12, 11]⟩, ⟨GateOp.and, [14, 1]⟩, ⟨GateOp.or, [16, 15]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (3941132416 * 2 ^ 32 + 3905478656) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (3941132416 * 2 ^ 32 + 3905478656)) (12 - 1) := by
  rw [show canon fullMask (3941132416 * 2 ^ 32 + 3905478656) = g_20 by decide]
  exact lb_20

end PEqualNP.Outside.L_meta_93280

theorem PEqualNP.Outside.L_meta_93280 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132416 * 2 ^ 32 + 3905478656) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132416 * 2 ^ 32 + 3905478656) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_93280.table2_from_lowerBin (3941132416 * 2 ^ 32 + 3905478656) 12 PEqualNP.Outside.L_meta_93280.root_lb PEqualNP.Outside.L_meta_93280.wg 17 rfl PEqualNP.Outside.L_meta_93280.wfits PEqualNP.Outside.L_meta_93280.weval
