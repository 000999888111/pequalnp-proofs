import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_93308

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

def m_0 : Nat := 0x4040404040404040
def s_0 : List Nat := [0x40004000400040, 0x404000004040, 0x40404040]
def g_0 : Nat := 0x4000404040
def ep_0 : Nat := 0x40400000000040000040000000004000400000000000000000000000000000000000000000000000000000
theorem epk_0 : ep_0 = edgePack 0x4040404040404040 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0x4040404040404040 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_3 : Nat := 0xc0c00000c0c0
def s_3 : List Nat := [0x404000004040, 0xc0000000c0, 0xc0c0]
def g_3 : Nat := 0x40000040c0
def ep_3 : Nat := 0x408000000000000000000000004000000080000000000000000000000000000000000000004000004000
theorem epk_3 : ep_3 = edgePack 0xc0c00000c0c0 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0xc0c00000c0c0 &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_4 : Nat := 0xf0000000f00000
def s_4 : List Nat := [0x50000000500000, 0x30000000300000, 0xf00000]
def g_4 : Nat := 0x10000000700000
def ep_4 : Nat := 0x60000000000000000000000000000000000000000000000000000000100000002000000010000000400000
theorem epk_4 : ep_4 = edgePack 0xf0000000f00000 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xf0000000f00000 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_5 : Nat := 0x2222222200000000
def s_5 : List Nat := [0x202020200000000, 0x22002200000000, 0x222200000000]
def g_5 : Nat := 0x2022200000000
def ep_5 : Nat := 0x220000000000002002000000000000202000000000000000000000000000000000000000000
theorem epk_5 : ep_5 = edgePack 0x2222222200000000 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0x2222222200000000 &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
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

def m_6 : Nat := 0xa0a0a0a
def s_6 : List Nat := [0x2020202, 0xa000a, 0xa0a]
def g_6 : Nat := 0x2020a
def ep_6 : Nat := 0x2080000000000020008000000000000000000000000000202000000000000000000
theorem epk_6 : ep_6 = edgePack 0xa0a0a0a g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_6 : KnownBin bds_6 := by intro b hb; simp [bds_6] at hb
theorem sub_6 : ∀ b ∈ bds_6, 0xa0a0a0a &&& b.1 = b.1 := by intro b hb; simp [bds_6] at hb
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

def m_7 : Nat := 0xc0c0c0c0
def s_7 : List Nat := [0x40404040, 0xc000c0, 0xc0c0]
def g_7 : Nat := 0x4040c0
def ep_7 : Nat := 0x40800000000000400080000000000000000000000000000000000000000000404000
theorem epk_7 : ep_7 = edgePack 0xc0c0c0c0 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_7 : KnownBin bds_7 := by intro b hb; simp [bds_7] at hb
theorem sub_7 : ∀ b ∈ bds_7, 0xc0c0c0c0 &&& b.1 = b.1 := by intro b hb; simp [bds_7] at hb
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

def m_9 : Nat := 0xf0f00000
def s_9 : List Nat := [0x50500000, 0x30300000, 0xf00000]
def g_9 : Nat := 0x10700000
def ep_9 : Nat := 0x600000000000000000000000000000102000000000000010400000
theorem epk_9 : ep_9 = edgePack 0xf0f00000 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_9 : KnownBin bds_9 := by intro b hb; simp [bds_9] at hb
theorem sub_9 : ∀ b ∈ bds_9, 0xf0f00000 &&& b.1 = b.1 := by intro b hb; simp [bds_9] at hb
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

def m_10 : Nat := 0xf0f000000000
def s_10 : List Nat := [0x505000000000, 0x303000000000, 0xf000000000]
def g_10 : Nat := 0x107000000000
def ep_10 : Nat := 0x6000000000000000000000000000001020000000000000104000000000
theorem epk_10 : ep_10 = edgePack 0xf0f000000000 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_10 : KnownBin bds_10 := by intro b hb; simp [bds_10] at hb
theorem sub_10 : ∀ b ∈ bds_10, 0xf0f000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_10] at hb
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

def m_11 : Nat := 0xff0000000000
def s_11 : List Nat := [0x550000000000, 0x330000000000, 0xf0000000000]
def g_11 : Nat := 0x170000000000
def ep_11 : Nat := 0x6000000000000001200000000000000140000000000
theorem epk_11 : ep_11 = edgePack 0xff0000000000 g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_11 : KnownBin bds_11 := by intro b hb; simp [bds_11] at hb
theorem sub_11 : ∀ b ∈ bds_11, 0xff0000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_11] at hb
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

def m_12 : Nat := 0xff000000000000
def s_12 : List Nat := [0x55000000000000, 0x33000000000000, 0xf000000000000]
def g_12 : Nat := 0x17000000000000
def ep_12 : Nat := 0x600000000000000120000000000000014000000000000
theorem epk_12 : ep_12 = edgePack 0xff000000000000 g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_12 : KnownBin bds_12 := by intro b hb; simp [bds_12] at hb
theorem sub_12 : ∀ b ∈ bds_12, 0xff000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_12] at hb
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

def m_13 : Nat := 0x2222222222222222
def s_13 : List Nat := [0x202020202020202, 0x22002200220022, 0x222200002222, 0x22222222]
def g_13 : Nat := 0x2022200220222
def ep_13 : Nat := 0x20000000000220000002000002002000220020000202000000020000000000000000000000000000000000
theorem epk_13 : ep_13 = edgePack 0x2222222222222222 g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_13 : ∀ b ∈ bds_13, 0x2222222222222222 &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_13 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 0 bds_13 (dagTraceF m_13 s_13 4 f_13) (cur_13 0) s_13 4 = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_13 g_13 ep_13 bds_13 0 (dagTraceF m_13 s_13 4 f_13) cur_13 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_13 : LowerBin m_13 s_13 g_13 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0x4444444444444444
def s_14 : List Nat := [0x404040404040404, 0x44004400440044, 0x444400004444, 0x44444444]
def g_14 : Nat := 0x404044404444444
def ep_14 : Nat := 0x40400000000040000040000000004000400000040404000400000000000000000000000000000000000000
theorem epk_14 : ep_14 = edgePack 0x4444444444444444 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_14 : ∀ b ∈ bds_14, 0x4444444444444444 &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 4 f_14) (cur_14 0) s_14 4 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 4 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xa0a0a0a0a0a0a0a
def s_15 : List Nat := [0x202020202020202, 0xa000a000a000a, 0xa0a00000a0a, 0xa0a0a0a]
def g_15 : Nat := 0x202020002020a
def ep_15 : Nat := 0x800000200000002080002000000020008000000000000000000020202000202000000000000000000
theorem epk_15 : ep_15 = edgePack 0xa0a0a0a0a0a0a0a g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_15 : ∀ b ∈ bds_15, 0xa0a0a0a0a0a0a0a &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_15 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 0 bds_15 (dagTraceF m_15 s_15 4 f_15) (cur_15 0) s_15 4 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_15 g_15 ep_15 bds_15 0 (dagTraceF m_15 s_15 4 f_15) cur_15 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_15 : LowerBin m_15 s_15 g_15 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xa0a0a0a0a0a0a0a0
def s_16 : List Nat := [0x2020202020202020, 0xa000a000a000a0, 0xa0a00000a0a0, 0xa0a0a0a0]
def g_16 : Nat := 0x20002000a0
def ep_16 : Nat := 0x200080000000200000008000000020002000a0000000000000000000000020002000000000000000000000
theorem epk_16 : ep_16 = edgePack 0xa0a0a0a0a0a0a0a0 g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_16 : ∀ b ∈ bds_16, 0xa0a0a0a0a0a0a0a0 &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 4 f_16) (cur_16 0) s_16 4 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 4 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xc0c0c0c0c0c0c0c0
def s_17 : List Nat := [0x4040404040404040, 0xc000c000c000c0, 0xc0c00000c0c0, 0xc0c0c0c0]
def g_17 : Nat := 0x40004040c0
def ep_17 : Nat := 0x40408000000040000040800000004000400080000000000000000000000000000000000000004000404000
theorem epk_17 : ep_17 = edgePack 0xc0c0c0c0c0c0c0c0 g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_2, s_2, 4, g_2), (m_3, s_3, 4, g_3), (m_7, s_7, 4, g_7)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_0
  · exact lb_2
  · exact lb_3
  · exact lb_7
theorem sub_17 : ∀ b ∈ bds_17, 0xc0c0c0c0c0c0c0c0 &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_17_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0158025f32648f247823c0ed97223711ac6ce46703381944ca04cca4111088233d21d0cd886c03601a08d006803210ce4070001 0x1f0301c1407a746d082c9d0a420b1e838e81c6c0e35071a405380a94054678a1034f82a7a0d2e0696830e550621429301087075d0321c150808a85003a680c44061a164c03a4814340a1201d25b68206496920875340a94054602a2815103a7c99320e9714488089c1c4d641f030e8186c80326017050a8284c2822020f0107542801d340222010d092601d240a1a050901a680434020a28d001a680444020a220b028480f4e59a1038e554621d4e4ca1074f41a740d36069a834d03a5c4122482701128088c8042061f070f4f05c142a0a1304088183c0c1d2ca0074900888042424980749018680c240a920109008285a400a92011100828152406120305094601524061a0305060780c340c26011102c9c6a420b1f188c83a9c51420e9f104c83a5a152a0a93054942a48384e0225011185084203e061d030d82064142e0e1685078283a0e3f031d818de8466153f029d814de4266152f06958349dc2461c3f021d810dd70661c2f06158309ce0461c1f0a0d8505c1026000f 13 8191 5 31 10 1023 17 131071
def cc_17_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8208205194844804801790e4083004000000 0xf4d03a501d180e8a07440327039340c7c063d02a4ce5041a7319310a96d44a42a4af1210224b61041872b0310e16d20a4384a80218920058d01a880d3403a4ced042c9a064a0323019140c88163e8519015382a9b313e069d034d9e264052e029681125a082142934108707650321c151408c49002c680544029a038d00a68052489a0038d00a880524 12 4095 5 31 10 1023 17 131071
def cur_17 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_17_1 (Nat.sub p 32)) (cc_17_0 p) (Nat.blt p 32)
def f_17 : Nat → Nat × Nat := unpackForestF 0xa529a42906339741953e9419053377428b407642754e7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c423c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 6 10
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

def m_18 : Nat := 0xaa00aa00aa00aa
def s_18 : List Nat := [0x22002200220022, 0xa000a000a000a, 0xaa000000aa, 0xaa00aa]
def g_18 : Nat := 0x20022002200aa
def ep_18 : Nat := 0x20008800000020000000880000000000000000000200000000000000020022002200000000000000000000
theorem epk_18 : ep_18 = edgePack 0xaa00aa00aa00aa g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_18 : ∀ b ∈ bds_18, 0xaa00aa00aa00aa &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_18 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 0 bds_18 (dagTraceF m_18 s_18 4 f_18) (cur_18 0) s_18 4 = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_18 g_18 ep_18 bds_18 0 (dagTraceF m_18 s_18 4 f_18) cur_18 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_18 : LowerBin m_18 s_18 g_18 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xcc00cc00cc00cc
def s_19 : List Nat := [0x44004400440044, 0xc000c000c000c, 0xcc000000cc, 0xcc00cc]
def g_19 : Nat := 0x40044004400cc
def ep_19 : Nat := 0x40008800000040000000880000000000000000000400000000000000000000000000000004004400440000
theorem epk_19 : ep_19 = edgePack 0xcc00cc00cc00cc g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_19 : ∀ b ∈ bds_19, 0xcc00cc00cc00cc &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_19 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 0 bds_19 (dagTraceF m_19 s_19 4 f_19) (cur_19 0) s_19 4 = true := by decide +kernel
theorem nc_19 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_19 g_19 ep_19 bds_19 0 (dagTraceF m_19 s_19 4 f_19) cur_19 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_19 : LowerBin m_19 s_19 g_19 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0xf000f000f000f0
def s_20 : List Nat := [0x50005000500050, 0x30003000300030, 0xf0000000f0, 0xf000f0]
def g_20 : Nat := 0x100070007000f0
def ep_20 : Nat := 0x60008000000060000000800000000000000000000000000000000000100020002000000010004000400000
theorem epk_20 : ep_20 = edgePack 0xf000f000f000f0 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1), (m_2, s_2, 4, g_2), (m_4, s_4, 4, g_4), (m_8, s_8, 4, g_8)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_1
  · exact lb_2
  · exact lb_4
  · exact lb_8
theorem sub_20 : ∀ b ∈ bds_20, 0xf000f000f000f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_20_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0258025f32e093249823c8ed97603b01d04e047003611a46ca44cca6013009424a025012048844021e8ce486c33220ce4070001 0x320018c01a80f93403a746d2a168c07420725409182c7c0e3d0aa53c5181a7c0d3d0697054a41a440d2106903a0f4387240350e18830b5104a141d180a83d001c601c40401205d002a601c40140a07d380e9ada4d0724a89141c82063d691ab25342a9259450aa0814f5826a044e0226810f8387204320218810c0385478260e0d08059529815400320018c0388080340b1805480386018140718014c00a4006400318035010268074e59a528d180e840e4a4d23078f81c7a913d0a9c904d42a620d2d449287128f08c0c3e061e830b838520c22061083080383410163126039009690074002a0014c038802834069803480386018240b18010c008400540029805100506815200610030401a600d200a18060900c9c6a4a2d23019081c7c523a211b038c82a9439460a9d0c4d83a5c152d0e2508118387410360a17050b4283c1c190a09050442820063f071dd08dc0c66053f0a9dc84dc0a660d2f0a95b849c1a46043f0e1dae0dc08660c2f0e159c09c1846141f0e0d8205c2826000f 13 8191 5 31 10 1023 17 131071
def cc_20_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc1f826ccc08891009c92024038832003 0x3d380e9a064e0326818f81c7206320318818c2a29a154984a2855040a7b31350696c0496909a1c49502287104087ad0350616a60941e800e300aa03e4902e9c074d9d2683926148a0e41031ecc8d40a9c054d029f054e40a6405310298054a9e24d284d0e24961143882043d601a85074702b104c0e20019000c6015407c9a038c00a600520 11 2047 5 31 10 1023 17 131071
def cur_20 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_20_1 (Nat.sub p 32)) (cc_20_0 p) (Nat.blt p 32)
def f_20 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 43 bds_20 (dagTraceF m_20 s_20 6 f_20) (cur_20 0) s_20 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_0 : treeBlockF 0 32 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 43 (dagTraceF m_20 s_20 6 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_1 : treeBlockF 32 43 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 43 (dagTraceF m_20 s_20 6 f_20) cur_20) = true := by decide +kernel
theorem nj_20_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 43 (dagTraceF m_20 s_20 6 f_20) cur_20) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_20_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_20_1 h1 h2)
theorem nc_20 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 43 (dagTraceF m_20 s_20 6 f_20) cur_20) i = true := nj_20_1
theorem lb_20 : LowerBin m_20 s_20 g_20 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xcccc0000cccc
def s_21 : List Nat := [0x444400004444, 0xc0c00000c0c, 0xcc000000cc, 0xcccc]
def g_21 : Nat := 0x444000044cc
def ep_21 : Nat := 0x408800000000000000000000004000000088000004000000000000000000000000000000044400004400
theorem epk_21 : ep_21 = edgePack 0xcccc0000cccc g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_21 : ∀ b ∈ bds_21, 0xcccc0000cccc &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_21 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 0 bds_21 (dagTraceF m_21 s_21 4 f_21) (cur_21 0) s_21 4 = true := by decide +kernel
theorem nc_21 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_21 g_21 ep_21 bds_21 0 (dagTraceF m_21 s_21 4 f_21) cur_21 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_21 : LowerBin m_21 s_21 g_21 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0xf0f00000f0f0
def s_22 : List Nat := [0x505000005050, 0x303000003030, 0xf0000000f0, 0xf0f0]
def g_22 : Nat := 0x1070000050f0
def ep_22 : Nat := 0x4080000000000000000000000060000000a0000000000000000000001020000000000000104000005000
theorem epk_22 : ep_22 = edgePack 0xf0f00000f0f0 g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_22 : ∀ b ∈ bds_22, 0xf0f00000f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_22 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 0 bds_22 (dagTraceF m_22 s_22 4 f_22) (cur_22 0) s_22 4 = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_22 g_22 ep_22 bds_22 0 (dagTraceF m_22 s_22 4 f_22) cur_22 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_22 : LowerBin m_22 s_22 g_22 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xf0f00000f0f00000
def s_23 : List Nat := [0x5050000050500000, 0x3030000030300000, 0xf0000000f00000, 0xf0f00000]
def g_23 : Nat := 0x1010000010700000
def ep_23 : Nat := 0x60000000000000000000000000000000600000000000000000000010100000102000001010000010400000
theorem epk_23 : ep_23 = edgePack 0xf0f00000f0f00000 g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_23 : ∀ b ∈ bds_23, 0xf0f00000f0f00000 &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_23 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 0 bds_23 (dagTraceF m_23 s_23 4 f_23) (cur_23 0) s_23 4 = true := by decide +kernel
theorem nc_23 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_23 g_23 ep_23 bds_23 0 (dagTraceF m_23 s_23 4 f_23) cur_23 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_23 : LowerBin m_23 s_23 g_23 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0xff000000ff00
def s_24 : List Nat := [0x550000005500, 0x330000003300, 0xf0000000f00, 0xff00]
def g_24 : Nat := 0x170000005700
def ep_24 : Nat := 0x400000000000000000000000000000000000000006000000020000001200000002000000140000005400
theorem epk_24 : ep_24 = edgePack 0xff000000ff00 g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_11, s_11, 4, g_11)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_11
theorem sub_24 : ∀ b ∈ bds_24, 0xff000000ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_24 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 0 bds_24 (dagTraceF m_24 s_24 4 f_24) (cur_24 0) s_24 4 = true := by decide +kernel
theorem nc_24 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_24 g_24 ep_24 bds_24 0 (dagTraceF m_24 s_24 4 f_24) cur_24 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_24 : LowerBin m_24 s_24 g_24 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0xff000000ff0000
def s_25 : List Nat := [0x55000000550000, 0x33000000330000, 0xf0000000f0000, 0xff0000]
def g_25 : Nat := 0x17000000770000
def ep_25 : Nat := 0x60000000000000000000000000000000000000000600000000000000120000002200000014000000440000
theorem epk_25 : ep_25 = edgePack 0xff000000ff0000 g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_25 : ∀ b ∈ bds_25, 0xff000000ff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_25 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_25 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 0 bds_25 (dagTraceF m_25 s_25 4 f_25) (cur_25 0) s_25 4 = true := by decide +kernel
theorem nc_25 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_25 g_25 ep_25 bds_25 0 (dagTraceF m_25 s_25 4 f_25) cur_25 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_25 : LowerBin m_25 s_25 g_25 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0xaaaaaaaa
def s_26 : List Nat := [0x22222222, 0xa0a0a0a, 0xaa00aa, 0xaaaa]
def g_26 : Nat := 0x2202aa
def ep_26 : Nat := 0x28800000000002200a8000000000000020000000000002202000000000000000000
theorem epk_26 : ep_26 = edgePack 0xaaaaaaaa g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_26 : ∀ b ∈ bds_26, 0xaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_26 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 0 bds_26 (dagTraceF m_26 s_26 4 f_26) (cur_26 0) s_26 4 = true := by decide +kernel
theorem nc_26 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_26 g_26 ep_26 bds_26 0 (dagTraceF m_26 s_26 4 f_26) cur_26 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_26 : LowerBin m_26 s_26 g_26 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xaaaaaaaa00000000
def s_27 : List Nat := [0x2222222200000000, 0xa0a0a0a00000000, 0xaa00aa00000000, 0xaaaa00000000]
def g_27 : Nat := 0x2022200000000
def ep_27 : Nat := 0x220000000000002002000000000000202000000000000020222000000000000000000000000
theorem epk_27 : ep_27 = edgePack 0xaaaaaaaa00000000 g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_27 : ∀ b ∈ bds_27, 0xaaaaaaaa00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_27 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 0 bds_27 (dagTraceF m_27 s_27 4 f_27) (cur_27 0) s_27 4 = true := by decide +kernel
theorem nc_27 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_27 g_27 ep_27 bds_27 0 (dagTraceF m_27 s_27 4 f_27) cur_27 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_27 : LowerBin m_27 s_27 g_27 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xcccccccc
def s_28 : List Nat := [0x44444444, 0xc0c0c0c, 0xcc00cc, 0xcccc]
def g_28 : Nat := 0x44444cc
def ep_28 : Nat := 0x40880000000000400088000000000400000000000000000000000000000004444400
theorem epk_28 : ep_28 = edgePack 0xcccccccc g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 4, g_7)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_7
theorem sub_28 : ∀ b ∈ bds_28, 0xcccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_28 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_28 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 0 bds_28 (dagTraceF m_28 s_28 4 f_28) (cur_28 0) s_28 4 = true := by decide +kernel
theorem nc_28 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_28 g_28 ep_28 bds_28 0 (dagTraceF m_28 s_28 4 f_28) cur_28 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_28 : LowerBin m_28 s_28 g_28 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0x3333333300000000
def s_29 : List Nat := [0x1111111100000000, 0x303030300000000, 0x33003300000000, 0x333300000000]
def g_29 : Nat := 0x1113133300000000
def ep_29 : Nat := 0x220000000000002002000000000000202000000000000000000000000001110100000000000
theorem epk_29 : ep_29 = edgePack 0x3333333300000000 g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_29 : ∀ b ∈ bds_29, 0x3333333300000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_29 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_29 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 0 bds_29 (dagTraceF m_29 s_29 4 f_29) (cur_29 0) s_29 4 = true := by decide +kernel
theorem nc_29 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_29 g_29 ep_29 bds_29 0 (dagTraceF m_29 s_29 4 f_29) cur_29 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_29 : LowerBin m_29 s_29 g_29 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def m_30 : Nat := 0xf0f0f0f
def s_30 : List Nat := [0x5050505, 0x3030303, 0xf000f, 0xf0f]
def g_30 : Nat := 0x507070f
def ep_30 : Nat := 0x2080000000000020008000000000000000000000000000202000000000005040400
theorem epk_30 : ep_30 = edgePack 0xf0f0f0f g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_30 : ∀ b ∈ bds_30, 0xf0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_30 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_30 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 m_30 g_30 ep_30 0 bds_30 (dagTraceF m_30 s_30 4 f_30) (cur_30 0) s_30 4 = true := by decide +kernel
theorem nc_30 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_30 g_30 ep_30 bds_30 0 (dagTraceF m_30 s_30 4 f_30) cur_30 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_30 : LowerBin m_30 s_30 g_30 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def m_31 : Nat := 0xf0f0f0f0
def s_31 : List Nat := [0x50505050, 0x30303030, 0xf000f0, 0xf0f0]
def g_31 : Nat := 0x107050f0
def ep_31 : Nat := 0x408000000000006000a0000000000000000000000000102000000000000010405000
theorem epk_31 : ep_31 = edgePack 0xf0f0f0f0 g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 4, g_7)]
theorem kn_31 : KnownBin bds_31 := by
  intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_7
theorem sub_31 : ∀ b ∈ bds_31, 0xf0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_31 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_31 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV4 m_31 g_31 ep_31 0 bds_31 (dagTraceF m_31 s_31 4 f_31) (cur_31 0) s_31 4 = true := by decide +kernel
theorem nc_31 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_31 g_31 ep_31 bds_31 0 (dagTraceF m_31 s_31 4 f_31) cur_31 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_31 : LowerBin m_31 s_31 g_31 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_31 kn_31 sub_31 gl_31 rc_31 nc_31

def m_32 : Nat := 0xf0f0f0f000000000
def s_32 : List Nat := [0x5050505000000000, 0x3030303000000000, 0xf000f000000000, 0xf0f000000000]
def g_32 : Nat := 0x1010107000000000
def ep_32 : Nat := 0x60000000000000006000000000000000000000000010101020000000001010104000000000
theorem epk_32 : ep_32 = edgePack 0xf0f0f0f000000000 g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 4, g_8)]
theorem kn_32 : KnownBin bds_32 := by
  intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_8
theorem sub_32 : ∀ b ∈ bds_32, 0xf0f0f0f000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_32 : ∀ b ∈ bds_32, canon b.1 g_32 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_32 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_32 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_32 : dagCheckRootsV4 m_32 g_32 ep_32 0 bds_32 (dagTraceF m_32 s_32 4 f_32) (cur_32 0) s_32 4 = true := by decide +kernel
theorem nc_32 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_32 g_32 ep_32 bds_32 0 (dagTraceF m_32 s_32 4 f_32) cur_32 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_32 : LowerBin m_32 s_32 g_32 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_32 kn_32 sub_32 gl_32 rc_32 nc_32

def m_33 : Nat := 0xff00ff00
def s_33 : List Nat := [0x55005500, 0x33003300, 0xf000f00, 0xff00]
def g_33 : Nat := 0x15005700
def ep_33 : Nat := 0x42000000000000000000000000000400020000000000100002000000000015005400
theorem epk_33 : ep_33 = edgePack 0xff00ff00 g_33 := by decide +kernel
def bds_33 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_33 : KnownBin bds_33 := by intro b hb; simp [bds_33] at hb
theorem sub_33 : ∀ b ∈ bds_33, 0xff00ff00 &&& b.1 = b.1 := by intro b hb; simp [bds_33] at hb
theorem gl_33 : ∀ b ∈ bds_33, canon b.1 g_33 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_33] at hb
def cc_33_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_33_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_33_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_33 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_33_2 (Nat.sub p 64)) (cc_33_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_33_0 p) (Nat.blt p 32)
def f_33 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_33 : dagCheckRootsV4 m_33 g_33 ep_33 64 bds_33 (dagTraceF m_33 s_33 5 f_33) (cur_33 0) s_33 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_0 : treeBlockF 0 32 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 64 (dagTraceF m_33 s_33 5 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_1 : treeBlockF 32 64 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 64 (dagTraceF m_33 s_33 5 f_33) cur_33) = true := by decide +kernel
theorem nj_33_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 64 (dagTraceF m_33 s_33 5 f_33) cur_33) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_33_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_33_1 h1 h2)
theorem nc_33 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 64 (dagTraceF m_33 s_33 5 f_33) cur_33) i = true := nj_33_1
theorem lb_33 : LowerBin m_33 s_33 g_33 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_33 kn_33 sub_33 gl_33 rc_33 nc_33

def m_34 : Nat := 0xff00ff00000000
def s_34 : List Nat := [0x55005500000000, 0x33003300000000, 0xf000f00000000, 0xff00000000]
def g_34 : Nat := 0x17007700000000
def ep_34 : Nat := 0x60000000000000000000000000000600000000000000120022000000000014004400000000
theorem epk_34 : ep_34 = edgePack 0xff00ff00000000 g_34 := by decide +kernel
def bds_34 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 4, g_8)]
theorem kn_34 : KnownBin bds_34 := by
  intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_8
theorem sub_34 : ∀ b ∈ bds_34, 0xff00ff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_34 : ∀ b ∈ bds_34, canon b.1 g_34 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_34 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_34 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_34 : dagCheckRootsV4 m_34 g_34 ep_34 0 bds_34 (dagTraceF m_34 s_34 4 f_34) (cur_34 0) s_34 4 = true := by decide +kernel
theorem nc_34 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_34 g_34 ep_34 bds_34 0 (dagTraceF m_34 s_34 4 f_34) cur_34 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_34 : LowerBin m_34 s_34 g_34 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_34 kn_34 sub_34 gl_34 rc_34 nc_34

def m_35 : Nat := 0xff00ff0000000000
def s_35 : List Nat := [0x5500550000000000, 0x3300330000000000, 0xf000f0000000000, 0xff0000000000]
def g_35 : Nat := 0x1500170000000000
def ep_35 : Nat := 0x200000000000000000000000000040006000000000010001200000000001500140000000000
theorem epk_35 : ep_35 = edgePack 0xff00ff0000000000 g_35 := by decide +kernel
def bds_35 : List (Nat × List Nat × Nat × Nat) := [(m_11, s_11, 4, g_11)]
theorem kn_35 : KnownBin bds_35 := by
  intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_11
theorem sub_35 : ∀ b ∈ bds_35, 0xff00ff0000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_35 : ∀ b ∈ bds_35, canon b.1 g_35 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_35 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_35 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_35 : dagCheckRootsV4 m_35 g_35 ep_35 0 bds_35 (dagTraceF m_35 s_35 4 f_35) (cur_35 0) s_35 4 = true := by decide +kernel
theorem nc_35 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_35 g_35 ep_35 bds_35 0 (dagTraceF m_35 s_35 4 f_35) cur_35 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_35 : LowerBin m_35 s_35 g_35 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_35 kn_35 sub_35 gl_35 rc_35 nc_35

def m_36 : Nat := 0xffff0000
def s_36 : List Nat := [0x55550000, 0x33330000, 0xf0f0000, 0xff0000]
def g_36 : Nat := 0x15770000
def ep_36 : Nat := 0x620000000000000400000000000000102200000000000015440000
theorem epk_36 : ep_36 = edgePack 0xffff0000 g_36 := by decide +kernel
def bds_36 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 4, g_9)]
theorem kn_36 : KnownBin bds_36 := by
  intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_9
theorem sub_36 : ∀ b ∈ bds_36, 0xffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_36 : ∀ b ∈ bds_36, canon b.1 g_36 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_36 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_36 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_36 : dagCheckRootsV4 m_36 g_36 ep_36 0 bds_36 (dagTraceF m_36 s_36 4 f_36) (cur_36 0) s_36 4 = true := by decide +kernel
theorem nc_36 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_36 g_36 ep_36 bds_36 0 (dagTraceF m_36 s_36 4 f_36) cur_36 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_36 : LowerBin m_36 s_36 g_36 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_36 kn_36 sub_36 gl_36 rc_36 nc_36

def m_37 : Nat := 0xffff00000000
def s_37 : List Nat := [0x555500000000, 0x333300000000, 0xf0f00000000, 0xff00000000]
def g_37 : Nat := 0x177700000000
def ep_37 : Nat := 0x6000000000000006000000000000001222000000000000144400000000
theorem epk_37 : ep_37 = edgePack 0xffff00000000 g_37 := by decide +kernel
def bds_37 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 4, g_10)]
theorem kn_37 : KnownBin bds_37 := by
  intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_10
theorem sub_37 : ∀ b ∈ bds_37, 0xffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_37 : ∀ b ∈ bds_37, canon b.1 g_37 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_37 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_37 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_37 : dagCheckRootsV4 m_37 g_37 ep_37 0 bds_37 (dagTraceF m_37 s_37 4 f_37) (cur_37 0) s_37 4 = true := by decide +kernel
theorem nc_37 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_37 g_37 ep_37 bds_37 0 (dagTraceF m_37 s_37 4 f_37) cur_37 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_37 : LowerBin m_37 s_37 g_37 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_37 kn_37 sub_37 gl_37 rc_37 nc_37

def m_38 : Nat := 0xffff000000000000
def s_38 : List Nat := [0x5555000000000000, 0x3333000000000000, 0xf0f000000000000, 0xff000000000000]
def g_38 : Nat := 0x1517000000000000
def ep_38 : Nat := 0x2000000000000040600000000000010120000000000001514000000000000
theorem epk_38 : ep_38 = edgePack 0xffff000000000000 g_38 := by decide +kernel
def bds_38 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 4, g_12)]
theorem kn_38 : KnownBin bds_38 := by
  intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_12
theorem sub_38 : ∀ b ∈ bds_38, 0xffff000000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_38 : ∀ b ∈ bds_38, canon b.1 g_38 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_38 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_38 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_38 : dagCheckRootsV4 m_38 g_38 ep_38 0 bds_38 (dagTraceF m_38 s_38 4 f_38) (cur_38 0) s_38 4 = true := by decide +kernel
theorem nc_38 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_38 g_38 ep_38 bds_38 0 (dagTraceF m_38 s_38 4 f_38) cur_38 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_38 : LowerBin m_38 s_38 g_38 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_38 kn_38 sub_38 gl_38 rc_38 nc_38

def m_39 : Nat := 0x5555555555555555
def s_39 : List Nat := [0x1111111111111111, 0x505050505050505, 0x55005500550055, 0x555500005555, 0x55555555]
def g_39 : Nat := 0x1515155515555555
def ep_39 : Nat := 0x40400000000040000040000000004000400000040404000400000010101000100000000000000000000000
theorem epk_39 : ep_39 = edgePack 0x5555555555555555 g_39 := by decide +kernel
def bds_39 : List (Nat × List Nat × Nat × Nat) := [(m_14, s_14, 5, g_14)]
theorem kn_39 : KnownBin bds_39 := by
  intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_14
theorem sub_39 : ∀ b ∈ bds_39, 0x5555555555555555 &&& b.1 = b.1 := by intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_39 : ∀ b ∈ bds_39, canon b.1 g_39 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_39 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_39 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_39 : dagCheckRootsV4 m_39 g_39 ep_39 0 bds_39 (dagTraceF m_39 s_39 5 f_39) (cur_39 0) s_39 5 = true := by decide +kernel
theorem nc_39 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_39 g_39 ep_39 bds_39 0 (dagTraceF m_39 s_39 5 f_39) cur_39 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_39 : LowerBin m_39 s_39 g_39 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_39 kn_39 sub_39 gl_39 rc_39 nc_39

def m_40 : Nat := 0xaaaaaaaaaaaaaaaa
def s_40 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_40 : Nat := 0x20222002202aa
def ep_40 : Nat := 0x200088000002200000028800020020002200a8000202000000020000020222002202000000000000000000
theorem epk_40 : ep_40 = edgePack 0xaaaaaaaaaaaaaaaa g_40 := by decide +kernel
def bds_40 : List (Nat × List Nat × Nat × Nat) := [(m_13, s_13, 5, g_13), (m_18, s_18, 5, g_18), (m_16, s_16, 5, g_16), (m_15, s_15, 5, g_15), (m_27, s_27, 5, g_27), (m_26, s_26, 5, g_26), (m_1, s_1, 4, g_1), (m_5, s_5, 4, g_5), (m_6, s_6, 4, g_6)]
theorem kn_40 : KnownBin bds_40 := by
  intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_13
  · exact lb_18
  · exact lb_16
  · exact lb_15
  · exact lb_27
  · exact lb_26
  · exact lb_1
  · exact lb_5
  · exact lb_6
theorem sub_40 : ∀ b ∈ bds_40, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_40 : ∀ b ∈ bds_40, canon b.1 g_40 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_40_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e451a09fce3ec37d02f809ee0b5626a80d309a6034816900b6716c02d025886b1016202bc25684a911500a9c142c485010a020c22d522db40360001 0x31780c59031482c511b1401b5d02d680b5602d540a5e069742a4e0e9283a460a9080a3e028f409596c5441939384c5412d804a5f12524484183e060e41832120c47830160b448291609448210a9303a4403179a45d02d780b520ed342b490ed142b4106935d24906915424102568095902559a1510251809454c4b8d122161344849161144841140b878221206448113090019341e1000954160b04820120700c5e031480b596cd45a25d029680a5602955223e2c8c8095e68574294e0e52839460a509913e064e81936244c8092e024b4303e1e0c8482912084581d1e0684819120618016160545814120444848161100944591786c52549780a5a0295942520a9383a4a0e9182a42068f8723d4c57921520a5382942064e81939064d87131064981925060f81832160b448291609448210e53101441b140c250024d0c350024903b4c0ad00294c0e510481816050294c024d0f45e1b1481b5e38d48d25e2c9482a4e0a908723d068e81a36068d4a15e02568095624548294e1a534294c0e52839462051439440a508193e1c4f4192e064b4183e060c8581d12064581512044582c100903b4f22d380b4b02d1c2b431ad081a4f0292c0a470690c1a3f068ec1a37068cc594f0252c09471650c293f0e4ec39370a4cc192f064b8492d1413c084b0211c30430a0fc383b0e0dc2833060bc182b0609c18231607c581b1605c58130ed3c7b4e02d2c0b470ad0c6b420693c1a4e0292c0a470690c7a42068fc1a3b068dc1a331e53c094b0251c79430a4fc393b0e4dc2933064bc192b0649c19231213c084b0211c48430a0fc483d0e0ec3837120d42833060bc182e120b4481f1206c48171204c3b4f88d380b4b02d1c2b4384d081a4f0292c0a477890c1a3f0e8ec1a370a8cdc14f0252c09475c50c293f0e4ec39370a4cd112f064ac19271848c584f0212c08471210c283f0e0ec38370a0cc582f080b8182b0609c482304088581f1206c58171204c001f 15 32767 6 63 11 2047 18 262143
def cc_40_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xce91ad180006 0x74f074e174d064f064b064706430e3f1e3b0e371e33054f054b054705431d3f1d3b1d371d33b12f0d2b0d277923044f044b044704431c3f1c3b1c371c332c2f442e0c2b0c2724233c222c1f241b2c172413074f074e174d064f064b06490647064336410e3f163b0e371633054f054b05470543153f153b15371533352f0d2b0d273523044f044b04470443143f143b143a1437143614332c2f342e0c2b0c27242334222c1f241b2c1724130e501e48164006302c2c2420 12 4095 6 63 10 1023 16 65535
def cur_40 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_40_1 (Nat.sub p 32)) (cc_40_0 p) (Nat.blt p 32)
def f_40 : Nat → Nat × Nat := unpackForestF 0xb4e0b42f929f9250a43ea49094fc351c15dc13ec0160943945e925e9252915e9152092f81443c5e3b523a5e63503a52395e39523945393d0923184f20241843082e0822001f 5 11
set_option maxHeartbeats 0 in
theorem rc_40 : dagCheckRootsV4 m_40 g_40 ep_40 35 bds_40 (dagTraceF m_40 s_40 7 f_40) (cur_40 0) s_40 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_0 : treeBlockF 0 32 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 35 (dagTraceF m_40 s_40 7 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_1 : treeBlockF 32 35 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 35 (dagTraceF m_40 s_40 7 f_40) cur_40) = true := by decide +kernel
theorem nj_40_1 : ∀ i, 0 ≤ i → i < 35 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 35 (dagTraceF m_40 s_40 7 f_40) cur_40) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_40_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_40_1 h1 h2)
theorem nc_40 : ∀ i, 0 ≤ i → i < 35 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 35 (dagTraceF m_40 s_40 7 f_40) cur_40) i = true := nj_40_1
theorem lb_40 : LowerBin m_40 s_40 g_40 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_40 kn_40 sub_40 gl_40 rc_40 nc_40

def m_41 : Nat := 0x3333333333333333
def s_41 : List Nat := [0x1111111111111111, 0x303030303030303, 0x33003300330033, 0x333300003333, 0x33333333]
def g_41 : Nat := 0x1113133311331333
def ep_41 : Nat := 0x20000000000220000002000002002000220020000202000000020000000000000000001110100011001000
theorem epk_41 : ep_41 = edgePack 0x3333333333333333 g_41 := by decide +kernel
def bds_41 : List (Nat × List Nat × Nat × Nat) := [(m_13, s_13, 5, g_13)]
theorem kn_41 : KnownBin bds_41 := by
  intro b hb; simp only [bds_41, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_13
theorem sub_41 : ∀ b ∈ bds_41, 0x3333333333333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_41, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_41 : ∀ b ∈ bds_41, canon b.1 g_41 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_41, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_41 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_41 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_41 : dagCheckRootsV4 m_41 g_41 ep_41 0 bds_41 (dagTraceF m_41 s_41 5 f_41) (cur_41 0) s_41 5 = true := by decide +kernel
theorem nc_41 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_41 g_41 ep_41 bds_41 0 (dagTraceF m_41 s_41 5 f_41) cur_41 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_41 : LowerBin m_41 s_41 g_41 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_41 kn_41 sub_41 gl_41 rc_41 nc_41

def m_42 : Nat := 0xcccccccccccccccc
def s_42 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_42 : Nat := 0x4040444044444cc
def ep_42 : Nat := 0x40408800000040000040880000004000400088040404000400000000000000000000000404044404444400
theorem epk_42 : ep_42 = edgePack 0xcccccccccccccccc g_42 := by decide +kernel
def bds_42 : List (Nat × List Nat × Nat × Nat) := [(m_17, s_17, 7, g_17)]
theorem kn_42 : KnownBin bds_42 := by
  intro b hb; simp only [bds_42, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_17
theorem sub_42 : ∀ b ∈ bds_42, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_42, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_42 : ∀ b ∈ bds_42, canon b.1 g_42 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_42, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_42 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_42 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_42 : dagCheckRootsV4 m_42 g_42 ep_42 0 bds_42 (dagTraceF m_42 s_42 7 f_42) (cur_42 0) s_42 7 = true := by decide +kernel
theorem nc_42 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_42 g_42 ep_42 bds_42 0 (dagTraceF m_42 s_42 7 f_42) cur_42 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_42 : LowerBin m_42 s_42 g_42 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_42 kn_42 sub_42 gl_42 rc_42 nc_42

def m_43 : Nat := 0xf0f0f0f0f0f0f0f
def s_43 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_43 : Nat := 0x50707070507070f
def ep_43 : Nat := 0x800000200000002080002000000020008000000000000000000020202000202000504040405040400
theorem epk_43 : ep_43 = edgePack 0xf0f0f0f0f0f0f0f g_43 := by decide +kernel
def bds_43 : List (Nat × List Nat × Nat × Nat) := [(m_15, s_15, 5, g_15)]
theorem kn_43 : KnownBin bds_43 := by
  intro b hb; simp only [bds_43, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_15
theorem sub_43 : ∀ b ∈ bds_43, 0xf0f0f0f0f0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_43, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_43 : ∀ b ∈ bds_43, canon b.1 g_43 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_43, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_43 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_43 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_43 : dagCheckRootsV4 m_43 g_43 ep_43 0 bds_43 (dagTraceF m_43 s_43 5 f_43) (cur_43 0) s_43 5 = true := by decide +kernel
theorem nc_43 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_43 g_43 ep_43 bds_43 0 (dagTraceF m_43 s_43 5 f_43) cur_43 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_43 : LowerBin m_43 s_43 g_43 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_43 kn_43 sub_43 gl_43 rc_43 nc_43

def m_44 : Nat := 0xf0f0f0f0f0f0f0f0
def s_44 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_44 : Nat := 0x10101070107050f0
def ep_44 : Nat := 0x604080000000600000408000000060006000a0000000000000000010101020102000001010104010405000
theorem epk_44 : ep_44 = edgePack 0xf0f0f0f0f0f0f0f0 g_44 := by decide +kernel
def bds_44 : List (Nat × List Nat × Nat × Nat) := [(m_17, s_17, 7, g_17)]
theorem kn_44 : KnownBin bds_44 := by
  intro b hb; simp only [bds_44, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_17
theorem sub_44 : ∀ b ∈ bds_44, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_44, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_44 : ∀ b ∈ bds_44, canon b.1 g_44 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_44, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_44 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_44 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_44 : dagCheckRootsV4 m_44 g_44 ep_44 0 bds_44 (dagTraceF m_44 s_44 7 f_44) (cur_44 0) s_44 7 = true := by decide +kernel
theorem nc_44 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_44 g_44 ep_44 bds_44 0 (dagTraceF m_44 s_44 7 f_44) cur_44 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_44 : LowerBin m_44 s_44 g_44 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_44 kn_44 sub_44 gl_44 rc_44 nc_44

def m_45 : Nat := 0xff00ff00ff00ff
def s_45 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_45 : Nat := 0x170077007700ff
def ep_45 : Nat := 0x60008800000060000000880000000000000000000600000000000000120022002200000014004400440000
theorem epk_45 : ep_45 = edgePack 0xff00ff00ff00ff g_45 := by decide +kernel
def bds_45 : List (Nat × List Nat × Nat × Nat) := [(m_20, s_20, 7, g_20)]
theorem kn_45 : KnownBin bds_45 := by
  intro b hb; simp only [bds_45, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_20
theorem sub_45 : ∀ b ∈ bds_45, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_45, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_45 : ∀ b ∈ bds_45, canon b.1 g_45 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_45, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_45 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_45 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_45 : dagCheckRootsV4 m_45 g_45 ep_45 0 bds_45 (dagTraceF m_45 s_45 7 f_45) (cur_45 0) s_45 7 = true := by decide +kernel
theorem nc_45 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_45 g_45 ep_45 bds_45 0 (dagTraceF m_45 s_45 7 f_45) cur_45 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_45 : LowerBin m_45 s_45 g_45 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_45 kn_45 sub_45 gl_45 rc_45 nc_45

def m_46 : Nat := 0xff00ff00ff00ff00
def s_46 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_46 : Nat := 0x1500170015005700
def ep_46 : Nat := 0x400000000200000042000000000000000000040006000400020010001200100002001500140015005400
theorem epk_46 : ep_46 = edgePack 0xff00ff00ff00ff00 g_46 := by decide +kernel
def bds_46 : List (Nat × List Nat × Nat × Nat) := [(m_33, s_33, 6, g_33)]
theorem kn_46 : KnownBin bds_46 := by
  intro b hb; simp only [bds_46, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_33
theorem sub_46 : ∀ b ∈ bds_46, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_46, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_46 : ∀ b ∈ bds_46, canon b.1 g_46 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_46, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_46 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_46 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_46 : dagCheckRootsV4 m_46 g_46 ep_46 0 bds_46 (dagTraceF m_46 s_46 6 f_46) (cur_46 0) s_46 6 = true := by decide +kernel
theorem nc_46 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_46 g_46 ep_46 bds_46 0 (dagTraceF m_46 s_46 6 f_46) cur_46 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_46 : LowerBin m_46 s_46 g_46 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_46 kn_46 sub_46 gl_46 rc_46 nc_46

def m_47 : Nat := 0xffff0000ffff
def s_47 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_47 : Nat := 0x1777000057ff
def ep_47 : Nat := 0x4088000000000000000000000060000000a8000006000000020000001222000002000000144400005400
theorem epk_47 : ep_47 = edgePack 0xffff0000ffff g_47 := by decide +kernel
def bds_47 : List (Nat × List Nat × Nat × Nat) := [(m_21, s_21, 5, g_21), (m_22, s_22, 5, g_22), (m_24, s_24, 5, g_24), (m_37, s_37, 5, g_37)]
theorem kn_47 : KnownBin bds_47 := by
  intro b hb; simp only [bds_47, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_21
  · exact lb_22
  · exact lb_24
  · exact lb_37
theorem sub_47 : ∀ b ∈ bds_47, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_47, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_47 : ∀ b ∈ bds_47, canon b.1 g_47 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_47, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_47 : Nat → List (Nat × Nat) := unpackCursorV4 0x3601 0x74f3a59d1ce86e4f725b91dc8663f31d98dcc6754faa5d51ea8653f29d94dca66d2f696b4ada4f525691f13f897c47e2190fc87643a21b90d8866c2f615b09d84741fa0dd05e82601f 7 127 6 63 10 1023 13 8191
def f_47 : Nat → Nat × Nat := unpackForestF 0x1f 1 5
set_option maxHeartbeats 0 in
theorem rc_47 : dagCheckRootsV4 m_47 g_47 ep_47 1 bds_47 (dagTraceF m_47 s_47 6 f_47) (cur_47 0) s_47 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_47 : treeBlockF 0 1 (dagCheckNodeV4 m_47 g_47 ep_47 bds_47 1 (dagTraceF m_47 s_47 6 f_47) cur_47) = true := by decide +kernel
theorem nc_47 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_47 g_47 ep_47 bds_47 1 (dagTraceF m_47 s_47 6 f_47) cur_47) i = true := fun _ h1 h2 => treeBlockF_at nb_47 h1 h2
theorem lb_47 : LowerBin m_47 s_47 g_47 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_47 kn_47 sub_47 gl_47 rc_47 nc_47

def m_48 : Nat := 0xffff0000ffff0000
def s_48 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_48 : Nat := 0x1517000015770000
def ep_48 : Nat := 0x60000000000000000000000002000000620000040600000400000010120000102200001514000015440000
theorem epk_48 : ep_48 = edgePack 0xffff0000ffff0000 g_48 := by decide +kernel
def bds_48 : List (Nat × List Nat × Nat × Nat) := [(m_23, s_23, 5, g_23), (m_25, s_25, 5, g_25), (m_36, s_36, 5, g_36), (m_38, s_38, 5, g_38)]
theorem kn_48 : KnownBin bds_48 := by
  intro b hb; simp only [bds_48, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_23
  · exact lb_25
  · exact lb_36
  · exact lb_38
theorem sub_48 : ∀ b ∈ bds_48, 0xffff0000ffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_48, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_48 : ∀ b ∈ bds_48, canon b.1 g_48 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_48, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_48 : Nat → List (Nat × Nat) := unpackCursorV4 0xe40e40e40e40cc6cc0cc0b4606c001 0x325c0ca035714a8145c38a018e0d1a11381a6870e0a1a434f76968d1c5a1864f0c96191c321863f0c7618dc3198d4f1a96351c6a18d3f1a7634dc699852f0a56149c291944f2896511ca21943f287650dca19842f085610a821384260846307c60f0c1b182e304c609001f 12 4095 6 63 10 1023 15 32767
def f_48 : Nat → Nat × Nat := unpackForestF 0x74f3a5d972aa074751a24e0e8601f 3 10
set_option maxHeartbeats 0 in
theorem rc_48 : dagCheckRootsV4 m_48 g_48 ep_48 9 bds_48 (dagTraceF m_48 s_48 6 f_48) (cur_48 0) s_48 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_48 : treeBlockF 0 9 (dagCheckNodeV4 m_48 g_48 ep_48 bds_48 9 (dagTraceF m_48 s_48 6 f_48) cur_48) = true := by decide +kernel
theorem nc_48 : ∀ i, 0 ≤ i → i < 9 → (dagCheckNodeV4 m_48 g_48 ep_48 bds_48 9 (dagTraceF m_48 s_48 6 f_48) cur_48) i = true := fun _ h1 h2 => treeBlockF_at nb_48 h1 h2
theorem lb_48 : LowerBin m_48 s_48 g_48 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_48 kn_48 sub_48 gl_48 rc_48 nc_48

def m_49 : Nat := 0xffffffff
def s_49 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_49 : Nat := 0x157757ff
def ep_49 : Nat := 0x428800000000006200a8000000000400020000000000102202000000000015445400
theorem epk_49 : ep_49 = edgePack 0xffffffff g_49 := by decide +kernel
def bds_49 : List (Nat × List Nat × Nat × Nat) := [(m_33, s_33, 6, g_33), (m_28, s_28, 5, g_28), (m_31, s_31, 5, g_31), (m_30, s_30, 5, g_30), (m_26, s_26, 5, g_26), (m_36, s_36, 5, g_36), (m_6, s_6, 4, g_6), (m_7, s_7, 4, g_7), (m_9, s_9, 4, g_9)]
theorem kn_49 : KnownBin bds_49 := by
  intro b hb; simp only [bds_49, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_33
  · exact lb_28
  · exact lb_31
  · exact lb_30
  · exact lb_26
  · exact lb_36
  · exact lb_6
  · exact lb_7
  · exact lb_9
theorem sub_49 : ∀ b ∈ bds_49, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_49, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_49 : ∀ b ∈ bds_49, canon b.1 g_49 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_49, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_49 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c01ea27a01622580160054114434e0cae301a8001 0x1c5e1c5d4b5e1b5d4b4e1b491b421b416a5e3a5d3a5c2a593a557a522a512a501a3d3a35095d095909550951094d0945093d0935092d0925a05d585940555851183d30355c5e4c5d835d1b5943551b516a5e3a5d3a5c2a593a558a522a512a50095d095909550951094d0945092d0925485e485d484e584948424841583a2036382a3826081a08163a5c2a50515c09504b502a5058501b501a5029504c5e645a44564c521b5a33565b4e1b4d3a4d2a493a452a412a391a31094d094909450941093d0935092d0925585a2056184e184d183e5839183218311830282e2822081a08164b4f1b4b93471b433a4f2a4b3a472a431a3f2a3b3a371a33094f094b09470943093f093b09370933092f092d092b092709250923484f584b70474843183f583b10371833282f382b38272823081f081b08170813001f 14 16383 6 63 11 2047 16 65535
def f_49 : Nat → Nat × Nat := unpackForestF 0x141745a3c35d108e51694ae145626ac415841b801f 4 11
set_option maxHeartbeats 0 in
theorem rc_49 : dagCheckRootsV4 m_49 g_49 ep_49 11 bds_49 (dagTraceF m_49 s_49 7 f_49) (cur_49 0) s_49 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_49 : treeBlockF 0 11 (dagCheckNodeV4 m_49 g_49 ep_49 bds_49 11 (dagTraceF m_49 s_49 7 f_49) cur_49) = true := by decide +kernel
theorem nc_49 : ∀ i, 0 ≤ i → i < 11 → (dagCheckNodeV4 m_49 g_49 ep_49 bds_49 11 (dagTraceF m_49 s_49 7 f_49) cur_49) i = true := fun _ h1 h2 => treeBlockF_at nb_49 h1 h2
theorem lb_49 : LowerBin m_49 s_49 g_49 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_49 kn_49 sub_49 gl_49 rc_49 nc_49

def m_50 : Nat := 0xffffffff00000000
def s_50 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_50 : Nat := 0x1517177700000000
def ep_50 : Nat := 0x260000000000002006000000000040606000000000010121222000000001514144400000000
theorem epk_50 : ep_50 = edgePack 0xffffffff00000000 g_50 := by decide +kernel
def bds_50 : List (Nat × List Nat × Nat × Nat) := [(m_27, s_27, 5, g_27), (m_29, s_29, 5, g_29), (m_32, s_32, 5, g_32), (m_34, s_34, 5, g_34), (m_35, s_35, 5, g_35), (m_37, s_37, 5, g_37), (m_38, s_38, 5, g_38), (m_5, s_5, 4, g_5)]
theorem kn_50 : KnownBin bds_50 := by
  intro b hb; simp only [bds_50, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_27
  · exact lb_29
  · exact lb_32
  · exact lb_34
  · exact lb_35
  · exact lb_37
  · exact lb_38
  · exact lb_5
theorem sub_50 : ∀ b ∈ bds_50, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_50, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_50 : ∀ b ∈ bds_50, canon b.1 g_50 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_50, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_50 : Nat → List (Nat × Nat) := unpackCursorV4 0x82b29600d0001 0xb17862e9b5df6b26d57da88a5e14ba29395248a42148268e8d1b395d92b2e5564a8d85dd0b36157428fc5a38ac2d7bdad7b5616a46d395a68a5e14a46928d249a46548268d8d1ab93d9272e4d6498d83dd07360d74188b4ff6966d1c5a18a4f5496891c521923f347668dd519894f9296e51c4a1b93f327664de499a92f9256e49d491884fd097611c421d83f307660df419a82fd057609d411c81f7036e05e409801f 13 8191 6 63 11 2047 15 32767
def f_50 : Nat → Nat × Nat := unpackForestF 0x191f1f81f 1 10
set_option maxHeartbeats 0 in
theorem rc_50 : dagCheckRootsV4 m_50 g_50 ep_50 3 bds_50 (dagTraceF m_50 s_50 7 f_50) (cur_50 0) s_50 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_50 : treeBlockF 0 3 (dagCheckNodeV4 m_50 g_50 ep_50 bds_50 3 (dagTraceF m_50 s_50 7 f_50) cur_50) = true := by decide +kernel
theorem nc_50 : ∀ i, 0 ≤ i → i < 3 → (dagCheckNodeV4 m_50 g_50 ep_50 bds_50 3 (dagTraceF m_50 s_50 7 f_50) cur_50) i = true := fun _ h1 h2 => treeBlockF_at nb_50 h1 h2
theorem lb_50 : LowerBin m_50 s_50 g_50 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_50 kn_50 sub_50 gl_50 rc_50 nc_50

def m_51 : Nat := 0x6666666666666666
def s_51 : List Nat := [0x2222222222222222, 0x606060606060606, 0x66006600660066, 0x666600006666, 0x66666666]
def g_51 : Nat := 0x406066604664666
def ep_51 : Nat := 0x60400000000260000042000002006000620020040606000400020000000000000000000000000000000000
theorem epk_51 : ep_51 = edgePack 0x6666666666666666 g_51 := by decide +kernel
def bds_51 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_5, s_5, 4, g_5)]
theorem kn_51 : KnownBin bds_51 := by
  intro b hb; simp only [bds_51, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_0
  · exact lb_5
theorem sub_51 : ∀ b ∈ bds_51, 0x6666666666666666 &&& b.1 = b.1 := by intro b hb; simp only [bds_51, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_51 : ∀ b ∈ bds_51, canon b.1 g_51 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_51, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_51_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x92164808e123026c81a826809a0068019046209880610584060057c15f0174255215405501501520948052013844e013414b08b5e01b0001 0x95c019540094c1f144040140085c018540084c1d03401854110242835d01b552723a262360095e2515d0095c0195a019560195501954009520094e2414a23146009422213e2113a201361e1320192e0192d0184a1c0461b03e018320182a0182902026018210201601815132380f230070440081001c5800c501724c1624000a5c01a541335c1103c0e1340e24c0a1240f35c092340095c019540094c0d14401924040140a134019300912001c5800940071380604004130018540082c1935d01b5500a5e01a5a01a5600a5200a4e1824a1524600a421423e1223a102360c2320b13a081360192e0192d0185a018560184a050460183a030360202e0182d0201e01819018120181100b4f00b4b00b4700b4300a4fff24d01a4b01a47fe24500a4300a3ff723bf023700a330094f0194b01947009430093fea13be013700933d612fca12bb4127801230084f0184b01847008430083f0183b7803a700373e036008333502f0182b2a027018231a01f0181b01017018130001f 14 16383 6 63 11 2047 20 1048575
def cc_51_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc76e2070837c2ba15d02e03700ac33681a04d006803011782bc05c0ae01604ac122d11007843811a08c045042020a18308006000 0x169e02d2f71a480b470168602d04052780a4b0148e0290c051f81a3e0147a0253c04a68094b0128fb051404a1eb13fd2277984def8998092f0125a024ac0493d6125012460213c04258084701087500fe981dce03796066020bc041580827010472007e380dc30177e026069500d2a00a5c034a802121b81a1103c038b0025700caa0094c01278dc4d1e9ae81b55014bcf0974052e01a5a034ac069540d2a00a520149cec929d12300a420347c068f4a096b91297024a784840c2d0185603094d81180c1d018395606c060c55813018253603c06049682200820038b00314198a632140030401005005202d2380127802d780dad01b56016a402d39a1a53134601684c09740d2a81a3e0347abc4f5089c901355c2620612960232b03e0307aac0b80c14818220304206068180b0095c522a8064900c1801954012b80655004241d034014b8069500c940095c032a802d700daa1103c 13 8191 6 63 11 2047 19 524287
def cc_51_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xe4b63d4741c8b20c46e37fdf0785b3685a06818245d10404f1384e02549024090240631806018006 0x68c0049001b40b42617849004a6009400124964052c89c5a2480129960052e92480a4103472068c404a70094d012997051404a10093e0127b6c4bab8914a01d8802b55160042e018543a0694050281a44d030038b00314291ac0724ca22993c50260184d1309828802532511a0095c032a8024f2489a462488a481104d0042e018548409904110041e40034 10 1023 4 15 11 2047 19 524287
def cc_51_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xa202880a00a800a00268671a5b836e01b806819943640588238a8d432930a4021207051c00604180060013144420c143000c002820808008 0x3e81e01830012b80655004a67b14403031e805005a780b4b0168e02d0c052780a4d014960291c0d2280a430147e028ec051b80a330129e0252c04a3809430127e024ec049b80933fe25ff84afe093f91230109e0212c0423808430106e020d80c1a8182f030560609c0c118181f030360605c0c0981b58016a0020d0052e01a5403489d84a3a8920082403680029700c24008340c04802050062f00c5a038b207160062b00c52018a2031400da700b4d014ba06957b926bb2496248bd0904051ef3235e429a90524a8a2f1141010bc02168042b008520109c02134041f0083a03072060e00419008316c05c060a96013018223803c06068280b018120148194502f09a01b4e0169a029380526ea149c8282024f6e89a8192dde24b54136902281b49da682068f8051e8094e0129a024b6e09281a58014a0068e005185b134d48b0025700caa37134038b00314169266804cce080064d3100a5a244ca46806510049a61014b22698849309a458124c88b15c8d004ae0195401278064d3180c60014 14 16383 6 63 11 2047 19 524287
def cc_51_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x92049024032009004802010f827c03c09e00f00721b901c80e40682b401a00d006802e19700b415a02d01680b015802618148002 0x4e94c9f49b3c9165896c992a9c24d36496681d4c83600cb80395258a2005349328801492140a4895c01aa9205323ca2020148d0b9181522c2645044850580307210924214c8749b0c91614954192682074820dac9aed83559547b248eab51b55a3500abd5457402ae00d5a01aad5255406aa0055200a9d4e53402a65214aa328d4051660a2005429727d2a4f650974912d790947e118780ec701a0183203062240b440158102803044032e00e54 13 8191 6 63 10 1023 19 524287
def cc_51_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xc00df06e85740ba05d02e03700ac355059c4cc05a32d0140a9824c022111008023629614b00445220110060a204100080008e001 0x53c01c7801d7007aa00e44bb49b74915191d5ca36b829b6e514441e0075e01eb403d5803a90074ec96958ed1803a16325dc54ab8892b0d235f23e9447b8452b00a35f93e9727b7e4baf894d6922ab242f81290c235e83ebc07b6c0f0061c88035b5064030c406181301d0802b5e8d2ccaa0054c9f288030621c0a5895c00a993c510060c430149d26908052bd2e4e144ae279060526ca25613c01aa80153288a2488188d02801572a0a650944018311805002ae54154a6289200622c0a0055c01aa94c510060c528140189082111ec1c20034a22b94255002a64b13c932591e062280a4e924 13 8191 6 63 10 1023 19 524287
def cc_51_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xc21be2ba2b81b61b22b01b0075e7407407217207016e16e06a26625a65a023c1e21e01641030c20c0063060060022001 0xb325c00b5c00a3400a5c4a03401a5400a5c00a5c01a5449034df35dde355dd34adc34600a5edb25d00a5c01a5a01a56da25501a5400a5200a4ed924ad824600a42cc23e9523dd113ad0139bf13695131bf126cd1257f04a480461402d01829d70250182100924ae124ac13401c5800c501103c018300095c019540094ca61440181804014d535dd4355d324ad2246d123ed023dbe235922320095e0195a01956009520094ecf14ace14600942cd136be135cc12e9212d7e04a470462702d0b0252101d01819cb015018114602c0182001c5800c50c804c01840af120b803c01830b703c0183000a40c11344403400a40c11340093c 12 4095 5 31 11 2047 20 1048575
def cc_51_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xa7a6942a30a881a202802a001fe17d09ec27b01ec07519d4053894c0500d4004e093803270c413100bc22d08b40271890323048c00188001 0x1b4f00b4b01b4700b4300a4f00a4e00a4d00a3ffd23bf623700a330194f0194b01947019430093fef13be713700933de12fd412bc5127b01230184f0184b01847018430083f0183b0183a018376c036008330182f0182b01827018230181f0181b018170181300b5c00a5c00b5c00a5c0093cfa02c0182000b5e00b5d00b5cfd35500b5200b4e00b4df534500b4200a5e00a5d00a5c00a5a00a56fc25501a5400a5200a46f524500a3e00a3ddd13dc4135d912dfb129f9125a41210084a008463b02d01829f80250182100a5c5c03400b5c00a4c0095c01954a61440093401818f301400c5e00c5a00c5600c52f534e00b4d00a5e00a5d00a5cf625500a5200a4e00a4d00a3ef523900a3200a31f414dcf149c7145f21410093de3135dc12dc3125f104d0184931045018410083d0083a00836730355603400a5c01a5400928ed03c0183000b5def35500a5e00a5200a4e00a4de224500a42d323ac22360095e0095a009560095200946e2145ee13ecf13aec136a41320092e0092d0084a008462401d01819eb0150181100b5c01c58e845001b5800b5000a5c01a54a62440092401828e5024a634000a5cc11240094c00c5e00c5ae945901c5800c5600c5200c5100c50e234e00b4d00a5de7255e624dd9249c7245e424100a3de32350095e009520094e0094d0093ee21390093200931d212ac0126e104d0184915045018410083a00836b1254 14 16383 6 63 11 2047 20 1048575
def cc_51_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x2d 0x74f00e9601d1c03a18064700c8c03914031f8063b00c74018dc031b0063300a9e0152c02a38054300a7e014ec029b80533df25faa4af1893d91230089e0112c0225004470088c0110c021f8043b00874010dc021b004333d05e030acc01380c232803e0306c640b80c13 6 63 6 63 10 1023 19 524287
def cur_51 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_51_8 (Nat.sub p 256)) (cc_51_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_51_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_51_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_51_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_51_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_51_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_51_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_51_0 p) (Nat.blt p 32)
def f_51 : Nat → Nat × Nat := unpackForestF 0x149a02917e1aafc255f8253f40b3e092fc02501477e2957c51cf894df3029e2507c42680a37eb6abd64fbb41e75936eb02a024ef862cf4450e14abc2937941270a41e146bc24e7842680937d76bbaed575da56bb46d74bbae9575d256ba46d704a024bf2daee5b55cb4959691b2d1f65a3dcb2959651b2c9b6592ecb02a024aed5a56404cb568d6a976d52adaa4ab548d6a52b049a5a946b525d6a4a6d41f5a83db749b6e916dd1b5b94db728b6a0f2d41900927b32a902d76c4ae40b55ae4b95c4f2051b5613c8146b0257604aad41548129b4a512940a4094a8128d4257284aa409459949b3291674a64c9269924b320ea641b409448127d2c512049ec092e93289024b63cae4794c8f2890206a282e450548a09914112040b408158249b0491608954214c8224d040ea040a009237925ef24adf41e3c9277a288f4051e4918083a7149aea4a1d49238a417146ae2535c4a0808376f24a7ed25b5a09f9453f27ed5160fc9db384c670807e4dd951a3045860030c449185a4300143f266bc4915d24ab9455725cb0921649c2c014572447e495562c1f83f3f0769ed613ca6283484f2807e0dd3498261443f066928d1249a1f81f3f036889211120221343f02e801310022200343f026020d8d9ae9b25d364946c918d8949b125372686c118041795b4a3229864500ada315a5d2b27a564c4b51c158462b05c0209ca4aa0db5d1b474368d86cae8d94a1b28c364f86c9d0d9361f288364c8741a0d8461b07c0207c09ae8124a164982c90009230123e136b8048e8441e012360d6b81c93034a20123202274144d0249001136062700c1000823021300206c04078040b8001f 8 11
set_option maxHeartbeats 0 in
theorem rc_51 : dagCheckRootsV4 m_51 g_51 ep_51 256 bds_51 (dagTraceF m_51 s_51 7 f_51) (cur_51 0) s_51 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_51_0 : treeBlockF 0 32 (dagCheckNodeV4 m_51 g_51 ep_51 bds_51 256 (dagTraceF m_51 s_51 7 f_51) cur_51) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_51_1 : treeBlockF 32 64 (dagCheckNodeV4 m_51 g_51 ep_51 bds_51 256 (dagTraceF m_51 s_51 7 f_51) cur_51) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_51_2 : treeBlockF 64 96 (dagCheckNodeV4 m_51 g_51 ep_51 bds_51 256 (dagTraceF m_51 s_51 7 f_51) cur_51) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_51_3 : treeBlockF 96 128 (dagCheckNodeV4 m_51 g_51 ep_51 bds_51 256 (dagTraceF m_51 s_51 7 f_51) cur_51) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_51_4 : treeBlockF 128 160 (dagCheckNodeV4 m_51 g_51 ep_51 bds_51 256 (dagTraceF m_51 s_51 7 f_51) cur_51) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_51_5 : treeBlockF 160 192 (dagCheckNodeV4 m_51 g_51 ep_51 bds_51 256 (dagTraceF m_51 s_51 7 f_51) cur_51) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_51_6 : treeBlockF 192 224 (dagCheckNodeV4 m_51 g_51 ep_51 bds_51 256 (dagTraceF m_51 s_51 7 f_51) cur_51) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_51_7 : treeBlockF 224 256 (dagCheckNodeV4 m_51 g_51 ep_51 bds_51 256 (dagTraceF m_51 s_51 7 f_51) cur_51) = true := by decide +kernel
theorem nj_51_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_51 g_51 ep_51 bds_51 256 (dagTraceF m_51 s_51 7 f_51) cur_51) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_51_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_51_1 h1 h2)
theorem nj_51_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_51 g_51 ep_51 bds_51 256 (dagTraceF m_51 s_51 7 f_51) cur_51) i = true := block_join nj_51_1 (fun _ h1 h2 => treeBlockF_at nb_51_2 h1 h2)
theorem nj_51_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_51 g_51 ep_51 bds_51 256 (dagTraceF m_51 s_51 7 f_51) cur_51) i = true := block_join nj_51_2 (fun _ h1 h2 => treeBlockF_at nb_51_3 h1 h2)
theorem nj_51_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_51 g_51 ep_51 bds_51 256 (dagTraceF m_51 s_51 7 f_51) cur_51) i = true := block_join nj_51_3 (fun _ h1 h2 => treeBlockF_at nb_51_4 h1 h2)
theorem nj_51_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_51 g_51 ep_51 bds_51 256 (dagTraceF m_51 s_51 7 f_51) cur_51) i = true := block_join nj_51_4 (fun _ h1 h2 => treeBlockF_at nb_51_5 h1 h2)
theorem nj_51_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_51 g_51 ep_51 bds_51 256 (dagTraceF m_51 s_51 7 f_51) cur_51) i = true := block_join nj_51_5 (fun _ h1 h2 => treeBlockF_at nb_51_6 h1 h2)
theorem nj_51_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_51 g_51 ep_51 bds_51 256 (dagTraceF m_51 s_51 7 f_51) cur_51) i = true := block_join nj_51_6 (fun _ h1 h2 => treeBlockF_at nb_51_7 h1 h2)
theorem nc_51 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_51 g_51 ep_51 bds_51 256 (dagTraceF m_51 s_51 7 f_51) cur_51) i = true := nj_51_7
theorem lb_51 : LowerBin m_51 s_51 g_51 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_51 kn_51 sub_51 gl_51 rc_51 nc_51

def m_52 : Nat := 0x5a5a5a5a5a5a5a5a
def s_52 : List Nat := [0xa0a0a0a0a0a0a0a, 0x1212121212121212, 0x5a005a005a005a, 0x5a5a00005a5a, 0x5a5a5a5a]
def g_52 : Nat := 0x101212521052525a
def ep_52 : Nat := 0x40400800000240000042080002004000420008000000000000000010121202100202000000000000000000
theorem epk_52 : ep_52 = edgePack 0x5a5a5a5a5a5a5a5a g_52 := by decide +kernel
def bds_52 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_6, s_6, 4, g_6)]
theorem kn_52 : KnownBin bds_52 := by
  intro b hb; simp only [bds_52, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_0
  · exact lb_6
theorem sub_52 : ∀ b ∈ bds_52, 0x5a5a5a5a5a5a5a5a &&& b.1 = b.1 := by intro b hb; simp only [bds_52, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_52 : ∀ b ∈ bds_52, canon b.1 g_52 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_52, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_52_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xd2019e0f3c06780cf01980ec8d5704ac055802b005502aa015206a405480a803245a48048028e051c0238047008c0516062c044827a1e573c0550001 0x1f05401e04c00082401b05401a04c00081403915a03815603714a03514600085e03405d00085c03205a03005602f05502a05400085200084e02804d00084c00184a00184602504500184400084202403e02103d02002e01d02d01c01e01901d001a3c001a3400193400183c01415400081400085401404800701c00081401615a00195600192e00192d00192500e12200085e01505a01305600085200084e00184a00184600084201203e01103a01003600f03200182600182500181e00e01d00c12400081400085400404400812400701400081400085400404400b15a00a15600194a00194600913e00613200192600192500505a00305600182e00182d001816001815000814001c5f16b45b001c5716645316135f15e35b15835715135314b34f001b4b001b4714534314325f14225b14025713c25313b24f001a4b001a4713a24313823f13723b13523713323300195f13115b12715a00195712215611f15300194f00194b11a14a00194711314600194300193f10e13e10b13b0019371091330fc13200192f00192d01712b00212a0019270ef1260019250ec05f00085e0e805b0d305a0d10570a505609905300085209604f00084e00184b00184a00184700184609404300084209203f08103e07c03b06f03a06c03704503603a03301803200182f00182e00182d01701f00d01e00201de1934fe0134be00347ddc343dcc24fdac24bd88247d65243d5423fd4323bd34237d2a233d1a14fce414bca4147c7f143c6e13fc4d13bc32137c28133ba212fb0f12b9871277f51237cc04f78804b6be04a6810475bf04658a04356003f4fe03b4af0374a703346a02f3e302b3a10272a602326001f1b901b17301700101300001f 15 32767 7 127 11 2047 24 16777215
def cc_52_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xe0b71d8760b669495223881f370dc064d9058d064010040100310c019860180330c0300c00300000 0x11078fc340112008510a990d44843640191f0b806547a1e3c0b1d838c4540126019100428024c5a22008f00c68b05401260085158a8d84c011e3315004989c44662a009300c88025462242d11004b8a44c4c22230f0f8586c1c5c252d1196074ac36012e291500c88883c3c161a07138b8985401262315110980234 10 1023 4 15 9 511 17 131071
def cc_52_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xec0e42e40e01d82d80d80d02cc1cc0cc0cc0c42bc2bc0bc0b03b00ac1ac0ac0ac0ac0ac09c4162140083080080002000 0x53cbc062e234a80c25020b2942c1509e082a04aa6118393c9e4b0043ca00b2781c9a0f2504a9211a402e8e0b4075ed6d6b4b5601d48074e03d280f4601d0b425aca95b1a4ec490b0a3e768f7013d034e6f935034c6e929b6486d05aae15a883e030f48839030d6b032aa0c69030a20ba70299808a58218c08208547e132203c460f20834 12 4095 6 63 10 1023 18 262143
def cc_52_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x8227a47056c26c06a16626606606225e25e05a25a05623323013002462212201a41811801801231200c30c0063060003 0xbc0d0020a0045c330a80113006224014c61288fe0f1f8163e81c760a8010513412278340702801151d824038304f040a00d002122f03400828f6569e8ab3c93e7826401179dc2d3a856008a401138062500c4600884e80d9841ab982e7205ae2079c00e8412401a98dc501b4981204c61070860c1501000f5c00ea003541a8282502000ca0ce541982800e4801c70c80e0021e2802c5e038b8480061e03830 12 4095 5 31 10 1023 19 524287
def cc_52_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x9229019008c28c07a97a07816c66825e55c15064e14e04e04a248148048048044244044044044044042142007e041002 0x11727c2a004249c0a80105002b651964a10b80315280264f0449d079360b2680e00d24982b12e52006a200c58008a00311002260041400ab803550061e4a82c018389e0d24ca000d3c062610012084203a03400c68039223c1c00e345c468014d0021a48b5a906ad1cd3a35a10065e8c4b51695803290064e01c940391803213ea3e2147b144e62498b012d01a52be4940690c405a870ad0c12a14234203983062030b6081480c250f042880d1401a00424 12 4095 5 31 10 1023 19 524287
def cc_52_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x86143020070008003c11d82ec0740ba01d00dc36e03605b00d416a03501906c806403201900c0258206983000840400008000000 0x854bf014009540085cbd02c0084d00845bb01dba015b735cb701c00854b5044b4014b2348b014453054ae044ad014a903ca8024ab158aa14801850a7040d045e9a45d01b5d00b5901b5500b51ce349cc341cb25d8c25969255ca251c824dc62450095d019590095501951c5149c21410085dc105a15059b80560085500854c0051be04abc049b9048b8046b6041b303ab1036af02eac0220301aa6016a405ca204c9f0349c01c0085ca2054 13 8191 6 63 11 2047 20 1048575
def cc_52_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xf81e87b1760ec1d8391701d85b0350bf67c0c1d612c0504a0130a4134a680c0980284484808e10c800c00000 0xde02c00854b7048da030d902000818bd0540082400814e615ae5156e314ae2146e113edf1320512add126dc056d00550084e0184a0184600842db03e7703ad803632032d702ed602dd501ed401d0b16801964d21580086cd0058a30500301c0085cbd02c01b5ccf138cd038008443325400a4c01a440092400824c904833450c71500095ca9014a8014c414cc3134a70249c0180085404044bf014 11 2047 5 31 11 2047 20 1048575
def cc_52_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xb64b417fb7837427217016e16646606606226206205e23553213012462211e21c11061000c20c00c0063060060060003 0x7004a568468001e7f81d279348315a8295600d4a00d4600d3e00d3d8212d0312a81126809257f1246f85a5605600c4a00c464983d3c03a26036368352303400c2e00c2d0301d3c01a7e816370152901406124550545581c7a234041240614854844540447c14c7b9345385400c14041307a1205594a789467da5a00e5600e4a00e4600e3e7d2327c95e7b15200d4e00d427a93a7993600d2e0712d6e85a5305600c2e7902d7802c00c1e00c1d5b85406124771687695800d5475868004606e054520545e85400424004147596c681640292c7503c7482c0041c739245b854721240044c00414701246c8346d014 12 4095 5 31 10 1023 20 1048575
def cc_52_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xd43d40d21ca495b9409029008e18c18c06926806426216203f23e038324a24010a1001000a3043021020001000000000 0x8545a8220020f003058e404a5a0230060780303a0195a8f0ab0065180328b1d13e00c990064b4032551c12600c92c6c491c60b4b3056004272601340109801845004212180f86e0640182e00c1680607401034008164b80a80205232268b20548b8920020d2308b401c5600da7006d3403493162418a8a6806515c40b4b105600c274501340107c00832428170d40880303c0181d890ae2c01100307801a5a8892b0069280348d0c23e00d1e8064b62024ae105a5782b0061280308c7903a2881b00609a1e04a0181e00c0e8204909e0680701400d1a1fc4f21a2690c12c42026138110220387d0184100a0ec0400349801a3c1e89e4284d1060984b0440780e0ec060aa0287d010840921280d20e0285305457022124090102490302c 12 4095 5 31 11 2047 21 2097151
def cc_52_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x9d026838d362057f25f817b0dc897105b056c018c9630160b58015435501501520948052013844d04aa32a009c326049410d603400a0c00a 0xf71240042e30c1527e4b801a549f1264f4911ec2689b12800c920021b1840c80082c4d0140060900104001a584b8a4006510032480184400c9a2544a0032480085c00c2a0020b003050018240041001c08003278061309c81a3d44d0fc2500192445026174110030587d02800c120ec080030793423000ca61b8501e62493604c9a1a20f04a0032488904c2d8220060b076050018243e81000699003478ea13c9909a0021b1780c81602c0a80e002060010289a010060922ec150010492e02c5d02a39c041ce094bf0469580f4a8074280a80195600caa8065280328d3013e830994bc4b4162552d12696092ca4490010bcee05d7302d2f8159a40aab9054004290021380309401846004212200f8f60745a0361c8190060b80305b2801e0580e8020680102ced0150040a39804a4c248580342c812002110010a801c5e9022e806d74036aa01a5992928c90574032aa0185e9182e802139ca094b8046004210020f803074018360041921c0b8f4054570261c0110060780303a0c1245b82a002050034689d13c9089a4804b0010d8b60640040e2680618002800810 14 16383 6 63 11 2047 21 2097151
def cc_52_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xb51682b9d52aa14522e45088310218c30824de9b8316620b5160a1b402800f89e13c0528988f40f018419803 0xd3c831304884c340444603cb0038af83419030638543383400c243303435014198540044c00c4400434aea6cae26000d6cad960ad06c3b86834864ac8600045c630544803c3283400424004140052400424abb5c00f54ab238aaa34aa13800d340043ca9838a903400430a81240044c00c444783c32034004140045ca70540044c00c340043400f58a794800d440045c00c540044ca6848a6044004404703c31834004240041400c3ca5238a4a34a413800d344684c310440043ca3838a303400430004447695800d547c924a20547492800d240046c6286400c2c00428004244d020004580596800d64a086c7c1240045c62054 11 2047 4 15 10 1023 20 1048575
def cc_52_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e01282a5004a0092052206440488091012005f0a18cb2e065c00b0116002c005010a000e0c1c00320c6008b810f101e0030185810a0204200408001 0x34981124800d22604903004717f230be098006132fc080f3010be1225ec4f0030a80082c0052f5e4968034ac00a52005270069280348c00a4200d1f5e08e80346d7723200c970584b4030ac0185500c175d80b6ea03cdd01200e2f80716c038ae01c53db1afed0d6f646afac35300da7806d2c0368e01b4300d2f802978034b7a925a00d2b806958034a600a5200d278029380349601a4a00d238069180348600a4200d1f8068f803477a223a00d1b8068d80346799232ca8afe4c56f202af8915300ca780652c0328e01943c209fe084eefa26f7a13300c978064b81a25a0185f00c2ddd0168030ae0185600c2980613c030960184700c218060fc030760183700c198060bc0305c0182d00c0f806078030360181900c09bbc04803022cf05400426002090010980081400c2a002132de0796e034b91245c4912e02900194400436338190010b801854004265b4122d808800840b5092334150010280085c0041a5a4520032880086c66032002132d00916704400420594491920a8008140042e002112c82b00195400436320190010b963058b102a0021400107907020 15 32767 7 127 11 2047 21 2097151
def cc_52_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xb43b40b21b20b0175e7216e26e05c95a15435215013e93e03c13c03a13813802692602412402211281200e20a2062003 0xd034ccfa3400d3400e502e234d0b5ecf35200f4e00f42c3a3dbfa350055ece95ace156005520054e00d4a00d460054200d3e00d3dcd92e0792ac0926cd122bb85a00c5600c3d00c3500c2e7d02200c1d00c1900c1500c1100c540042006010cc268006600065ccba5800e5400650cb05800c547c81000414ca13c00c1c6e8100055c9702c0066c0aa6800e6400660c925800650c795000c6cc88607c0107b81000410c7a64c715c00d54c694cc6144c593c7b020c501800c14005348182cc4248c3a4000e3cc323800e3407a30c283800c34c193c7a82003820040100053c2e12c2e12000c3c7a020 12 4095 5 31 10 1023 20 1048575
def cc_52_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xe307c6038416792b534d52da40b4806110c2017422e805908ae095412a805206a401186210440044478840908021003c0c7800e81013800040000000 0x6fc0f00082c6f4071bd024002051c615a714559c412e0184880085e70c169c10560021480084e006128018460021081203e7000f5810266f80948201e6f00752015a0065580194a0065180193e4304c80192d0384a8019260064940085e268168dc0560021480084e006128018460021082403e0ec0e8740361f40c80182e0060b40181e03807401c5f96d16c01c5795d14e5335f940d6e4b357910d4e4034f006d2c01b478ecd0e3a25f8e496e382578d094e3324f00692c01a478c890e3123f8c08ee2f2378b48cc0195f8ac56e2715a00655e2415688854c0194f00652c0194700650c0193f8804ec019378784cc0192f86c4b80192d00649c0192505c48c0212286017c0085e85016e0c05a82815dfa0567d014c008527cc13c0084e00612c0184a00611c018467c410c008427c00fde503e7800edd703a7580ddcc03671c0cdbb03200609c018260060941701f6e80780201d00204000a5c6e096001a54002941a82386848c1b705800615001a3c6d48e001a346748c001a6c6909a001a646cc981a72386808c000920002041a613867c4c0009206c4d7001b546949219e2400028f1b02380068d000a306bc4e1ae1346b40e00183400293001a440024a0008280060f00083066097592255006558019550025380194a006518009426ac4f9a413a6a84d99d1320024b81512a65c498009220061757905a006158018550061500182e3ec0880181e006074008190060557901200204400810006511a734c6988d001834006971a835e694d4801b4e006d098823d6008d40095e690569a31560025480094e00652801946002508019360064d59a12e0444a98612666c4897805a0061580183d0060d40181d0060640181500604401844 15 32767 7 127 11 2047 22 4194303
def cc_52_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x9809619039008a38818616515e35e05c15a15a05625605605415402582402211c31a10e60a20a0081080080042002000 0xef05c0044c00c443501c2a05800454ed8480042c00414ef95aee9560045eee05aed056004520044e00c4a00c460044208036e9835c3026ec8252a81eec01d2901c0904ce9838e503000d5c0043c006302e1200043c0075eeab5aea356007520074e00f4a00f4600742e9a3e08a3d00d3dcd93900d35cd131e912de8925e805ae785600c3d1d83900c3538831e7029e6821e583cdf83c0042c0401c00414e014ce51440312ce4834e402c0881ce1054004148181400454e104800434df824 12 4095 5 31 10 1023 20 1048575
def cc_52_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xd01ce1ce0ca28fe8e08a28628608227857236e26455c45c05a15815425405405215204e24e01ba162141140102065003 0x1435c050070f10547f01120945e05517401b5d002d6401b55002d460825d7bc965d425581c9440195d002564019550025460614d8145140085d8101689a0597f815800855002150d505180c12a020497fc121fe0467f4105fb01e028049f905c7d80700085c0020b1f61540020500096c7e0591f70347d40b01501c00616000850006110019440020500095c006550018347c80b00181c790121c00400400d00901c7a811000a34170481e20307a8510008346fc09000a5e7bc969ee25600294800a4e00692801a460029080f23e7008f5ed13d7b04d40192d66c4a401925668485eb05a7a4159e803979c0c40182d0700a4018251f4085e601e024049cb0347880700082c7884f000814790531d314478c0d1e102c03c071db15415006000814 12 4095 5 31 11 2047 22 4194303
def cc_52_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0a9c29c07ef7c17c07066e16a26815c65c05a15a05a05625605222f22e02071e11a21621411210e20c1082080080004 0x6911e714c7345110c12c87c0f1c90340440707d0181c40500f0103c4151fc04400656a1d1560384b80192d848169fb056006128018467980f9c40320060980182500605a1c0153c0050141548685a21915800655217068002180130547e41500082c0300700081485c5b20916402c4b2160348540b00081c4b80500082c8380720e1240020512815a84c55a1212e02c488130568241540084e0061280184600210a1103e7700ea1003670c0c99702683c094c001e834074051680065920b1580021b2090587e01400a01c002170da04800211000928002091f604800314000854010110008540025500085c0021340084580407600015 12 4095 5 31 11 2047 22 4194303
def cc_52_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x950ca825411e6874420df10f807c03e01d4ed896b0b1a1882b295902b895c098b4b0a5051c653e27112884682200848400010000 0x20b23f2388f88d00083c8f40e23c0340020c1f51580065500086c8181900085c054160018540021400192c0144818b0240065b2151600021b01506800619000860002172050548dc97001a548d8932352448644a00192465009001a587c852001944002170018540021300184800611000840006091c81380064d1ed04c7481100183c0440e00183403c0c17b0248b88c00194c7845000184c0441200184403c101ec03c7440d22e34460c09001a640068d00096c8085912012c8b00f2160340020709a01800205015010378052011548005500092c39c0600095e8685752815a80c55a0b1557fc550009520025380194a006518009427ac4f9df13a7404d9c613200649801925006158018558a80ba2902d8a0094050220020740501a39806619016002054008144a0044018240020500084400605001c5e059174019598985440185e8941740084e84c129fe0460021080083e0060e8018360020c9e902e7740a9cf026714088018160060540096c7f45922303c7dc0d01602c05407000818354050008107a0531ce1448840f1e303403c0703b01807005011010 13 8191 5 31 11 2047 22 4194303
def cc_52_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xe4790e4336c8720c46b6a86a0a463688620791d1741d0741765c1705855154132268812007101c00 0x8792fa48979220011325d0912e04400220001050008692d148006a2001132590912c04400220001050008892b158006aa001172550b12a0540022820e071ef079290389441a3860c0018a927a6c9393049a1b1dc0d0ea064930300010b0008280052800212494d7001ea924a389211a48e4e001a680043c9181c48a0d000860004140021a003d624329000d44002264841224108800440 10 1023 4 15 10 1023 21 2097151
def cc_52_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xcb0196032c06580c807547aa40d401a8014e06980d281844306060c0410182010205fc13f806730ce0194132016400c8018c0b08261009e480278000 0x5c2340024d0018149fcd6a7e356006d2801b4600297a7d25a9f095800a5200293801a4a00691800a420068f801a3d9ec4e67a1311804b42012917c4947d1219c016801856006128018460060f4018350060b401829006094018210060b00185c0029400093c1708d000b5e9e0d6a77356002d4800b4e006d2801b46002d0a7625a9d495801a4a00691801a3e0068f46013d0ec4e45f1351cc4c6741299cc4866f05a0061580183e0060f40183c0060e40183599c0c8018310060b80182d006096670220061126e03c9b80900082c0300700095e00656a711560025480094e0065280194600250a7013e0064ea6f1360064c92012e0064b4018560061540184a00611a6d03e9980ca1202a9b0098018169ac0566925c9941100183c9941100702c0200700195a9a05580194a0065180193a99c4d90c12e0064b66605a9901580184a0061180183e0060f5c402a98c0980181698805401c5f00716c01c5700714ea335fa84d6e9e357a60d4c01b4f006d2c01b47006d0e9625fa5096e93257a3494c01a4f00692c01a4700690e8c23fa288ee88237a148cc0195f0025780195b00656801957a00558019530025480194f0025380194b00652801947006518019430025080193f9e44f80193b0064e8019379c84d8019330064c80192f6e84b80192d00617c0185b9a8168018570061580185300613c0184b00612801847006118018430060fc0183e0060ec018370060ce610320060ae1b02a0060a401827006098018230060840181700605801815 15 32767 7 127 11 2047 22 4194303
def cc_52_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xd646b03503a80d016802f15780b61da069113849c04e027013809c04135f06f806c43601908c806402925384942480a3040c4001 0x2a016c0065a2771640065827e13c9d44d00186ca7c1800092400249000828a74d7001b54a708e29b2340024f001938a684d000930a640e00183450455297058006150de0140029b2822640024b09a12800249001920a5406001814a489414416c8481a001864a48d9000a6ca049929115c0065529014ca3c5100192c0024a0d71240024828e018006051361340060f1c40309ec932742440064b03b12808049001920a2c06001814a1c8c13914c00613289040a1cd127a24c9cc9100192c1f44a07312400648286018006050008489a4080009240020a00095c00605001c5e00717401b5d002d6401b55002d468425d9f496677255a0c9440095d2685640095535c54682149a045040185d9c41680085900216001856006154008510061367104a006118018450061100183a0060d80182e9a008a1d01a00605800a34 13 8191 6 63 11 2047 22 4194303
def cc_52_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xa501440e8805100a00540027814e819413201238147008e01180a2c0ba967500e609c4138807002e001b812f8f109e1e043c00486080200200000000 0x2bb054ae4132be02c07c0b2bb0240780b2b90240020501d13caf44d2bc06cae8192b805c0061508304cadc0b00f01c00693001a440065100184cac855000814002152b2048002052b415a0065580193e0064f401935ac04c80085eacc16ab10560021480084e00612801846002108018360060d47302e0440a9860260ec0880181eac0076ae13400205000854aa411000814002152a9044ab456aac156006528019460064d801935aac4b878122aa816aa80560060f80183d0060580181500205001c5fe6516c01c57e5114f9235fe44d6f8f357e2cd4f8a34f006d2c01b47e24d0f8425fe0496f7b257dd094f6e24f00692c01a47da090f6723fd948ef63237d848cc0195fd7c56f5515a00655f50156d3454c0194f00652f4814a00651f4114600650c0193f0064f6b513ba9c4e801937cd04d8019350064be6112e8784ac0192742448cfc122cc417c0085ecb416f1d05ac6c15ef4056ba014c00852b9413c0084e00612c0184a00611c01846b8c10c008420060fc0183e0060f6e202fb500bad102b6ec0aad0027afc09ab602306008ab501fabc07aa701d0021200095c006562a5154002542a40580061500182c9fc532761449f44f001938a884d0019300060f266030 15 32767 7 127 11 2047 22 4194303
def cc_52_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xca16407201882c406203101880c40620223d0c18213c15b0cd416223005800c005a1ad01506a8050127052849404a02309102022 0x3522df07000d241711a001492e14b570256b79275ba90adc47d6da32002af5b456ad92ac00552002a700352801a8c005420069f3364e85f26c00d321f49703a4b6d80b56b856b58255aa11a1f0521e8210060e8e20640182a1d811af81237a090008296993c6f89a3ce132d20583e81c0069e1fa4c1012401003c6f81457a0805402000f5c003a80039406a0a070010b3128001542cb0a000d480069c5920e000a50de8281711a0a8080e002161950b082801004000cbd67a5ab392b00194800c9c00e4a0072300190801c7ccda3a17d1b0038cacd2b565156b20a758e50ac627d629326f89701e4b6c40b56085698c170030b41105200c25b00110aa084520413181e7240ca040490a0227f010 13 8191 6 63 10 1023 21 2097151
def cc_52_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xb20560eb01541aa05502a81540a614f114cca404a2250118488144022010048003c11e00a925402808e186041c50230004000000 0x854bfc112fe024bf0d22f813cbdc052fa258be492001950bd85031a45eba517401b5d002d6401b55002d4718349c58d0400a5d00696400a5500694715249c489071115db68566ce155c405470e14dc305140085dc2c16ab3059c08158008550021530a051c2012b06049c0c12302046c00106fd03abec0daa802abd409a6401e41404af305cbc4132ed024bac0700085cbc415000834002172ed054bac150008140025b2f2164bc017001854bbc132ee03cbb00d2ea02cba407001934b9c562e614800651001858002140018440021300081400257001954006132e402c006071041300064b078120b4c0e01d03060409000924 13 8191 6 63 11 2047 22 4194303
def cc_52_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x8015565404674224203e23e03c13a13813612e42c12252202012001c21631601601221200c30c00c0044021020001000 0x814cac56b2a156ca052b27146aa84eb251369984b906122c9015b1a0550021380184a00611800842c8c0fb2203dc840b9c302ac8009832022c7c07b1e01dab45a001964c705600086cc68162f2050aa00700085cc1c0f001b5cc648e317038002972f8024bdc0931424cc4c492f6034bac0a0008440cc5500094c006510009340020530f0480cd1430d250002152a9044c2409000854c24090009540021730703c00213400845c140b704025c04d730101c 12 4095 5 31 11 2047 22 4194303
def cc_52_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc3f07a2702e01c03616c0d81a09fabc1742b9960a824c2698d01622c0580819002003845108108410001000 0xbe0225ee1133e4999e924bd82a003093394682793413d18672482fa4959b246d01ad003d5801e9400f46cfd2f67894801c9c00e420071f5608f401a739d931ce896e70497250b57a8560061f66e0f73507800c2e00616e02152ae26999968cc8ac003553300d000460c902a5e6153070a8004340020a6605b31a2c95512ccbc2665c0b00083996134c042a6524d00089800414c981e0011530109000428c1c2a0010d10704084010 11 2047 5 31 10 1023 21 2097151
def cc_52_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x920e48091063c28f023c08b122c08a059e36605980630d8814a61280470cf4a3a0ce413510d401a6c68018085c117005811600112010c001 0x2ae134c1415000834d740f304054cb00432c04ac2411b5a02ed640b6b20540065580195500652801946d784f6ad13ad704db5b135d604d35712e37c4880085eccc1772b05ac2015b1c055c0c150008520021380184a006118008420060f80183db600b9c602ab1009839022d5807aad01d00206800816cc805400814cac04800844d4c4d2c2024b0c0500085400717b4e45d006d7401b55d5097401a550065675215100617b5105d00213b2a04ac08118008420020f80183a0060d8008320060b80182db5c079c501ab0405838012ab84d30105400205001a44bbc5334f144d384b00086cc001900081cba40630a01400204000854bfc1100083c0060f32904abf81180182e0060b40195ad30558019460065140193d0064eb4b1360064d74a134d244b801922ca016afd05600213ae704d002130018450021080183e0060f6d602e0dc0880181d00206800816b9805400814d1c8d2fc0540020d344134d1916801c56006d3801b4dd1493401a4500652743141c9c16afb05600613b4204d0020f8008320060b80182db5407835012ab88d2f9054be80b2ae248 14 16383 6 63 11 2047 22 4194303
def cc_52_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xd05a032258cb015c6b8561ac150a554a088d102023f1696cc598321622c413d1e93a268cc89452802e45800b 0x2cb048350140cc2a0011300188800424e01b66fed8001ad9bf160df4363861a2ce0c9be0600022e618152e0059650240021a00105000a6800414de92e00395379499bc244ddc9400349000859bb028dd412001083732680044c006225be0b2c9048004140022e6e21500089800c240021a0039637229000d440022e00315000899b8048dbc22001102de059640240021a00105001859b6a4cdb1226d64a001a496e83cb1c1a0010b36a051b482400210674512d227000d340061e0fa0e00186807830b701658c0900702000d2c1e0906cc09001879b1230006a61fa50338269b204cd89a256e4a001a496d83cb141a0030b00f05000c241f41000399001c999794cd80a20011b3060c95a02cacc0e0010600082974810 11 2047 4 15 10 1023 21 2097151
def cc_52_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xd25a4348654ca1672c8563aa3506644b18e8fe1f0bb3706e01a9a8d46a6a4d01732c25446c0c11620e018003 0x11300082800c540022673a0b39c049d0348e7da273c52001a880046cc6032001170018a80044ce6c2473411000881cc134c5c2a001050008b800434e5ca4003510008d98b0640022672c12395088004400022266456001aa99f934e4c2a65c4e001a680046cc54320030f00087000434ba418001162ad2d000d64e403667c4d0008b98a054cf49a001173130a9c735c007aa71a8e38c4699e144ba89c0034d0008d9890640021e5d20e00186800430007ac5cc52001a8800d3400622003512e427000d340022e0031500087800c380061a0010c388269878540020a00117000889c3958006aa0011b30e0c80045ce182c70a150008a00042c368080034b0df2417083cb341a5b40b383051c10240c81061a1500186966024 11 2047 4 15 10 1023 21 2097151
def cc_52_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xc301800e90e5181a3014602801d0009f03027a0403f827f00fc05f40ba887304e00dc00330a6600cc0190131816300c6018c031014e28072c0018000 0x3bf14cef84d00181400297bc225af0495800a5200293801a4a00691800a426688f81123a0408d860232f0057bbd15200653801942ec84ebae13600649801925e98168018560060b4018290060940182100607401815006113ba24cee48d001924006543bb25eee094801a4e00690bb123aeb48d80095eedc56bb61560025480094e006528019460025086013e0ec4e8741366684c80192e0064b7a505a0061580183ecec0c80182d0060940181d00606401815006047b424cce80c0009241340f3b224cec49001014c006520019440ec503b00180060500093c1704b05c1200060f339020006d3011348006d1074340eb84f3ad130ea84800184ceb010338020ea88d3a914c0061500093c002d7ba735a006d5800b52002d3801b4a006d1800b420068fab423de984f4019390064d7a5131006158018550060fba403de8c0bb2502200717c01c5b00715c01c53006d7c00b5e006d6fe035a006d5c01b56006d4c00b52006d3c00b4e006d2c01b4a006d1c01b46006d0c00b42f7097fda25bf5c95fd025300693c01a4b00691c01a430068fc01a3eabc8f7cd15ff2c56fc9157f0c54c0194f00652c0194700650c0193fef04f40193b0064e4019370064d401933ed44c7b312febc4afab127ea048c0185f00616fa205a00615c0185600614c0184f00612c0184700610c0183f0060f80183d0060bc0182e0060ac0182900608f340220060840181f00606c0181700604f1905400213000834 15 32767 7 127 11 2047 22 4194303
def cc_52_30 : Nat → List (Nat × Nat) := unpackCursorV4 0x9452820cc017a6f05d8b29640c4580b005e2bc134a514a0760e81943205509911222038c7002c04004400800 0x21855c083df6d000760003ae7bcd6001ea800750f742c0031533f04000424f6d260030b3250400065cd741e001db2b36d000f64003b07b2d6000ea1eb250006367b01833e04000420cf4107acd93d54b800e54f51267a64a3d22499e030f4414003090008400075cf3dac003d5000ea1e013ceec9879c160018a9e614c006a4003513b728000f6cf09b4003d93ca6c1df93cee8980018c00084000630ef896772483bd499dc240f20ae003553c729800548006a2001503c6279e2934f100c00305001ab800d44 11 2047 4 15 10 1023 21 2097151
def cc_52_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xd809ae075416a80d403a8035006981d301726adc15b80b5056016b41d680ac035802a815500aa012462480488190031419c0d12cb21083e0804f0001 0x7e80701c80c0c30122ab01c001248170481f98183f80447f0088ff48e9fe11b00095e7f62b4fe8558004a900094e003294006518004a106013e0032740064d8cd09903b12e0e425afe4169fb82b3f603e5560648840a43f81080181d0380320060543e808be80247e6038fcc4b00040a3f413c3b2268738111f901603b01c0e60787640a1f3810001a5c0012601704800052f3ef25a7dc4ac00294800527001a4a00348c0029083011f001a3a00346c6688c9f689d3ec1363b225c0444b5f582d3ea05600305a03c0a400c128820213c6032434045f40160008140e4278f9c4d03c09604e0447cc058044071a70ad00195600329400651800c9eab013a00326c0064d400c9710c1220010bcba41699202b00085200109c00612800c2300084200307c0060f41001700f02a30204c1f408800c0f2b001d0038bf19516c00e2bc614538c06bf17cd6e2f1abc5a3538b269e006d2c00da3c583438a84bf14496e2612bc4525388249e00692c00d23c3c24387647f0e88ee1c91bc372330032bf0d456e188ad00195785c2ad0b054c00ca780194b00328e00650c00c9fc2913e00327a0064dc00c9aab513354e2640064bd1009580192721624709817c0042f42205b8340b506015e0402b4020530010a500413c0042700184b00309400611c00c233ff0430010840060dc00c1b0018357fc05efd40b9f88159d702a7e004efa4099f281186f02256a03ef900795380e80094c0032880024f00040c00182c001040f7cd75ec9aa801a560034aa00293800d25001a460014840028f95991d3de236001464f084b5f1094be112576e242006175d382d0018560030aa00615000c1f34003200305c0060b40041480182574e04400208400410001854 15 32767 7 127 11 2047 23 8388607
def cc_52_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xc40c40c40c029d29c08e78c18a18818428027c27a17627607606e46c16a16a06622be2a02622222201e21450e30a2005 0x20e09a0008146ac2b508455a1009f2ad1325620ad05c1540042700184a00308c002109ef01b41f03583c05c7700aa0e81307702261403d06c075550b40019648322b00021b20b82c40605055803800217202024000c5020e0900021100049e0008140010a8aa41100042a0009540010b800213400422c0f02d81c04aac8d715900e33615481428905d17959a2e801b5d0016b2006d54005a8801a5d0014b200695400528c1624d82a48b050575fd8acbee1558262a20021760902d2e90598180ac0021540042a31f0518220950401260682440c0468160830240b95601140705c8080380021700041e4041540010280025b2030b2405044806058acc07000c2c0008500030880065100040a00095c0032a80061120001600181c 12 4095 5 31 11 2047 23 8388607
def cc_52_33 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e0470220d0e17f43b25d80e8274034ada02ce1641a3791048422ea17009524622300a3c4c22600d306042841210330180082002 0x22012643f2440010590f80a21e812000820752068f984a000c923fd03c7da0680060b0088140018240760410e08c000ca63f214000309804412000c2203b0407f8058fb00921c1a23b40240034c8006910004b641016469c2590d81321202200081c5d20300020515980832602481e2a90385500049e32c0180012bd0a0575ab0ad4111568322ab034550004a900094e003294006518004a100193600326afe44b8ef8953eb1260f624400615800c2ac3403e86607b0c80d55501900081d554034cac0661380b000815001028d5804400c1a00082400108800609000e2f2b445d0034b30c094400c2f42f05d00109d08412a0602300084200107c0060e800c1b00083200304c006095fb80f1dd01a7d402c1e8048004b640b16485a0990141115a0162b301c001030c7c0500040833605481408800696a1592b2b023e00347b08016a0482b00184a00308c0060d800c1a80182685404acd4091fb00f0790125642a90a05a2138ac00195484a0d00021815882a407054001078ab80700040a42516c82e2c8ab44b21202242302c001038d740900041e41c01c 13 8191 5 31 11 2047 23 8388607
def cc_52_34 : Nat → List (Nat × Nat) := unpackCursorV4 0xf63d0f43d0d9ed9b06b1ac2a191a318c1f4785e0781e0619806017158560508aa244902041704001 0xd6c8465800046c5661a000c640011800045c82a1522eb5c003d522e2388b68d2139380034d1ed834003d62001480035100045c0031500044c00312000c4400110000c34001050004448ae56000d540011722b0588aa150004501b4071fd82c8a60a2290240ee08000c448a0db227b6089c1b0ee0687dc192268600010f0004140014f00041489697000e5489493224a448904a000d240010b22382888c0900042000105000434003962221480035100044c886122210440011000043c 10 1023 4 15 10 1023 22 4194303
def cc_52_35 : Nat → List (Nat × Nat) := unpackCursorV4 0xcd01940f2806500ac3d5606a80d500a90350069c0c32185030a02100c10282010402040b4981a9e34006408c80190026184808900110216180c40003 0x5c2340012480060524012d47f25600349400691a3f11f47d2320012bd1f056a3d8ab00095200129c00652800ca300094204827c66c4e82f89b07d13200325c0064b63882d00185600309400611800c1680182500303a00606400c0a8018110030580061700052800093c0b8468002d7a3c9ad4783560016a4002d3800da5001b4600168466c8f40791c85f2350244631dc56a3b0ab00194a00328c0064f800c9ec7512e8e82451c016800c2b00183e00307a0060f000c1c8018352200640060c400c0f00181d00302a44004800c2246d03c001278ab84b236812000a5e0034b51c895800529000a4e0034940069180052134e23e00347a0064b638894c7012500324200615800c2a80184a00308d0800ea3781b0018268dc04b1b007870809001c5f0038b600715c00e29ca535f9466b7288d5e4e1a9801b4f003696006d1c00da1801a5f0014bc00696c00d2d001a5792e4ac00694c00529001a4f00149c00692c00d25001a4700348c00690c00521001a3f7c847c0068f64a0afc9215b91e2af22454c00ca780194b00328e00650e4389fc8613b90826f2044cc00c9780192d0032571e84a400c93c7312500324600648400c2f80185b8d60b400615c00c2b00185300309e00612c00c2500184700308c00610c00c1dc2903a0030720060dc00c1b00183300306200609c00c1300182500303e00607800c0d8018170030264380480041e4693488d0688002132338244660440010800020500041a4641480032880021323182446204400108100c56000caa00086c82c0c80021715982c0018540010a00064f1550983d4034 15 32767 7 127 11 2047 23 8388607
def cc_52_36 : Nat → List (Nat × Nat) := unpackCursorV4 0xe60730331b941c80e20b004fa27a0bd01b8cd815c42e017009884c025052808c24601928c804481c18e005082801400124002000 0x1285190005b649a3649404b800695000d1e000a386464680028c24f89449e12493a0500060900052e0018240010b04480400049a0008180038bc00717400dae800b590036aa002d440052eae92590014aac8c9464d924c9a2419322bb1f05663c0aac981510030bb1c81680042c8008580030ac0061540042880184d8e409400611800c228018440030740060da1581500182600303c4440480042c000a5c0034b1258950005284950580030a80060f24011c4772340032791f04e24989a00193000303838404248936001a688f04c80069823f8944761240030d92401800051a000a3400107123857000caa48d14c9182880064f00049c48b13400126122806000c0a001a3c01e4700908d000d1847e1388ea2692200a000c123641340030381e4041b31264831300030992141024192247d2388e84680064f03e89c01213400326120806000c0a000924 13 8191 6 63 11 2047 23 8388607
def cc_52_37 : Nat → List (Nat × Nat) := unpackCursorV4 0xf501e60bcc07980f105e007bc0f10de103c203800f000df03bc0718c3bcf710cd619a80b1876300c4056c3884b10001a0c3008208000800000000000 0x4be2340032492f09325d920000834003289308d72601a84bf25c97a4a12e88d25c8ae0019580032a92e0540004a60019440030380d40400041a0008340012980021300062f000c5a0018ac00314800da7000b4d96c49a00692400d22cb524196829a00652400ca2cb31410010ac0061540042700084d00107c0020ca5901732702296203c3880480062f800c5e0038b73e516800e2b801c560018a6003148005af800b5b0016ae002d4c00da7801b4e00369a00297e7b92dcf42570014a600693e76926801a4b00349200691c00d22801a439cc4820028fc00d1d801a3700146600257e720adce11570012a600653e6d0a680194b00329200651c00ca28019439a62820024fc00c9d8019370012673344be63895cc312796e24600217c00c2dcb005a0030ae0061580042980084f00109c0021340041f80083e0030760060e4004198008320030620060bc00c1700182b00304e00608da081100181f00303c00606c00c0b801813226024002d7000daa00183c0010700060d000418000a5c0034a80060b0004140018240010400060525511800194c95828000613000424001844001080006052551a24a91280032480060b00041400182400104000317c0062d800c570018a6002d7c005ad800b570016a6002d3c005a5800b4700168600297c0052d800a570014a600293c00525800a470014872b88fe5691dcab23795046600257c004ad80095a0012ae002558004a980094f00129a00252c004a500094700128c00651400c9f80193b00326e0064cc00c9780192b00324e00648c0042f80085e0010b60021680042b8008560010a60021480042780084e00109a0020fc00c1f00083b0010740020dc00c1b0008330010640020bc00c1700082b00105400209c00c1300082300104400207c00c0f00081d7204a929816000c2a3260240016d926cd900051e2e92380014680068c2520140018249426a0e4c9b210034001864 15 32767 7 127 11 2047 23 8388607
def cc_52_38 : Nat → List (Nat × Nat) := unpackCursorV4 0xd406907481a018f0c6063011808c0460210891e48023051028804401a20c826403201804c004081a18b085801070608300084001 0x35300065c001d7a7035a9bed5800752001d3800f4a003d180074298c8f66f2399ba8d668a319b856a6d95600352800d460034d800d359a04ba5f92296816800c560010f48a83a0030e400c360010d4004340030c400c1e00307400c1522a048005240034c25f12000e0c1a20209b296a6c25600392800e4699e8fa5ea3200157a6b95a9ac5580055200153800d4a003518005429aa4fa6493a9a84da5c1320034b800d2d96616800c560030f9a18320030b400c2500107400c1900105400c1100109000d349a497000e5800395268a509a05726795099c0a000c240034d000414998d7265b5099457000d580035526495099006000c14978480038380010d25d93000e0826335c003d6000f5498ad425d1200030f2620309788f260a340034d25e23c 13 8191 6 63 10 1023 22 4194303
def cc_52_39 : Nat → List (Nat × Nat) := unpackCursorV4 0x969f280a48148028e04d889ac0b1886300c6016c42d015902b201600ac0057026c84d409a8035006a00d401884133c240428405000a0004200408001 0xc5f0018b600315c00629800b5fabc6b756cd5c005a9800b4f003696006d1c005a1800a5fab24b755895c00529800a4f00349600691c00521d5323faa04775348dea491980095f0032b751856800cab8019560012a600253c004a700194d00328e006514004a180094200327e0064f800c9d801937003266d204c800c9780192e00325600649c00c9191a1220010be00217800c2d80185a0030af4e81580042980085200308e00611800c2280183fa5e07c0060ec00c1d001837a3e06c0060cc00c1900182fa2205c0060ac00c150018279fe04c00608c00c1100081f00103c00207400526000828001060d1c080004a60008180010604640400062e800c550016ac006d54005a7000b4a00168c002d0a7991ecfd2399f846b3a88c67009ecfb1399f426b35c4c40042e80085a0010ac00615400c2a00084e0010840020f80041e80083900106a0020c80041880083000305cd1808800c0f1180120010693c4d72761a84f825c0034b00069527512800182c64e0400071b279a34001c649ec8c13c09327592000186c9ea0c00020d00042a000a5c003478002d7a799ad4f23560016a4002d3800da5001b460016853c496a7812b001a4a00348c0068d800d1acc613d9de2733b84d664898ccc1299842432d816800c2b00083d68a0740060e400c1b0008350010680060c400c1700182d00304ad140880051a001a3098226001c0808b8084ec35a9d66ac006d2800da3000a5e9d44b53a495800529000a4e00349400691800521001a3e00347b32c4e660098cd112d9d025339c4965c090cb505a0030ac0060f400c1a80082d00305200209400c1080181e22c0240020d26e12e4d92509ca2b800656000caa4d715000303838804000e364e04680038c938d1826d8a64d81400030d93881800041a000854 15 32767 7 127 11 2047 23 8388607
def cc_52_40 : Nat → List (Nat × Nat) := unpackCursorV4 0xba0dd02e03700b415a02d01641ae15606b01541aa03779b02d806c03211804c005c12c09582ac0501a801400a004a1a309102022 0x149000d24a284828d8300034a000d4400106000c3ca288d28f25aa3a95800e4a00391a8e23aa348d80055ea3256a8c1560015480054e00352800d4600150a8b93ea2c4ea8a936a264c800d2e0034b68905a00315800c3e6920c800c2900308400c1d00106400c1500104400410003d7287a5ca1c94000450003910004280030f000430a088d000d241c804000f5c001542838500034c282120a060c0004201c804000c1000197a8825aa1a9580065200193800e4a00391800642a188fa85a3aa148da84a32a1056a8315600352800d46a0a4ea811360034b800d2da0216800c560030b800c2d0010a400c25a000880042100108000c1e0030648e0120030448d810 13 8191 6 63 10 1023 22 4194303
def cc_52_41 : Nat → List (Nat × Nat) := unpackCursorV4 0x88020c58109f4457995815601580560154155014c252054415100cde3204c803200b842d04b402a0ca802808a002800a00250c8c22204022 0x32a80025329f89e53e13400102800714000dae00084d00108a0020f400c1a801c5e0018ba002d74005ac800b550016a2002d34005a2d4525da6e4b34ac956a1128800a4da8248b5005768c8acd0d155a7a2a20025369e0a280085d0010b40021640042b0008550010a800214400425001849a760900021180042080083e0010640060b9a601100181e23c0240028d000d1a514120a680600064f000c1e53935aa706ac006d2800da3000a5ea6e4b54d895800529000a4e00349400691800521001a3e00347b4d44f69989ad0c12da642534c449689890d3005a0030ac0060e400c1880182d0010520060940041080181e23a02400208000dae52d15ca582a000214194810001b5c0014a14a41429211a00193400346149048291818000830652040006080005af52e35aa566ac002d48005a7001b4a00368c002d0a9512d52825600349400691800d1f001a3da4e27b4584e68509ad26131a4a25b4884969082d00185600307c0060f40041c801835a400640020c40041800182e003052d2c08800c10b4a020 14 16383 6 63 11 2047 23 8388607
def cc_52_42 : Nat → List (Nat × Nat) := unpackCursorV4 0x84220828201d8c7505b486b09ac05f317815e0150a53054c049290c64204dcb3508d403308b072c00b00098c201080020003140420004000 0x3278ca04c29c82652a044a6e0780060e2af81a001830a5226800205000e36000c600032d9574582ae036001868a560c80061800042e541054a700794a00d00040800192c1c62414780f28401a51902c00305156809000c105071240010280071b00063000196cab02c155c1b000c3450d0640030c00021729e02a51d02ca0c048002050005ae001b54aaa2700064d29a826525044a180780060e2aa01a00183000102800297000d2a5521280032494700f28281a51602c00305154409000c1053413ca4626946c4b28189200084c0010280060f2a611800194ca9e28153813000c2450a0440030814cc0f29101a51a02ca040494500b2a581254b234001021530d1000c96037120a260580060a2a50120018200012bc002574004ad0009560032ab4ec550004a900094600328b4c04f800c9d5211360032654484b800c9550112600324400215800c2a80084e00109a00213000c22800842a9007cca00caa38170e302200103a0020680040c80081600102a002050004088008440034a8002932a209454312400104800714000dae000844 14 16383 6 63 11 2047 23 8388607
def cc_52_43 : Nat → List (Nat × Nat) := unpackCursorV4 0x843906060c041808300fa19f00be007c00f801d833a817304e209c4037826d04da01ac135806016bc09740ae805c02ae155c02b01550298240658001 0x18bc0031680062b000c5200169a002d24005a2800b41b0049b5ec926b9122d7f2410012bc002548004a700094d00127c0024cabb89556c1260010b400215800c2680184900308a00610400c0e8018150014695f4d22be1a2000a4caf64915e891000520000924af04915dc910004a6576148aea2880025000381000184c00e0815a048000c1e000a40ae02815a048000c1e000a40ada280002d32b99a45723440016815c4922b792256e148ad82895a448000c1e56b030ad02715904d2b38a2567124ad0468002572b30aa00094c0030295904901b01a5692340012b8006550004a6565148ac6288002502b100c0018140018be00316c0062b800c530016be002d78005ad800b5a0016ae002d58005a9800b5200169e002d38005a6800a5f0014b600295c00529800a4f00149600291c00521800a3f00147a0028eec391c800a37b0846a0028cc0051880095f0012b600255c004a980094f00129600251c004a180093f00127a0024eec089c800937afc26a0024cc00498d7912fae82575a849eb089180085f0010b60021680042b8008560010a600212c0042500184900108e0021180042180084100106e0020d800c1a80182f00305600609c00c1180181f00303600605c00c09800820 15 32767 7 127 11 2047 23 8388607
def cc_52_44 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e808e808d828c828c808c808b827d9c6ca26c806c806c806b036b006a816a806a016a0069815627314a30812f82209e20801f82119c11011002011e01000002 0x183c0d40616648d000492000930b322400029780052d000a560014a400293800525000a460014856788face91d59c236b36464002578004a900094e0012856684eacc09b00092e00125a0021680042b00182d02a052006094600109f7019242022002578004ae8009560032aa006550004a900094e001294002518004a100193e5682740064d9a709900192e02c254006498900910008560030aa00213800425000846001084c8c0f95981d3de0365d206435c0b80a8151970261340440020780040ed91120b260781500c2c891a32c0201ce020002d3c005a5800b4700168600293c00525800a470014860028fc0051d800a3700146600253c004a58009470012860024fc0049d8009370012676544beca095d92127b2024600211c0042300184500107e0020ec0041b800833b1e05ed580aec7013b2b023b1a03e4a006ec600b8e60130018be00316c0062b800c530016be002d6c005ab800b5300169e002d2c005a3800b430014be00296c0052b800a5300149e00292c00523800a43b7a47f6ec8eedc11bdb42330012be002574004ad80095a0012ae00255800caa80094f00129600251c004a180193f8582760064dda689980192f44425600649c8f89180085f0010bc0021740042780084e001096002128004238008460010860021080041fdae03e0010760020e80041bda80360010660020c800417d9f02e0010560020a800413d970260010460020880040fd9601e00103b62c0700049e00182c00e040002d78005a9000b4e0016840029780052d000a560014a400293800525000a460014840028f80051ed7d13dae226b5ec4b6c4894d88125aca2420021680042b00084a00108c0060f400c1a80182d00305200609400c10d702340012680031780062d000c560018a4002d34005a4800b4500168200297800529000a4e00149a0028f80051958614daec2935c8516c28a0d7c12dade24a0021680042b00184d00309200611400c2080182d00304a0024a000c1e0070300014bc00294800527000a42af04755b88d8004af00095a0012ac002548004a700094a00128c00250ac189f57613ab0426d5944c80049700092d0010b40021580042500084600305a00609400c0e80181900302a006046b689a000924 16 65535 7 127 11 2047 23 8388607
def cc_52_45 : Nat → List (Nat × Nat) := unpackCursorV4 0x8f0441e2010277d23d89bd8d836c0358594cc816403109842be243e21810448204101f888f844122010087c23e01d10e8070201c 0x2d984cb56112cf03c0010e2df0340010c2ca81cb4e0f2cd034b460b000428b7809000420b28072d913cb4c4b02a0180d405000c3c0a80c2dba30003532dd140b7213000448b3811000440b620f2d4834b4a0b2cc024b24072d082cb6c092c881cb6c8d2dbb44b400b000428b6a09000420b2007000634b42482d90300014f000c3c20e0c00075e001d480074e001d080065e001968006560019480064e001928006460019080063e0018f6d993db624d6cf12db604a6d7925b404840045a00115a168395de0c400c2d63e0a400c255d2086d52340014d000630b544800075e001d6800756001d480074e001d2800746001d080065e0019480064e0019080063e0018f6d693db464e6ce135b584c6d592db524940045a00115800c3d5660e400c356140c60282969e08400524b42482d30300014a000c3c1b40c2d0a340019780065200193800642b4e8ead2a360015780055a001558005520015380054a00151800542b484fad193ab444dad01320014b80052d001168004564460a44e8210030746a8190030544d011 13 8191 5 31 10 1023 22 4194303
def cc_52_46 : Nat → List (Nat × Nat) := unpackCursorV4 0xde26f03703b41d616a07483a01cc16603283940c80e307103880c406202e8b48ba4051067073809a0cb0a581281920c60d3be027 0x177c4900042e5c902cb840397440b2e20105d8030bb60297440b2e200a5c4020bb026175c052ea8985d3130b88259710072e88175d0029b9e045738086e68105dd34905a6837704faed0995d903ebac065724076e100d5d4016ba402b730052e180a5c5124b92088002092e201a5c6140b86069710082e180a5c5124b8408800205301a2f59045dc044bd80094aff8af5fc152b9025b7044aafc8935f6125bda2497b017800c2d001856bd60a400213af402680084cbc809578411aef022dcb0440010840020f800c1d0018360010657280bae4016dc701eb8203b9f0d3f389a758b34d00349e00292c00d23800a4300147e0028ec0051b800a33cda29e00652c00ca3e6714300127f9804ef2c09b80093300125e0064ac00c93800923ca809e00612c00c23e4b04300107f9100ef1c81b80083300105e0060ac00c13800823c5e03f88406f0280bdc0013 13 8191 6 63 11 2047 23 8388607
def cc_52_47 : Nat → List (Nat × Nat) := unpackCursorV4 0xf13a2d5741d0313c0700b4ed0aca92a0671896208814e488e4344b224881188510c8300841104001 0xb8c492ec04400309000c14b8c502eb834bfc942fe924003152eb044003052ea844bf6942ea044bf40b2e9844bf0942e9044bee0b2e324cba20d2e312cba0112e7834b9c112f503dbce0eaf1836bc00d6e6834bead3ac8b4dbe853af9949be450af8941be0502f483dbcc0eaf1036bbe0d6e6034bde07af701dbbad2000740001130168440010f000c34b880d2f5140b860d2f4924bca112e2034bce502e1834b86052f3124bca112f1830bc4052f0130 10 1023 4 15 10 1023 22 4194303
def cc_52_48 : Nat → List (Nat × Nat) := unpackCursorV4 0xd81d42d21ca4b4bb02a84a61a229e29c19828e58c18828428217e27c17446a56816236015a31df1c01631220e2045002 0x5c6020c3c2797cc082f901060723c0032798240f2f881061724ac2a48c150528298a361104ac1e08d8240bb03814dfb022bf00437c008000cac0541500038b814d14000d2e000a50bce04185c942f3008614040c180697100d30a0a05c30340012a185450000498613050c1606979c083089285e6010c1c2818304d2e201a60e140b860697108c2e19a0000840001061830080004a860f1400012618341430581a5c612cc124a00020b2e280e5c601cc0e4a00020b2e280e62045eb248bb87c97800d2d61d2590034b000695b0e12961b251c344a000293b0c9256182460014840028f800d1d001a3600146585852b090a360612eb8e25b84012b0502360802eb9405b82007b0300cdf9012bec0237b4042fa91a5dd018c080297d04f2ee0225c6140bb60697f854300892001854bb4088006092fa09e5d9044 12 4095 5 31 11 2047 23 8388607
def cc_52_49 : Nat → List (Nat × Nat) := unpackCursorV4 0xe40ee13605a82d0147863811818a0c5022811408a04406182a5a52028053829814a0a4051828c046023011808033a18368102002 0x2052f2a2863f140c7c0a182c0500052e000a3c0038a80020c00042e00081c0038ba84d16400e2a8b8451c746bc002d77211a7000b4d0014ba0029640052a800a510014720028c7208aee33159c302ab9005440049ee3d1350010bc0021771e02763b04200107d8e80e4004190008310010600020b80041162a01ac1402c002490004980018340032b18e117acaa2ee3724ac6c48d8d457800cad001956c682a400253b198a56321460012840024f800c9d0019360012658884bae4096e3105ec600a58a40ab14014e08026b9004382005b1180a8018340030b0002050004185fa014bee0480069630f1285c5010b8a248002132f282262e45eb288bb8b497b1612962b14ac5428d8a44bb14096e06125b8224589c17800c2d001856c4c0a400213b128256240460010840020f800c1d00183600106588c09b03012e2201eb8203b7d44830f1ae5f4010 13 8191 6 63 11 2047 23 8388607
def cc_52_50 : Nat → List (Nat × Nat) := unpackCursorV4 0xa70e942a30a842a1027447c85e827809dc15b716c0580d5c1531144251014014c10ae12908a40270898126009020870200050c1400110001 0x180a2800185ccbe0580029700051e001c540012600025700049663e144c2624979411000412001c5d8428b200715581228e5b35e0016bb978d38005a6800a5d0014b200295400528800a39001462002578004aee5d14ecb82840024fb2d89c8009320012620024c000497000922cb40bb8941670c02ae5905100107b8f40d71b00ee120150288a8002110004a61ea1440030b800717b2ba2e801b5ec9e6ba002d39099a51fe3460016840068f40051c801a3500146387c4f72b09ce55135c6826200616800c2c801856c9e0a392412b1e02300183600306a0060a800c1363101ebfe0242dc553298120008140032417f84c32889264d034c3c04800651000422001820c3c4a193454000c105fd0100038bd94917400dae801b550034b3940947278ae80195a0032ac00655400caa64814ac7628c0064e800c9b63012ebf824400617b2782e80084e1ca0942e01180042100083e0030740060d80041964e02ec4c05593009af581100181e00303a05057000c0a00195400102800206000d2c646250c948bc003177248af64815200129c0025371d0a280094200127c0024cb158956101263fc0bc00616800c2b0e505200108d8e81140041f00083a00106c0020cb2381762502ac8a04d7900880040f00081d16e8a00061732180e63f244bca2898340900040a000814 14 16383 6 63 11 2047 23 8388607
def cc_52_51 : Nat → List (Nat × Nat) := unpackCursorV4 0xc40f0439d927019c026829a026419806600960a5809505ba76c09a82690535c4d01283480920044108e121088401f087811e007020070000 0x190c5100042e0018440012a000652329828000b5d0016b2002d54005a8800b4d001692002d14005a0e7025d0034b200695735928800a4dccc49397891400520e5715d0032b2006557290a880094dc94293908514004a080083e0010740020d80041968002e8420559fc0999501167e01e4260359f40587280967a038cf4278c041715902e675028cea2582dc1700a02e001b4f001696006d1c005a1801a4f00349600691c00d21800a3f0034760068dc0051980194f00329600651c00ca180093f0032760064dc00499e3812fc5c25788049f0189180084f00109c0021340041f80183b00306e0020cf3d817e7902bcf004f9dc08f3b00fe7401bce602f9c804d5922a000844001098fe011000c9e001c5ece08ba006d7b351ae800b4e842695030d18005a1001a3d0014720068d40051880195a0032b200655b350a8e6514acba28c0064d800c9a80192a00324d87c0f73781ce6e035c4c0638b406701008b01254cd806800209000d22000944c3c2a0006483288286010200038bd9ad17400dae801b55cd44ba00696800d2b001a550034a999092b2e123001a3a00346c00657b350ae80094e654294c08518004a100093e0032740064d80049900192e00325a00616728028e2c029c000438d00773480ce68015bd6022ac897000c12001a540012480020b000cac662150ccc8bc0031773292f66425200149c0029372d922800a4200147c0028ca060af00195a0032acca8548004a365b14500127c0024e80049b00093200125c0024b71b816e16025c6603b98c0673080ade4011 14 16383 6 63 11 2047 23 8388607
def cc_52_52 : Nat → List (Nat × Nat) := unpackCursorV4 0xae035c028c5d101a10340067c0cf809417220e381c700841506060c040037f02fe01f01be007b02ee11d80b9047200e205b81b6815d200d5c0c18003 0x60b350936001a680034c9a809834f8b669e160c700b00060b34e81400182438a04000651000c0e000844001029a6cdb34d1b069916c0032d00065934c0b062e058003039a5c06000c0a07a010d1624001c1200042268a13000104801c0834a9b6001b680036c9a50d83448906200580030787740e000c1a693030d16499a408d000c9a001814d16499a348d000c92001814d0c289a2c97345128685144bea090002110198aa00094c00328800205343098033450d0a249774162ee82469136cd1e6c1a389b346130689234d102d80065a000cb26871600012b9a105530182c00181cd060300060501c008001c5f0038bd65917400daf801b5d0016b6002d6400dab801b550016a6002d44005a7800b4b00168e002d0c00d2febb25d0034b600696400d2b801a550034a7ae094400527eb424bd6048e00290c0051f801a3b00346e0028cc00cafead15d0032b600656400cab8019550032a7aa8544004a7ea614bd4428e00250c0049f80193b00326e0024cf4e097e9612bd2424fa0848c0042f80085e0010ba00213c0042700184bcf8094006127388240008430010840061040041f80083e0030760060e800c1b8018360010660020c800c1780182e0030570b80a800c13801826003046d4008800c0f80181e00303689006800c0b80181600302648804b2f92200095c00328800294000d2466c150 15 32767 7 127 11 2047 23 8388607
def cc_52_53 : Nat → List (Nat × Nat) := unpackCursorV4 0xd19f440d006be1af02ac4859a140830a0c0782ddc17605d806a31a80690522148011041e987801c08700112c4010f043c003300810104001 0x169e002d2c005a3800b4300149fe1092fc0123800a4300147fde48efba11b800a3300129fdc052fb60a380094300127fd944efb009b800933eb025fd384af9b893f24123cf808fc8c11b3882280083fe3c077c640dc00419f1202fe18057c1409f79811ee801fdc0037b5c05f5f809801a4c0018bcacd16958a2b000c5200369a002d2400da2800b41d6e4b5acc95800d23001a450034740068db4a8a6ebd149d7828ba605074d894e91121ce00b400615800426b5404a003092006118004228008440030820060b800c168018256a80440068c34809800702024c021ad8d6b591ab001b4a00368c0029797492d3242560014a400293800d25001a460014840068f800d1ee9a139d1e263a804b75d094eb9125d0e2439ac16800c2b00184a00308c0060f61801d00183600306a0060d000416c3002a0030520060980041280082400304200607892809000a34003069adcdb35b1b02b126c0034d000699174930666058003059ad40a000c1232a0200016b800615000eb62b3568003ac8c915835992e6b22500014800061b210834001864d620c197812000cae000c5e02a8b404d15800629001b4d001692006d14005a0e9524dd5e493ab891750120ea915ad4a2ac00651800ca280193a00326da7c4bb4709165705a0030ac0021349202500184900308c0021140042200184100303c00607400c0a924012003261a3448003818353020d504b5a9095800d25001a46d3c47da308c8004af09a15a1b82ac002548004a700194a00328c00250b5609f69813ad5626da1c4c800c9700192dca40b400615800c2500184600307cd480c800c16a2602a00304c00609400c1200081d44c03400606400c0b00081500102800604400492001824d524d9aa0980098b60019680032c82685832502c00181cd4e03000605072808000b5c0030a80075b00aab4001d641b8ac1a94573520a80009400030d884c1a000c326a3060c8409000211000412001944 14 16383 6 63 11 2047 23 8388607
def cc_52_54 : Nat → List (Nat × Nat) := unpackCursorV4 0xb20b01b00ae1aa2a62a036f96e06836806806806236206016005c25c05a15245205014a34a04814804423e338334201a 0x2c983c1ce040005501ce1400042c1ce071000540010b07381c001978bca5a0039580065200193800e4a00391800642dbe8fb6f23adba8db6e232db656b6d156db04b89412dcfa15b39855db20bac682ddb207b6c019d9e04b66811d940436b12400113000414da4493620340a80536802c1741536702cd921105f846d901176601ed960776481cd904900045c1760b03b0540a80c3620200621500044c00311073924176150004241ce490004141ca55b39155daa52b6a146da64fb68932d824b76012ad9e49b66925d944905f056d8e1545c85400113800c4a00311800442d8c0fb6283ad860db61032b1a0bb6082d25007b6001d 12 4095 5 31 10 1023 22 4194303
def cc_52_55 : Nat → List (Nat × Nat) := unpackCursorV4 0xde2de0dc1d44d40d21cc3c63c60c22be28ba8818618608228018008007e17c17c045c4213c33823803043002e1055002 0x182054dfe0f37d04461211b7c845dfa0bb7e02ddf40b37c9340011718283c6584d1828540010d02a020da40419613400105195156cee5578194ae0451b7b93dde84eb80136dfc4d77d934dd24bb6892261015b7c0556061500044e00312800c4600110ac783edee0f77b02edc20ab7a826d84089ab01ede807400524c861100054c003512c983c001132c9824de496b78a5600157800d5a4e25580055200153800d4a00351800542de04fb7793addc4db769321cc4bb6092dcfc15b3b055dd812b75846dd40fb74832dce0ab73029db209b60821db205ac6015da00533a95440215367024001171000243b61500044c0031102a01c38415109956ce85577392edcc4b76c125d8048901856dca154ff85400113800c4a00311800442dc80fb7183adc40db70832b1809b6c0251cc07b6001d00193000e44 12 4095 5 31 10 1023 22 4194303
def cc_52_56 : Nat → List (Nat × Nat) := unpackCursorV4 0xfdafa1fa0f81f80c1cbe1bc1bc0ba1ba0b8181c7e17837427407404b54814424404404023a3099080023020020001000 0x12ac006554004a700094d001298006514004a171413ee06265bb04bb6a8910008560030ab4ec15000423001845e4407c0060eb9081b001832e4005c0060ab8f81300182200103c0020740041a0008340018bc0031680062b000c520016b4002d5800da7000b4de3a49a00692400d22f1c241e3629a00652400ca2f1a1410010ac0061540042700084d00107c0060e400419000831e2605dc0808b7580f6d401200146997c112c981e00094ce306b5c5cd580052f001a5a8e44ac00294800527001a4a00348c0029099591f6f723ddbe25bc584a78a892eed121d000ad9ec1578a025713046e22075c400e78381b6f7031e0e04d6380977500f6d3012e020499e85520782a6ff0340010b90380d2108ab679155e2227dc404f78309aef41328220adc3c1560682a00084e0030940061180042158e036e0c06bc380bb7181570d026d8a044cac07b7a00eb2c0200014a0cb01400049e32c12c81c0a80020f19600e000b5e74e6b4006d58005a9000b4e003694006d18005a170b25ae144adc188f9ab11ef0913ddde273b744d784098e7f056cf00abc1c0fac781ef0702ee0c053c0008b7f010efb020e082680021300040a70103c 12 4095 5 31 11 2047 23 8388607
def cc_52_57 : Nat → List (Nat × Nat) := unpackCursorV4 0x8101ec67909e407805e0076095df57015815601541550154055015404d213404c052c149091c2450914043090812b5c12704000820200002 0xe4a00391ba094ae8051b9f84ae7c11b97920b260f39d8540a611b9c845001d7ba6b5ae98d5800752001d3800f4a003d1800742e9696ba4a56e888faca23de9056ba3156e8a4faca93de8a4bba2129e6a48b99921e5c48311856c40157a183ee840f79e83cdc60e76e835e780cb9d031e700c39b13ce684f39694ae5651b9912ee624b6e2846bea1179802ee5e08b96a34b860d395924bca112c8a340014d2c8a34001492ee954e4e15302054e528f79423ae6a8db99a35e5c8d00055ee5856b951560015480054e00352800d4600150aca93ee524f6ca12ee504b711056c061577681de4c06792815d840440074f003d380074d00193c0064b00191c006430018fc0063b0018dc0063300353c00d4b00351c00d430014fc0053b0014dc005330014bc0052b00149c0052300313c00c4b00311c00c430010fc0043b0010dc004330010bc0042b00109c00423b9407ee381bc4605f110130010c3820200010836b010 14 16383 6 63 10 1023 22 4194303
def cc_52_58 : Nat → List (Nat × Nat) := unpackCursorV4 0x9609609609609419406586216206015e15e05e05e05c15c02d82822041c21c01631221200c3082042002000000000000 0x3ad854ebed6baf35600197baea5aeb89580065200193800e4a00391800642b208fb94a3deaa4ebaa139e8a4db94931e8a49ac9125b9415b1c055dbe0b7ad029eb2097708210014939b124e684d3a8854eae96bab256eaa8fbaa23de888d79423200157ba995aea45580055200153800d4a00351800542b244dba2135b204bb9412db8e15b17055dde077a8019e9e057628110030b02a020003d70007500031702a050e5a483a083c001943a5150e800b396920e7e0f000650e8e5439f02c0014f2c892c0014f2c892c0a88f398010 12 4095 5 31 10 1023 22 4194303
def cc_52_59 : Nat → List (Nat × Nat) := unpackCursorV4 0xa9054829c54a2a40c6de3411a08d04605d30e617303889578aa05312904db86c03601b00d046423108d5c6803401a00c84070001 0x77e02cefa04000655000c2a00185400169c002d34005a6001b450016840029780052d000a560014a400291800d22800a3e00147a0064b7bf894f7c12500324200215800c2a80182def6053de809400c108018540018bc0031680062b000c520016b4002d5800da7000b4d00149c0029340051f001a390014640028c7bc0a680194900328bddc5040042b001855eec09a00612400c22f75041001251dc80f02a018000a5e0014bbdb495400529000a4e001485d5c8eba411b000956eda2aa002538004a5000946001285dcc4fba989d771136e582640024b800496800856c940abbc80b76d81280181d2500325e405473008f47134001248002573b6a2f000c5d0016ba002d64005aa800b51ede4bbd74967a612af6e2510012bc002574004a776d1490012840025040049f000932eac255d184993882e9280590030aa39814400423642045de203bb68057b501e7690300032a800615000c2a000a4e00149a00293000d22800a420012bc002568004ab00095200128c006517b589f00193aed026c0064c80049700092d0010ac00615400c0ef67019ecc02a00604400c2a000c5e0018b400315800629000b5a0016ac006d38005a6f6424d003492006917b192080094e00129a0024f800c9c80093200126200215800c2af6204d003092006117b0820800a34 13 8191 5 31 11 2047 23 8388607
def cc_52_60 : Nat → List (Nat × Nat) := unpackCursorV4 0x80007e837e017d817d806d216c026a836786628a61036100600260005f815e825e014f1e4f004e814d824a861f571e811e801d820f9c0f010f000e02001c0000 0x12980065100040c00183c001031e8096bcf92b00095e0032b4006558004a900094e003294006518004a179e13ef3a275e704dbcd89909a12e1ac25b63416b3f02b54704a96208d1b00f9ab81922a02a4580525d40987501080181df340340020640040c17501600302a0020473a8aa78c02441c2482dc1500040a674264f3027883c4d10103279702c1340399cc59000c9e0009380032680024c11409412c1201ae07883c0a3c5810000a4c0034880020a000c1e0008301ce0200025410702800c0100014bc00696800d2b000a5200149c00692800d23000a42f2847de4c8ebc911b791232f202b5e3c5590789701512db180b59f41593601700182d001052006097c70110008210010409b00790b00c92d0122640224a4043c60160141540010299c89906b09e78b1341780c9e280b00a80e000c5f0018b600315c00629800b5ff966b7f28d5c005a9800b4f003696006d1c005a1800a5ff924b7f2095c00529800a4f00349600691c00521fc423ff80477ef08dfdb91980095f0012bc00657400cabe7c1560032ab9c4550004a980095200129e00253800ca5d4614a00328f2c0518004a180094200327f1ac4fa1a89dc3113a00326ee884d9af899b5513200325e9a84b915895a2712a00324e5d0498988919271220030ae00615800c2a80084f00109c00612c00c2500184700308c00210c004217b603ff6007deb40ee0d01d7ac037f4c06de880cd8e8197a102ff3205de580ad06015795027f1a04de2408c6981100081f00103c0020740049e78602c0a8040002d78005aef833550016a4002d38005a1000a56f064aa00293800525000a460014840028f80051ef5f13de9626bd744b7c3894f85125e5824200215b3302af1803de1606a0060b5ab014ba7025656042002973a511a000934f068bc003174005ae800b590016aa002d440052f000a5d00149de0c92400521000a4100147c0028cbc10aef53159e982abe04547af096f491258e40bad5816400c2ab2b05100108d9781178b816f0a025 16 65535 7 127 11 2047 23 8388607
def cc_52_61 : Nat → List (Nat × Nat) := unpackCursorV4 0x940a5008a2a241870a1818409e8a7029bc16e05b806d05b404c85282470d0463728d813408d003400cc1157854014044820c1808a0104001 0x30f000438f768c310164003530ef948003513df940f7c130ee048f24113de840bea55393954001052ee954c0815000410f76d13019640034b3dd1280034901c920f360b3dc828f7009019020cf6592199486bc50000d3c0014e000d340014c3d7848644101ef0340018d32f8440030f3dab5af68d580065e00396800e560019480064e00392800e4600190974a3e6448f7ca12df664a7d9125f36486c785ad0015aa404a96411a1a03a86c0e5d183665e0c400c2df620a8004290010a1d1826003094004214da07898012cf4553d28348384d1808540010533ca64f5e5320f944820193d702c5d20733c16400353000548003510005408644e1ad9306461320f838f480c1960200019420e05055c0800075e003d6800f56001d480074e003d2800f46001d0bd5a5af5495a0fa3e5668f7d493df3a4e7c9135f504c6c705acfe15a3783e0030f4004390030d7d38320010c4004308de0ba120296b8089b00216b0083d283c56455000414cee9919114cf4851183064f460b15981ccec5911493825e4c000d2c0014a000d24001483cc0381ac0c0cb82400149321844 14 16383 6 63 10 1023 22 4194303
def cc_52_62 : Nat → List (Nat × Nat) := unpackCursorV4 0xba05700ad815b00b405640ac805802af0346327c24f019c0538026814d00990322211e51e0b31164c2c6c58c82190030043c486820d0018040c48003 0x305801c08000c2e007050fa22400060f0005287db150fa22400060f0005287d81503bc088002d73ef1ac7dd3540016a1f70963ed12a7d9158fae2a9f504831182a00183cfac061f4c553e88a47cf144b8a08970c0d3e98925e5044fa2468002573e78927d42340012d9f48590004ae7d0158f9c2a80025431102a000c5f0018bc003174005af800b5b0016ae002d4c005a7800b4d001696002d24005a3800b45001686002d040052f800a5b0014ae00294c00527800a4d001497fc892400523fef2450014860029040051f800a3b00146e0028cc004af80095b0012ae00254c004a780094d001297fb0524004a3fe91450012860025040049f80093b00126e0024cff2097fdf12bfaa24ff3448c0042d80085a0030b200215c0042b0008530010a200211c00423001845e460880020fc0041d8008370010660060bc00c1580182700304600607c00c0d80181700302799859000c9e7a3138003268cac4c3da8267ab044003078acc0e000c1a2e90300032d8d585a000cb27ae160cbc2a80061b1598340018645d20c1ed00f3d501a64a164003259e284a000c920e6120f40079e400d000c1601502800304826808000cb61281680032c9e5c583210aa00186c02a0d00061904d03079f02cf1e049d6c5500040a000820c702c80064f3e389c00193438c261e500f3e301c7c5034386061d445500040a000810c5c2c80064b3e18940019240f6241e740b3e10147c10240ee041cec1500040a054010 15 32767 7 127 11 2047 23 8388607
def cc_52_63 : Nat → List (Nat × Nat) := unpackCursorV4 0xe903cc0f940f280e403c20f8407001d6151532240c3826b38d601a41269c4c029408b8e17002c0420703c087800f001e00203838107000e001c00007 0x7ff12480023401b0187fe0147fb0147fb1247fc23401a0187fa0147f823480634401912880312480106c7fd0647f905c7f705408904c2db03c00182c97c45f97245b97145796c45396835f96535b96335795d35395934f95634b95434795234394e25f94b25b94925794325393f24f93c24b93a24793824383723f82c23d82a23b81223a93423791b2369022358b72348b015f00095e8aa15b89a15a89815786f15685b15300095285414f00094e84114b00194a83f14700194683814300094283713f83013e82c13d82a12f82112e81212d7cd05f7b705b72405a6820575c00565b405356104f54904b4b70474a804348103f43703b3a803736103328502f22d02b17a02713302380f01f00181d80c01b80a0198080170018157f601301801100093c00182c007020000b5e000b52000b4e000b42000a5e000a5a000a56000a52000a4e000a4a000a46000a42000a3e000a3d7e813d7dc1357e612d7f41297f31257d012100085a00085600183d00183500182d0018290018250018217db234000934000c5d000c59000c55000c51000b5d000b59000b55000b51000a5e000a5d000a4e000a42000a3e000a327f115d7e11597dd1557f01517e712d7da12500185d00185900185500185100084a00084600182d00182500092800183c007030000a5e000a52000a4e000a427e323a7d923600095e00095a00095600095200094e00094a0009460009427ee13e7e113a7ed1367d013200092e00092d00085a00085600182d00182500181d0018190018150018117d8134000924000c5d000c59000c55000c51000b5d000b59000b55000b517eb25d7e62597dd2557ea25100095e00095d00094e00094200093e0009327e212a7d712600185d00185900185500185100084a00084600181d001815000a347e83587e7354000a5c7e62587e5254000a505ca0540009247e32587e225400095c7e11587e01540009505c7054 15 32767 7 127 11 2047 24 16777215
def cc_52_64 : Nat → List (Nat × Nat) := unpackCursorV4 0xac0ac0ac09c89c09829619229209019008e176c7607416866806615e45a227a2411c41c01060c20c0044040021001000 0x2068a540c14681e25d0284b5644252e284681d05d03808a0691a0005245c30690304917082240b1248144690408da07d1ac0da348192b502e55a0549f40993d19b24c3344940029239405a5c10ad0224f2041a213d14c47d2780fa4b203414000c2480402901cd120349600c920001848001151c9c243dd15a6832acac45392a4a124113e2b726450c4b80f09100045e7b90b50161580022900044e0018940031180022100903e0018740030d803c1903982e0018540030980ec1103e81e01903b00a042025a200e12c0018390060420149240105c8000a8ff8131fe02240383c7ff088ff60f20151a3ff0547fa0990080720091a3ff814 12 4095 5 31 10 1023 23 8388607
def cc_52_65 : Nat → List (Nat × Nat) := unpackCursorV4 0xc60c41c40c21bc3b63aa6a24a01a00a00a009c298269868064260248c4613e43c13c03c03a13a03a0362322038001000 0x107c4f20f0a602e234000a980014d01711a00054c000a4907ad100032e41da5483a2990724f000696409a4882f4890408d20549600063405c4680014d00029e02e12c8366b506ad580032f41a25a8334ac00194800327000e4a001c8c0019086691f41923d81527504c4e60c49b41913183124c0be4956542d2e505600185a1040a40061280782181a4680014d2060922e484482f46d0568d606d1a41715a82d2ac0c04d86689a80053482625d0264b5ca42d2e4056827279026d3207da2415a4482629800149209c9a00053c05c2580b88d000292414a5a8284ad02a8fa0991ec11a3582246400157a094ad412156000aa4001538006a5000d46000a840be4da08c9a8cd12e82225ab2816971c2b000c1d0710320030540ec08c0b13c 12 4095 5 31 10 1023 23 8388607
def cc_52_66 : Nat → List (Nat × Nat) := unpackCursorV4 0x8610c201b6a666cc190b20622c05532a048c888f21e03a2704e01b1306588a1140262484901111c612820004 0x10bc8d0002ae42e95486d6880019b21ad3243415c8662a90c85321889e43092c85f0310b8052144a442c8388560690b28d215c9042b12485a4690a0560002a8000d448580910aa1121452642795c84d2a90a64f211c0c42281484c2890880521451a42595483c28908605213d1a42613c84c24909a8d212ca6000d4405c4680014d01711a0005248474690884f211092422a34843298003512149a242825c001ca909c5b2128b242494c8482780014b21180c421014840468001570006a441d940 11 2047 4 15 10 1023 23 8388607
def cc_52_67 : Nat → List (Nat × Nat) := unpackCursorV4 0xb205806b83581aa0d20e883401a004e0a701302921ba3dc825e22e011188803051800c0048624010088002861400418104080001 0x8770205d001c8760105c401087b13c87502087a0145d003887403487612c5c40148740305c402087714087513087303488334e81a34d88223987f23187e14987d14187c1398791317d303d72b03a5e20366850355cc03487801e87201203305489745e86145d001b5d000b59001b55000b51896349894341000a5d834259000a5589325189224988f24100095d82515900095588e15188d14988a14182d12d81712a88712688412587112400185d7b90590018558700517d204d72a04a5e10466840455cb04486a14c86714486e13c81a12c86001885e01486c15c86914c86513c86312c85d01486a23400095c86915486723405c23486515400093405c23486315400092481a234860234 13 8191 6 63 11 2047 24 16777215
def cc_52_68 : Nat → List (Nat × Nat) := unpackCursorV4 0xf85e87b17609ab209d3b62644c0561282484901201e3344588b0160206400800a31402802184008010010801 0x81a4680014d00029e40d234000a4905c8f60651d4542368a646b1428d2280ab44b955000a9c003528006a300054289f27d13c4f62749744e12d72c0b4bc81580060ec4d81900182a06404620ca42ef8448994680015b225cac43595082d27902e4b17782a441a34000ab8003d722089244001487f24912a0d22249a000524000cb91104d22452643192889004910c8d00029a442a34000ab91185321949e4458148892a111052175022443150885290ba411220408440024 11 2047 5 31 10 1023 23 8388607
def cc_52_69 : Nat → List (Nat × Nat) := unpackCursorV4 0xd006803401982c61e302b98aad4c22601282940480a304e0e7003411904b845421a40d006023001608b005802c01600320084001 0x8bc2590e8051718a045d93087306918893a3092146023e8bf46514452a1c8a345f12e8bd25ae5e12a2e82340e82e8b905b1f6d3e3e1a5c7bb478f16871da93e3b125c732478e14871b68fe3611dc6a2378d346716c53e2b8a5c5094a89928f0e251a1b4a1c2d13f8522770804de0f499c6912f8d025d19e4b5f5027bdd84b72e094d1211d7b4232db84356907ea980ed2e81ba550338ce05f1940ba32015c630278c504717008a0400fc0701b80902f00c04e060a22f48548b50911641122d51a4599308b224916c8d22b4b40005608a02a8bd01922d02c4588548834a915e4f21b0aa02e234000a680b88d0002924573448ad4d912e9920b92640ca3c8ac2991564f00029645493c8a727903051a20ca2c5292e8a425ae5a1297982345182e8a204503049179422000528 13 8191 6 63 10 1023 23 8388607
def cc_52_70 : Nat → List (Nat × Nat) := unpackCursorV4 0xc4310c42a7a8291a0680a028094e4188a206a1645455054150360d02c8b024881200620541000400 0x47035c8df6a91b29223789a46e8388dc069180082369a646cb4c8d72991ac1323542045f8308cb07917a0c21f8a546894605c25d0284b5cc8252f78468cc05d17c08a0789302e125731094bdc11a2e4182f994a8cd28d0384ba2e496c5184a87808d1980ba32c16c6482481c03918e4f20741e45c93c8762691780d230d1e43a94487724917611171812460a4c 10 1023 4 15 10 1023 23 8388607
def cc_52_71 : Nat → List (Nat × Nat) := unpackCursorV4 0xb42d0b42769c27090e409024090231849c5701c0701844d5304c1304c130394c2300c02882800800 0x480a489004891fe5223f8a247e8488fc0891f48e23e51a4411548810691e64822002243f9548f62711ea4d23d01c4790348f02891de1223b82246202087c2a90fc4b2068902f982c72f0411d6d723a9a847495c8e80b91ce1421eca24618205c62410f4112395264722448792a90344a21f4924610308e30511c40923691c460820 10 1023 4 15 10 1023 23 8388607
def cc_52_72 : Nat → List (Nat × Nat) := unpackCursorV4 0x9419409216196006006005a35625605605605605604a64a04a04624604604604033e1364360341340321019000000000 0x123e0f24749e49825e92f4b525c95a4a52949324e92549524891a48d2140fa3e82247b15056a21cab49113e92127b2404f20c49741792d7350b4bf215a4781f48e03248305a8700a4ea8129b102191a2892321224602244295481a24122893244d2240d1288862492240a24441248783890e0680b84a24181e48203005c4690284aa0789339a04a5f708d20c0f24109e48ba5e9164b522a95a44129486a4e90c49521691a42921417a3e83247b14c56a210ab48493e90827b20e4f208c9740f92d7330b4bec15a4141f48183228705a45c0a45f01289a021 12 4095 5 31 10 1023 23 8388607
def cc_52_73 : Nat → List (Nat × Nat) := unpackCursorV4 0xd4341aaaa0a0a717a5c26c5a1555505415048d024010040100400a6280a0208802008014c4101000 0x2e23493e6b9218d121252649ea44000ab800355000696000528000a4800348242d1a49d95c05c469214d120e92649ca44000ab800355000296000d28001a480014820789240a12081d2490388d20bd1e40fa3893729926c1324d420499944932091262112220aa40d12092d4992589120689444492492b0512540924a01c49383405c25123e0f24741802e23481425503c499cd8252fd046 10 1023 4 15 10 1023 23 8388607
def cc_52_74 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc7476885019e3296504917f4fc1e93c1672c8588b01588b015120a40074cd19913025c4a187d0e018428805 0x92a13400085c89005496235c96135492924486223896023400096c88f16400093c86113889313400093095f03895e03492823492712495835892623495c14495b04895a04405c23495845c92524484823895723400095c00195400193c00093800093400193092423495515c05c23492324483923895323400095c00195400093c00193800193400093091a12491923491812491723495115495005894f05405c23494d13c9163448ac24c94c24400096c88d16482913c82512c00092800092486112091523494a16c82812c91423400095c88c15491323405c23491223491123400085c88b05491034494825c94725486424c94624400096c88a16400092c86112888e12400092094502894402490f23490e12493e25890d234942144941048940044 11 2047 4 15 11 2047 24 16777215
def cc_52_75 : Nat → List (Nat × Nat) := unpackCursorV4 0xb035c665cc0927206404538831020240067ab1d5129150294ce49b1342644aa1502642684806306608408801 0x47ea348fc24930ad62611aa4c12589814a91f68d0002ae4c015897f2a80015425f82c4be85497b4680015300029a47ca349784680015300029247ca34001aa80015325d40c000c1497a6912f2d125dd244bb2448f84680015b2258b200055c001aa80015325d0a44b9944000a811ee8d0002b6000d68001ac8001580002a6000d448f64680015723d49247a2348f22480011722542a478a34000ad9128590002a64b814896f2880015025b8244b68449332492648d24c49249823496b2a92d41625a42a02e23496725925e9122ad1c4b3234000ad91245920d8a641a13c000a700014d2184984972349642d906a4f24b51a00055c8912a92588d01711a495a34 11 2047 4 15 10 1023 23 8388607
def cc_52_76 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0033e067c04f809b0936026c04d809b01281e4c0c90192012402440c8809101141e28045008903100579505540a0010081c08380050408040c08003 0x73915473904873934e05434d99c23999b23199904c9980445b203c9970345a602c99602405401c99304899104499103c99314c99205c99005453403c98f03451b02c98e0243f302c1e203c9ce34f9cd34b9cc3479c93439c724f9c624b9c32479bd2439bc23f9ba23b9b72379b62339b414f9b314b9b01479aa1439a913f9a713b9a41379a31339a212f9a112b9a012793512399f04f99e04b73804a99d04799a04699504399403f98d03b98c03798b03348502f98a02b0560270fd02328901f98901b2c001706e013b0245fafe45bafd457aef453aec35f000b5eaea35bae235aadd357ac9356ac0353000b52abb34f000b4eab834b001b4aab5347001b46ab2343000b42aa925faa725ba9f25aa9b257a91256a89253a8224fa7f24ba7c247a7a243a3323fa2c23e82123da7115fa6f15ba6515aa60157a53156a4a153a4314fa4014ba3d147a3b143a3a13fa3413e83013da3a12fa3412ea3312ba2c12993412391b1229021218b71207d505f7bc05b73705a6920576050565b805356a04f54d04b4c30474ab043a2b03fa1303e00183d9ff03c9fd03b1d70399fc0370018359f90339d70329d503198803048402f43902b3ab02736302328801f22f01b17d0171350139862340009349002449832340009249002448ff234000a440009448fe124 15 32767 7 127 11 2047 24 16777215
def cc_52_77 : Nat → List (Nat × Nat) := unpackCursorV4 0xf8ceb3b0a9a8a89a98988a8888887a78787878784e33302928281a1818180a01 0x1384932705224e01289bf24937c0a0164124dda480018700030d26eda64dc94c9b828020e1226d4224d925c9b14a135e5326b8a24d693c9ac269356060b0c0a4d41480018700030d26a1264d324c9a54810384800061e029844 8 255 3 7 10 1023 23 8388607
def cc_52_78 : Nat → List (Nat × Nat) := unpackCursorV4 0xb015802b83542a02ce0a682cda6018e887003801c00e0070038010307043801c00e0040c20008204002001000020000000000000 0x1c9e40e12c8bc0213b84f22ec10000e5861e4a13ba92276d2045d01000747903a0422e4904fbb5e9f66b53e4d5a7bda94f634e9eb6953d2d1a7a1a14f325a9e44ad3bc8fa6851ecf115a9e02ad3be4fa6889ecef92e9de25323848a40c90c5c12073c0b53b415a7641f4ec03d0018780011501a82839d8487d62bcf7e569a4cab2dd15256b29ca9e529310a325614248527c7e44e8eb09b07e93228925c3c24a85f8930371220008bcf7a16a7582b00045200089c0031280062300044200187c0760e81d01b000c3200185c01e0a860413000c2201103c3b0076751244e9a449d22913a2512740244e784499c0a933615272c1c4e50340da091390112714ae4e2150 13 8191 6 63 10 1023 23 8388607
def cc_52_79 : Nat → List (Nat × Nat) := unpackCursorV4 0xec747b5ed0b06759c25288e2088220755b26c13848520390e0380b3284a020880188601084008802 0x9fb0691908c27f8a60ec1400018883a20d0fb0124d001c011698300930eb8a64631209d90980030f27e8184fd83c8c54613b0530760a44fd1440018991884827e0224ee8540018580a80827d5ae4fa3509b24b938a5727cc2e4619209dc0893e29327c1224d62348c226137e49276c2a02a02861e0491824827b9ae4f6b548c02400030d2699264dc94c9ea09917e4c279d1e4511209ac4a13ca54278c9e4511209bf4a13c254001c9e40e12c 10 1023 4 15 10 1023 23 8388607
def cc_52_80 : Nat → List (Nat × Nat) := unpackCursorV4 0xc42e107081840bc1dd06e81740b41d80ab04f1a7413a01c04e007003801c00e006433201804c006003001800c005432a0150002a 0xa896164d28510248a1f48119a04228c08501a50a1c48143614228c08505a50a1848142e1400061e40e81c00187903a0728a9af514b5aa276ad44ad4a889a7000f4a001e8d442d098752d50f2569a047d3b08f41491e50e95aa1a2ad4284fa8009ed0c85aa160ad42a0fa8041ed0a81ea1403323c04a41408c65010001e9c003d3400724508a44a0d2980035100069e137134a0c03141605000724504a44a050980031100061e236834a04059406090007a7800f4b001e8e003d0c00727800e4b001c9400391e84923000e43001c7e0038ec0071b800e33a1029f41e52e838a3d05143001a7e0034ec0069b800d33001a5e0034ac00693800d23a0809f40e12e81823d0104300187e0030ec0061b800c3300185e0030ac00613800c23a0103f40006e7640bc9b013 13 8191 6 63 10 1023 23 8388607
def cc_52_81 : Nat → List (Nat × Nat) := unpackCursorV4 0xc42aebae0a649a69629419029008c26d06065c25a15815425405023102652411e31e0183180069060060003000000000 0x5c24134a0c0003ae000f58001ea8001d40007a4000740a3f4b947c94242c90000c3c9a40612148c28f0a6000c4c9a308104cd320ad1e51813882f2614021326882051b25481a2512665700029e44492c81a2b146c5228e52d51c256a3047d02a8f68dcad51a95605f27c0c04f40029e41012e82f25b0364b1d142d304056a1507d3be0ca0552651823c81f4610404b2800264d0840a2e4a90344a2468ae40f124000a7910c4b2068ac517148a324b546295a8c11f41323da2f2b545a55817c9f0cd93d000a790564ba07c96c0d92c7440b4c0c15a8501f4ef03205569919c4827f824000c449d80813e6912881aa02a138001a60003d728a1a84fc25ca1f6a9438952898a6000d44001a78b264d280c9250c054a0b029448d7288daa4f5234 12 4095 5 31 10 1023 23 8388607
def cc_52_82 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc3dc0da1d81d80d61d60d60c68c22ba487a8037a37436e36836616035a344b4213e23e038338032316e122120085004 0x889120a0b03c9bf030a1803c88935c96713c81a14a818146a5812ea5712d74704a60d046a1702e9e1022000a5081a15081845000095000094060b034a5f45ea4d45d000a5ea37259000a52a5e251000a50000a4ea5d249000a42a5c241000a3e000a32a5b15ea37159a5a152a59151a56150a5514aa54146a3112e82812d74604a60a046a1602e9e0022914120a0503c9af03091312000183c9ae030000a3000183c9ab03081a120a0403c9ad030886120a0303c9ac03081a12091212046d03c9ab03091112000183c2c3030910230a5215ca51154a5014ca4f13ca4e134a4d12ca0204c9aa040a4c018a4b01405c120000a4005c14090f120a4703c001830001a38a4523090e010001b58000b50000b4c001b48001b44000b40a49248a48244a4215890d120a46048a4404400183c9a903000183c9a8030a4225c90c230a4114c00184c9a7040001a48000a3805c1389a6020 12 4095 5 31 11 2047 24 16777215
def cc_52_83 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc4d82c2bc20ba4ba0b62b41b02b00aa3aa0a4388e8617687417026c26826616225c35c05822f52642411e31a200d000 0x324000e3805c291372080170904dc030000eb8003d60007aa000750001e90001d029f8ae53e9509242400030f26dc1853da4c9232600031326d820000c2c1070400b84800032802e1509192414ea0f041c18000e48a734812300429e5b4000760000eb94f0d62991aa000750a774b14ec9529b0aa48b920a740b14e41528201e4da030000c694be9928c91c48b230a7029945e4e22989850384c9b30810344800032840d150000ca1112542068944f1830000c680014f206896517154000a790344b2214aa53393c000ebc001d48003a7000742a6e4b54da95a8c91f414a3da6c2ad4be5569ac9f53513da6925d4d04a62a0915331218a1240e901698402b50c83e9e2064003d70003a8000c5c06a0a00019700032402e1489b20400b84826c41800076c8346d14c8d90003b0531b58000ea14c49b29853052f958a3125122a4828181e4d8030 12 4095 5 31 10 1023 23 8388607
def cc_52_84 : Nat → List (Nat × Nat) := unpackCursorV4 0xe61e03dc2c2dc20c20c01be1be0bc1bc0bc0ac879a7236c36636415e35835233cb3a13623603033002a30ee0a20a0005 0xa5c000a5805c1589c502005c1209c4030000b6c825368a64364000b60a9e358000b50a9a258a9d16ca9c160a3812c92e120a0e03c9c3030a1c03c88645c94d13c81a14a818146a9412ea9312d74a04a613046a1b02e9e5022a9a45ea8d45d000a5ea2f259000a52a4e251000a50000a4ea99249000a42a98241000a3e000a32a9715ea2f159a96152a95151a92150a6d14aa54146a3812e83512d74904a612046a1a02e9e402292d120a0d03c9c203092c12000183c9c103000092000182c9be02081a12081a120a0c03c9c003092b12026e03c9be03000193c05913092a020a9025ca8f254a8e24ca8d23c929130a8c128a5e124a0a04c9bd040a8b028a8a02405c120000a3005c130928120a8603c001830001a38a84230927010001b58000b50000b4c001b48001b44000b40a81258a88148a87144926120a85048a8304400183c9bc03000183c9bb030a8135ca8024c92513000184c9ba040 12 4095 5 31 11 2047 24 16777215
def cc_52_85 : Nat → List (Nat × Nat) := unpackCursorV4 0xec3e63e03c8cc61c03b46ae3a8394a9409218668608228017c27c076376070354e5214283e23a23813232e22e02a2015 0x8df120a2303c9ed0308dd12000183c007030001a380072308dc010abf46cabe464ab9358000b50001b44a48244a871448db120abd048abc044a2203c9ec0308da130aba45cab42448d9130ab945c001c54000a4c8d813000184c9eb040007248001a408d60108d512000183c007030000b5c001b48ab3340a3f25ca7e15c8d4120ab705cab605000183c9e9030ab424c000c5cab3454001a4c8d3130a2104c9e804000183c0da03005c120000a4005c140932120aad03c0da030001a48aab240931010ab1368000b60000b5cab0358a64354000b50aa6254aaf158aae154930120aac058aaa054a1003c9c7030000924a9a364aa824ca3913c92f130a3712c8a8120a0f04c9c6040000a5088615081a1289e7030000924a3615400093c81a12c00093c81a12c888154aa113c000b5e000b52000b4e000b42aa6256a9a255aa523eaa423da6e15aa55156a3913e83613daa312eaa2129aa01228a61218a112074b05a616056a1d03e9e6032 12 4095 5 31 11 2047 24 16777215
def cc_52_86 : Nat → List (Nat × Nat) := unpackCursorV4 0xc83b0cac2ac0a069a39a09439409408e38e08e08838808808808807e57e07a24b84a04a04624033a33623032a30b0005 0x8e712000183c007030ae146cae0460000b6cadc358ac6350a6226ca9d16c8e6120adf06cade060a2703c9f2030adb45c000a5cadb45c000b5cad825cad515c00185cad0050001b5cad205cacf050000b5cad825cace050000c5cad525cacd05006a45c001a5cad2250ad035cacf350ace25cacd15c00185c05404a053046adc45eac345dada35e001b5d001b5c000b59001b55ad9352000b51000b50ad725ead625dad415ead315dad105e00185d00185c1dc059001855acc052acb051aca05074c04a618046ac845cac725c8e5120a2603c9f10308e412000183c9f003000182c0540208e312059303c05403000193c61e1308e2020000c6cac6464a98364ac525cac4254ac324ca8d23ca4e234a5c1648e1130a4d128a5e124a2504c9ef040ac2028ac1024aba348000b408e0120a2403c9ee030 12 4095 5 31 11 2047 24 16777215
def cc_52_87 : Nat → List (Nat × Nat) := unpackCursorV4 0xf89e2bde2de0d83d61d60d22d01d00cc2cc0c63c41be3a0f9a394380a7e162e6206205e25c158256152217e0c5063003 0xb5c001b54000b4cb01348aff344000b408f812000183c9cd030000b6c001b68001b64000b60ae6358000b50000b4c001b448f712000183c9cc03000182c9cb020000b4000183cafb0308f6120000a30af81308f6120000a30af51308f4120af303c9cb0308f3020001a38af12308f2010001b58000b50000b4cafc348afa344000b40af9248af7244af6148af41448f1120af2048af004400183c9c90308ef12000183c007030001a480072408ee010aeb368000b60a64354a76254aae1548ed120aee058aed054a2a03c9f7030ac7254aeb46cadc464a99364000a4ca2f238a8d230a5d1648ec130a3712ca4d120a2904c9f604061d02c73c020ae9354ae8154000a5ca2015405412c05401c9dd05400182cae745dae6455ab135da9e355a64256adc255000a4e001a4a001a46000a42000a3e82523aab0236000a32a7915da6315583412d000929a7812500092174d05a619056ae502e00182d00182cae4029001825ae30227bd021738020adb358ac83508eb12000183c9f50308ea120a2803c9f4030007258001a508e8010 12 4095 5 31 11 2047 24 16777215
def cc_52_88 : Nat → List (Nat × Nat) := unpackCursorV4 0xf00fa27ee8bdd00b805621ec405782ac07540a40d46838d0118061c29d4d350a6a00c0296832d004c1c8c191801c0e320c6400b03052206080c00003 0xa5cb24254b23144b2213c00192cb20018b1f014000b5eac335aa64356000b52000b4e001b4a001b46000b42a8d25aaa625682323e19b23da4d15aa6c15683113e06013d83112e82312982012282b12181b12059205a6230569d903e00183d00183c0110390018359a003205503105203083223d82223a82023682b23581b23400095e86115a8a015600095200094e00194a00194600094206013e83213d19b12e82212d59005a62205600181d01c01900181507d011b18018001814b1b15cb1a1542741443b113c03b12cb17028001824b18144b12014b1712c0701200018240008547510487c315a69715655214a4c81463e613a3b013628b12e07e12200085e7c205ab1505600085200084e00184a00184600084200183e01103a01003600183202002e00182a00182607d02203b01e07001d07112c00181cb11010b1201c070128b1112405d0443fd03c00182cb9945fb9445bb93457b8c453b8835fb8735bb85357b7f353b7b34fb7934bb77347b76343b7325fb7125bb6d25ab6c257b67256b61253b5e24fb5b24bb5a247b58243b5723fb5223eb4f23da33237a2c23582a233812232b4a15f00095eb4615bb4015ab3e157b36156b2c153000952b2b14f00094eb2714b00194ab26147001946b1e143000942a33137b1d136a2c13582a12fb1c12e81212d7df05f7c005b74e05a6960576210565bb05357404f55004b4c70474ad04348603f43a03b3af03736503328a02f23002b182027137023b1901f00181db1601bb14019b13017001815b1001306f011000a3090113000092000182c9d0020000c50001b4c90012000184cb0d0408ff12000183c9d4030ae9258000a40001a38000a30b0a14000182c9d30208ff12000183c9d2030ae8258000a40001a38000a30b0714000182c9d10208fd12000183c9d0030001a48b042408fc010ae7368000b60000b5cb0e358b0c354000b50001b48000b40b0b258b09254b08158b061548fb120b05058b0305400183c9ce030000a4c8fa1308f912000183cb00030 15 32767 7 127 11 2047 24 16777215
def cc_52_89 : Nat → List (Nat × Nat) := unpackCursorV4 0x8678418408217e27c17c07c049a4804424404404404023e13e03e02c92632412021e11450e30e00a2081042040002000 0x819268828264b3f25800096cb3d158b34150a2d13400095c000c50a2e23400095cb31134b3d45e82545d001b5d000b59001b55000b51ad625d000a59a64255000a51b3c24db3b24500095d86115900095589d151b3a149b39141b3812da2d12500185d7c2059001855b3705175204a624046b3515cb31134b3115400093c000924000a6cb34264b3315cb32154b30144b2f13c82512cb2e018b2d014b2a158000950001944b2514400194400093c000924b2a25c001a54b29144b2813c00092c00095c001948b24140b2514cb2101800093c000a4c00092400094cb21144 12 4095 5 31 11 2047 24 16777215
def cc_52_90 : Nat → List (Nat × Nat) := unpackCursorV4 0xb44b40b40a29a01a009088a38818808618416eb6c16a154b5405405405404484214013c23062e12a22a0262260032001 0x2d752c49d944b600916be112d75ae00065c001ca96b8532ca4a200052c001a50001490006904a115c000cb8003952d64a6591944001a580014a000692000520a304890269024dc9a4b392481425903c492d592d5aaa5682247d0268f60c49b518135b5424d6a6496480923aa85a6290ad03c4920509651823682346b68a56ace0ab5a8936b5026b20e4d20c89740992d7540b4c5015ad39345a6a588284a96925a0002b0412154b4c0b1696152cd4aa00053c886468001492d253659ea64a2f489690512d1c9e00052c94d2680014f2d0c965a1a34000a4968a8f68bd1ac12156b3d2aa001538006a5000d46000a855604dad109ac4712eb4225aea61698942b000c1db410320030541dc08d17234 12 4095 5 31 10 1023 23 8388607
def cc_52_91 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe0ba2ba0a4ba40a02a009088e18e08e086484170a6e16c16c04353c33c03823803611ae1a01a01a01a01a000d000000 0x94c001944b7a358b22248b7e24400095c00195400094c001948001944000940b7d048b7c044b7a45ca7b134b7825cb2825000095c00195800195400095000094c001944a8013482825494a154b75058b740548a7134b6b364a32344000a6cb3a264b7214cb4814400092c8611280009248251208a9124a67234000a5eb4e25db3f255000a52000a4e000a42a4d236a32235828156b6b155b7013eb6f13db6e13581913200092d81912ab4d12600092500092475705a62b056b6b258a3123495116c88913400092491a124b6b45e82945db56259b6a251b6915eb6815d00094e00094200093e000932a6c126a3112575604a62a046000a6cb39264b6615cb65154b6414cb3014482913c82512c00092889d124000920b63018b62014 12 4095 5 31 11 2047 24 16777215
def cc_52_92 : Nat → List (Nat × Nat) := unpackCursorV4 0x8610c209410820de9b83616a2d416c2764c2981302604c0980f41e03c0780a51042001e4380700e01c038007 0x1920002a25d0b58ba06a973e962e792a00055cb9d2b1738550002a85cd858b9a0a80014f0002a65cc348b97688001570006aa00054cb9629172a510002a000056c001ad0003590002b000054c001a88001492e49245c8a44000a99720522e3ca2000540b8e09171a112cbd2c5c5a54000ad9678590002ae412958ad62a8001542e282c5c4854b564790328c2a34a2547134b864d968e980002b6412968a642c8001580002ae59d954aa6269708d72e0daa5a6a38b824695504d2e041c5c0034 11 2047 4 15 10 1023 23 8388607
def cc_52_93 : Nat → List (Nat × Nat) := unpackCursorV4 0xa401480290052009d0f360a6c04c8299011c2e38046028c0116060c4410182010009e43bc807704e80dc812c1a5506aa01500a785029a04000408001 0xbc015cbbf154bbe14cbbd144a70134bbc018bbb014000b4c000a34000a4c001a44bb9348bb8344000a5c001a54000a4c001a48001a44000a40bb4158bb7048bb6044bb425ca3c134000a34bb235cbb1350000a5c001a58001a54000a50000a4c001a44a41134bab028001824bae25cbad25418724c00f23c475124baa038001834bab244ba5024baa13c1bc13000183400085475b0487c715a69d15655514a4ce14648813e2d21321c812a18512600085e7c605aba805600085200084e00184a00184600084202403e00183a00183607d03200182e01102a18602600182200f01e1bc01d08223c00182cba4020ba502c1bc138ba41341ed04c00183c2c6024c1f45fc1a45bc19457c12453c0f35fc0d35bc0935ac08357c03356bfd353bfa34fbf734bbf6347bf4343bf025f000a5ebed25bbe825abe6257be1256bd8253000a52bd724f000a4ebd424b001a4abd3247001a46bcc243000a4283723fb1c23e82c23dbc615fbc515bbc1157bba153bb514fbb314bbb0147baf143b5713bb5213ab4f139a3a137a3413683713382c131a3a127a34126b1d1257e405f7c405b75805a69c05762f0565bd05357904f55304b4cd0474ae04348703f43b03b3b3037367033bac02f00182dba902bba7029ba6027001825ba30231bb02128c01f23101b18401713801300094c000924 15 32767 7 127 11 2047 24 16777215
def cc_52_94 : Nat → List (Nat × Nat) := unpackCursorV4 0x801002003e27c0f81acb23622bc952a734e094920a40444880db9a1340680d01a0214310600a212202400000 0xbdc254000928000b6cbdf364bde25cbdd254bcb24c83423cbdb124bda028bd9024bd6258000a50001a44bd2244001a44000928bd635c001b54bb124c000a3cbd5124000a5c001a48bd1240bd224cbcf028000928000a4cbcf244000b5cbd1354bb924c001a3cbd0124bce028bcd024000a34bcb358bca354000a6cbc9264000a5c834258ad3254000a50bc8058bc7054a4d234b4514882e140a50134000a34889134000c50bc436cbc3360000a6c834268a64264000a60000a5cbc2254a6c124 11 2047 4 15 11 2047 24 16777215
def cc_52_95 : Nat → List (Nat × Nat) := unpackCursorV4 0xe20c8dc80c80c04c00c00ae9ac1ac09c89c09c09c08c88a18817c67827807427405124e14073e13a238138005a040002 0xb6cbe3364c0225cc0125483624c83423c000a3889f234000a30c00128bdb124bff028bfe024bf9358955244bfc048bfb044bf945c000b5c001b54000a3c001a38000a34001a30bf8128bd512495c25c000b5c001b54001a3c000a38001a34000a30bf5128bd0124bf3368bbe358835354bef268000a60833254bf2058bf1054be0254000928bef36cbe5364bc324c000a3ca37134bee124000a34beb134beb13c00092c833256be5255000a4e001a4a001a46000a4289323ebec23db5613aa37136bea126a7812575d05a63305600182dbe90290018251c3021a3613482e368835364be7358000a6cbe5258bdf250a35124000a5c000a5ca36134bdc124be545e83445d001b5d000b59001b55000b51000a5d861259000a5589f251be4249be3241ad315d000959a64155000951bc914dbc2145b5512aa3512600185d7c6059001855be205175c04a632046be025cbdc124 12 4095 5 31 11 2047 24 16777215
def cc_52_96 : Nat → List (Nat × Nat) := unpackCursorV4 0xa41a40a40a219288668418408408408408407487407406c46a156a5415215202952232202202011c200e000000000000 0xa4c00093c000a5c001a54000a4cc1e248c1d244000a40c1c148c1b144000a6c001a68001a64000a60000a4c001a44000a34c18348c17344000a4cc16248c15244000a40c14048c13044835354964254c11058c100548a9124c07464000b6cbe4364000a3c861238000a34834230a39144c0e128bee124aa11348a7134000b5ebf335dbe7355000b52000b4e000b42835256c07255000a3d82e23abbe236000a35000a34a39136a8d135c0c12ac0b129c0a12682e12175f05a637056c0735896b26ca38134933124886234000934c0745e83645dc0625ec0525d000a4e000a42000a3e000a32b45159c04151a38126aa612575e04a636046 12 4095 5 31 11 2047 24 16777215
def cc_52_97 : Nat → List (Nat × Nat) := unpackCursorV4 0xab00ab00aa819b9e9b019b009b009b008d1c8b048a8186095fcd5d84580b58004a1c4a003b1e3b003a812d9a074d06810680068005820580050105000500000a 0xa5cc4045a001c56000b5ec3f35ac3e356000b52000b4e001b4a001b46000b42c3d25ac3c256001a4a001a46001a36001a3500093d19a13900093519b131bb212da3f12576405a00185600183d001839001835001831001829001821000a34c3a35ac39356001b4a001b46000a5ec3825ac37256000a52000a4e001a4a001a46000a42001a3e001a3dbb113da3e13500092d19b12900092519a12176305a00185600183900183100182d001829001825001821000a5c00095c001948000940000b5c000c6c000c68000c64000c60c34458000c50001b6c000b6000094c000c5f000c5e001c5bc4945a001c57001c56000c53000c52000b5f000b5bc4735a000b57001b56000b53001b4f001b4e001b4d000a5fc4525bc41257000a53001a4fc3b24d001a4b001a49001a47001a45001a43c36241000a3f001a3b001a37000a3300095fc3515bc3315700095300094f00094e00094d00093f00093e00193b001939000933000932c30131bb012fb5a12ba3d12793a12300085f00185b76005a00185700185600085300184f00184d00184b00184900184700184500184300184100083f00183b00183700083300182f00182b00182700182300181f00181b00181700181300093e00093200084a000846000a4e000a4d00095a00095600194e00094dc3114c00192e00092d00085a000856000b5a000b56000b4e000b42000a5e000a5a000a56000a52000a4e000a4a000a46000a42000a3e000a3db5913983a13106012d00192905f12500192100085a00085644003936d03100182dc2f02900182536a021000b5e000b5a000b56000b52000b4e000b4a000b46000b42000a5a000a56000a4e000a42000a3e000a3d00095a00095606013d00193905f135001931b2312993912100085a00085600183d43e039001835c2d03143f02936c02100083000095a00095600094e00094200193e36b13200192e09512200085e00085a00085600085200084e00084a000846000842c2b03e43e03ac2a03636a03200182e00182a00182600182200081e00081d000c5f000c5b000c57000c53000b5f000b5b000b57000b53000b4f000b4b000b47000b43000a5f000a5b000a5a000a57000a56000a53000a4f000a4d000a4b000a4a000a47000a46c30245baf23fb5823ba3b23793823300095f00095e00095b00095a00095700095600095300095200094f00094e00094d00093fc2e13e00093b00093a000937c2c13600093300093200092f00192e00092d00085f00085b00085a00085700085600085300084f00084b00084700084300183f43c03b00183736803300182f23202b00182713a02300081f00081d00081bc29019000817001815000813000811000a34000a4400094800094cc27358c26354000a5cc25258c24254000a50c23158c22154c21058c20054 16 65535 7 127 11 2047 24 16777215
def cc_52_98 : Nat → List (Nat × Nat) := unpackCursorV4 0xf705aa8b500ea00d401a802e0e5b02b6016412c805900af075c06b8055048a407d30f011e003a044068781080e100014182800481090002200400001 0xa4c00095c001c5e000c5d000b5d000b59000b55000b51000b4d000b45c6225dc5a259c55255c60251000a4dc5f24500095d000959000955000951c5e14900094100093e00093d00093c00193500093200185d00185900185500185100084d00084a000846001845001844000a34c5c35ac5b356001b4a001b46000a5ec5a25ac59256000a52000a4e001a4a001a46000a42001a3e001a3db5c13984913106012d00092905f12500092176b05a00185600183d00183500182d00182900182500182100182c769020001b5c00095000185cc56050001b5c000a50c5315000183c76904ac5004600182d001825000b5ec5735ac55356000b52000b4e001b4a001b46000b42c5425ac52256001a4a001a46001a3e001a3d06013d00093905f135000931b2912993d12176805a00185600183e00183d00183c001839001835c51032001831c4f03000182d001825000c5f000c5b000c57000c53000b5fc6b35bc67357000b53000b4f001b4b001b47000b43000a5fc6625bc65257000a53000a4f000a4ec6424dc6324c001a47001a45000a43000a42bb323fb5b23ba4023793c23300095f00095e00195b00195a001957c5d15600095300095200194700194600194500193fc5813e00193b00193a001937c4e13600193300193200092f00092e00092d00085f00185b76505a00185700185600085300084f00184b00184700084300183f00183b00183700183300182f00182b00182700182300181f00181d00181b001819001817001815001813001811000a4c00092800183cc4b030000c5d000c55000b56001b55000b4e000b4a000b46000b42c3f23dc4c239c4a235c3823100095dc3415500094e00094200093d00093900093500093100085a00085600183d001839001835001831000a4c00094c000c5e000c52000b56000b55001b4e000b4dc4024d001a4500094e00094dc4813900093100085a000856c3d35cc3a350c4625c001a58001a54c38250000b58001c6cc3f468001c64c44460c3c24cc39240c4316cc42160000934 15 32767 7 127 11 2047 24 16777215
def cc_52_99 : Nat → List (Nat × Nat) := unpackCursorV4 0xc180b49ab480a59ea501a40293229300930092819201920091818e07792a642a3a543a00390235873501338333802d0d280a26831a1903ad0380038001050002 0xb5e000b52000b4e000b42000a5e000a5a000a56000a52000a4e000a4a000a46000a42000a3e000a3dbb913da4913500192d19b12900192519a12100085a00085600182dc7e029001825370021000c5e000c5a000c56000c52000b5a000b56000b4d000b49000b45000b41000a5e000a52000a4e000a4d000a3e000a3200095a00095600194d19b14900194519a141bb812da4812500085a00085600184d443049001845c7c04100082800083037302000095e00095a00095600095200094e00094a00094600094200193e44413a00193637213200192e1f212a00192609712200085e00085a00085600085200084e00084a000846000842c7a03e44303ac7903637003200182e00182a00182600182200081e00081dc74020c73044c73024c7413400085cc7205400084c0018442df02c001824000b4f000b4b000b47000b43000a4f000a4b000a47000a43000a3f000a3b000a37000a3300094f00094b00094700094300093f00093b000937000933bb712fb6012ba4612794112300084f00084b00084a00084700084600084300083f00083b000837000833c7702fc7602bc75027c7102300181f00181b500017097013000b4f000b4b000b47000b43000a4f000a4b000a4a000a47000a46000a43000a3f000a3b000a37000a3300094f00094b00094700094300093f00093b00093700093300192f00192b00192700192300084f00084b00084700084300083f00083b00083700083300182f00182b001827001823bb601fb5f01ba44017940013000c5f000c5b000c5a000c57000c56000c53000b5f000b5e000b5b000b5a000b57000b56000b53000b52000b4f000b4e000b4d000a5f000a5b000a57000a53000a4f000a4b000a47000a43000a3f000a3d000a3bc7d239000a37c7b235000a33000a3100095f00095b00095a00095700095600095300094b00094ac64149c63148000947000946000943000941000937000936001935bb512fb5e12ba4312793f12300085f00085b00085a00085700085600085300084f00084b00084700084300083f00083d00083b00083ac78039c70038000837000836001835c6f03400083300083100182f44102b00182736e02300181f23301b00181713b01300182cc6d020000a5cc5c14cc54144c5a13c001938c6c134001930000b50c5323400094c000924001c6c000c60c6a26cc69260000a4cc6816c001968c5516400196000095cc5f154c5b13cc52134000b5c000a6cc5e264000a3c00095c00195400092c000928000924000920000a4c00096c00092c000a5e000a5a000a56000a52000a46001a45bb423eb5d23aa4223693e23200095a000956000946001945c3114400092e00092d00085a00085600084a00084600182d001829001825001821000b4f000b4b000b47000b43000a4f000a4b000a47000a43000a3f000a3b000a37000a3300094f00094b00094a00094700094600094300093700093600193500192f00192b00192700192300084f00084b00084a00084700084600084300083f00083b00083a00083700083600083300182f00182b00182700182300181f00181b001817001813001a54000a4c000924c61028001824001c5000093c 16 65535 7 127 11 2047 24 16777215
def cc_52_100 : Nat → List (Nat × Nat) := unpackCursorV4 0xc901b724b700b602b600b600b600b600a12aa0818da68d018c818c808c808c808b828b8075ac7501681a6781670156225600560056005600558140aa2baa0057 0x83c000b5e000b5a000b56000b52000b4e000b4a000b46000b42000a5e000a5a000a56000a52000a4e000a4a000a46000a42000a3e000a3dbbe13db64139a4f13586413106012d89d12905f12586112100085a00085648d03d44a0393c603537903100182dc9e02900182537602181a234865154000b4f000b4b000b47000b43000a4f000a4b000a47000a43000a3f000a3b000a37000a3300094f00094b00094700094300093f00093b000937000933bbe12fc9c12ba4f127c9b12300084f00084b00084a00084700084600084300083f00083b000837000833c9a02fc9902bc98027c9702329001f23601b18d01713e013000834000b5e000b5a000b56000b52000b4e000b4a000b46000b42000a5e000a5a000a56000a52000a4e000a4a000a46000a42000a3e000a3d00095a00095606013d82513905f13588e131bbd12db30129a4e12594612100085a00085600183d447039001835c9503148c02d4490293c5025378021b311548862343be13cc8f130000b4f000b4b000b47000b43000a4f000a4b000a47000a43000a3f000a3b000a37000a3300094f00094b00094a00094700094600094300093f00093b000937000933bbd12fc9312ba4e127c9212300084f00084b00084a00084700084600084300083f00083b000837000833c9102fc9002bc8e027c8d02328f01f23501b18c01713d01300095c000a5e000a5dc8b255000a52000a4e000a4282923aa4d236000956c8b15500094e00094a00094600094289f13e82513aab013686113200092e00092d00085a00085600181d0d501900181509a01100082800083000095e00095a00095600095200094e00094a00094600094248a13e44813a3c413637713228e12e21912a18a12609b12200085e00085a00085600085200084e00084a000846000842c8903e44703ac880363760320d702e00182a00182609a02200081e00081d09c054000b4f000b4b000b47000b43000a4f000a4b000a47000a43000a3f000a3b000a37000a3300094f00094b00094700094300093f00093b000937000933bbc12fb6312ba4c12794512300084f00084b00084a00084700084600084300083f00083b000837000833c8602fc8502bc84027c8302379a01f21901b18a017c82013000b4f000b4b000b47000b43000a4f000a4b000a47000a43000a3f000a3b000a37000a3300094f00094b00094700094300093f00093b000937000933bbb12fb6212ba4b12794412300084f00084b00084a00084700084600084300083f00083b00083700083300182f00182b00182700182300181f00181b001817001813000c5f000c5b000c57000c53000b5f000b5b000b57000b53000b4f000b4b000b47000b43000a5f000a5d000a5b000a5a000a57000a56ca1255000a4f000a4b000a47000a43bba23fb6123ba4a23794323300095f00095e00095d00094f00094e00094dca014c00094b00094a000947000946000945c9f14400094300094200093fc9d13e00093dc9613c00093b00093a000937c94136000935c8c13400093300093200092fc8a12e00092d00085f00085b00085a00085700085600085300084f00084b00084700084348903f44503b3c303737403328d02f23402b18902713c02300081f00081d00081b00081ac87019c81018000817000816001815c80014000813000811 16 65535 7 127 11 2047 24 16777215
def cc_52_101 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a03838d8301830082818280820182007e087b06758b740373817105700270006f026a896a806a806a8069036783678067015a1a32cf328032802b0f152c002a 0x1b5ccbf250000950001c6c000c60cc636ccc5360000b4ccc426c001a68cc2264001a60000a5ccc1254cc0128cbe124000a34000b48000b5c001c6ccbc468001c64cbb460cba26ccb9260cb814ccb7140000a6c000a5c000a5000092c76d05863a054000a5e000a5d000a4e000a42b6b23aa5f23600095e00095d00095c00092e00092d0c056ccb2068001864caa054cb216c20d16000186420505478f02400185ccac05000185ccab05001556c19246ccb036c000b60caf26ccae2606a516c00185cca9050cac35ccab250caa05c20d168ca916400186c06a03079715a6a315655814a4e214649013e37e13221512a19112600085e09a05a0dc05600085200084e00184a001846000842ca703e44d03aca603637c03200182e00082a00082600182201501e20d01dcb545fcb445ec8a45dce335f001b5d000b5b000b59ce2357001b55000b53000b51000b4f000b4b000b47000b43ce125fcdf25dcdd25bbe8259cd9257ac9255cd4253cd1251000a4fccc24bcc7247000a43000a3fcbd23bcb6237000a3300095f00095e00095d00094f00094ecb514bcb4149000943000942ca114100093f00093ec6513bc33137000933000932bc112fb6c12bb6712aa60127a53126949123cb305f00185dcb105b20c059cad057001855ca8053ca505100084f7c804b76c04a6a204763904600084300083f55603b4e103700083348f02f44c02b3c902737b02329301f23801b190017140013000a5e000a5dca315e00095dca215c00094d00094500093d000935c8b12e00092d29202d18f02500081a000816000b4f000b4b000b47000b43000a4f000a4b000a47000a43000a3f000a3b000a37000a3300094f00094b00094a00094700094600094300093f00093b000937000933bc012fb6612ba5212794812300084f00084b00084a00084700084600084300083f00083b00083700083348e02f44b02b3c802737a02329101f23701b18e01713f013000b4f000b4b000b47000b43000a4f000a4b000a47000a43000a3f000a3b000a37000a3300094f00094b00094700094300093f00093b000937000933bbf12fb6512ba5112794712300084f00084b00084a00084700084600084300083f00083b00083700083300182f00182b00182700182300181f00181b001817001813 16 65535 7 127 11 2047 24 16777215
def cc_52_102 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc0e116f857c0ba15426a01500a80510e58d28194028894009434a02308d126412e11604a0428a120860c3001800420008000000 0xcd7244cde36cbec360a64264bc2254ccd124ad825ccd8250ace25ccd625083456ca6346ccdc36c000b60ad725ccd5250cc916ccdb06ccda060cd835ccd725ccd6050bec368cd5364ad626ca5a134828128000924889234ccf35acca356cc534acb9346000a5e86125a8a0256000a52000a4e001a4a001a46000a4283423ebec23dbc313db6a13aa59136a61135a5613400092db6a12a19b129cd312600092500092419a12176e05a64005644f03937f03100182dcd202900182537c021000a34beb134000924beb250000950cd036cccf36082426c834268a64264861260a55134cce128ccd124000b5c00092463f044000c5800092463e04483456c825568a645648a0560ccb25ccca250cc916ccc8160a5412463d044000b40000a4c000a34cbf134001b5c000a5000185ccc3050001c50000a3c 13 8191 6 63 11 2047 24 16777215
def cc_52_103 : Nat → List (Nat × Nat) := unpackCursorV4 0xdd07ae1b5c06b80cf119e033416601cb039603241569cad01560aa80d2069f0b3c066c1cd809b010a5a081c1008102f814b679386220a3818700001c 0xb43234000934000924a68344cff24cb44244b3a164cfe13c86112c000a48a4d244b6e23889f14cb44138cf1130cfc04ccfb040000a50b431500da23c00183c05404a053046000b5eac335aa64356000b52000b4e001b4a001b46000b42cf925acf8256b4423e82523d06013d00093905f135000931b4812994c12177105a645056cf703e00183d00183c453039001835cf6032cf5031cf403081a234cf213c000924a6634489e24ccf124488d164cf013c82512c2821646a813c09a12cced028001824ce7014ced12c0d412000182478a15a6a715629512e0e912200085e01505a01305600085200084e00184a001846000842ceb03e45303acea03638303200082e00182a00182600082209a01e0d401d0d512c00181cce6010ce701c0d4128ce61240c50647a003c00182c000c5f000c5b000c57000c53000b5fd1835bd16357000b53000b4fd1034bd0b347000b43000a5f000a5ed0925dcb5257cb4255000a53000a52000a4f000a4ec6624bc35247000a43000a42bc523fb7123bb6d23aa6f237a6523694b233cb5157d08156cb415500094f00094ed0714b00194ad06147001946000943000942d0513fd0013ecfd13bb4013acfa137cf3136cef13389a13200092f00092e00092d00085f7c905b77005a6a605764405600085300084f55904b4e404700084349203f45103b3cb03738103329402f23902b193027142023cee01f00181dcec01bce9019ce8017001815ce50130d3011000c6c000b68001b6400094800094400093c000d6cc3446c001b5c000b5000096c89346ccde268ad726400094c828140a5b124000c5e82545a824456000c52001b4d000b49001b45000b41cd025accb256ad7246a64245cc623acba23600094d19a14900094519b141bc412da6212576f05a64105600184dce004900184544d041450029380021 15 32767 7 127 11 2047 24 16777215
def cc_52_104 : Nat → List (Nat × Nat) := unpackCursorV4 0x8d838d01782a632a3bcf3b80370937003289320132003200320031022d872d802d012d002d002a062a002589189a158612860f860f010f000f000f00009d0001 0xd1f13400085c30f0541f6054000b4f000b4b000b47000b43000a4f000a4b000a47000a43000a3f000a3b000a37000a3300094f00094b00094700094300093f00093b000937000933bc812fb7512ba7412795012300084f00084b00084a00084700084600084300083f00083b000837000833d2202fd2102bd20027d1e02329701fd1d01b78e0170ed013000b4f000b4b000b4a000b47000b46000b43000a4f000a4b000a47000a43000a3f000a3b000a37000a3300094f00094b00094700094300193f00193b00193700193300092f00092b00092700092300084f00084b00084700084300183f00183b00183700183300082f00082b000827000823bc701fb7401ba7201794f013000c5f000c5e000c5d000b5f000b5b000b57000b53000b4f000b4d000b4b000b49000b47000b45000b43000b41000a5f000a5b000a57000a53000a4f000a4d000a4bd28249000a47d26245000a43000a41000a3f000a3b000a37000a3300095b00095ad09159000957000956000953000951000947000946d0814500093f00093b000937000933bc612fb7312ba7112794e12300085f00085b00085a00085700085600085300084f00084d00084b00084ad23049d1c048000847000846001845d1b04400084300084100083f00083b00083700083349402f45402b3cd02738402329601f23a01b195017143013a6e244cf0238d19234d0414ccf914483413c825138ac3134861130d1726ccfe260a6d23483316c825168a64164861160d0313ccf813400092400182cd12020000c5cd15238d1423400193cd13138d11134001930000924d0f25cd0e250d0d15c001958001954d0c150000a56c8b255000956d0a155ca215400092e00092d00085a000856c8b45e000c5d000b5d000b59000b55000b51ad625d834259a6425589325100095e00095d00094ec8b14900094200094100093e00093282812aa6c12600185d0150590018550c005100084a000846000b5c000a5c001a54c5e16400093c00092c000a5c000a50000a4000095c001948000940b6f248000a38a4d234cff14889e140ab0134000a34d0435ad03356000a5e83425a833256000a52000a4e001a4a001a46000a4286123e89e23db7013ab72139a691368ac13106012dd0212a000929000928a6912605f12500092177305a64705600182dd01029001825383021cf2134 16 65535 7 127 11 2047 24 16777215
def cc_52_105 : Nat → List (Nat × Nat) := unpackCursorV4 0xd802d10ecf04ce81ca09ca00ca00bb1ebb00ad1c86cd84847f0b7f00711c7100621e62006181549a2e4d2e00211a2100131c1281118200a20080008000010000 0xb4c000a4c000c5e000c52000b56000b55001b4e000b4d000a4e000a4dd3e239000a31d3814d00194500085a000856000b5c000a5c001a48000a40000b5c000c6c000c68000c64000c60d3b458000c50001b6c000b60000a4c000c5ecbc45ad39456000c52d3835a001b56001b4d000b49001b45000b41000a4d19a249000a45060241d0f15acb815600194600194500193a001936b7812aa7e12677805a00185600184d001849001845001841001819001811d0e25acb7256001a4a001a46b2823aa7d23600095ed0c15ad3615600095200094e00194a00194600094206013e00093a00093619a13200192e00192d77705a00185600182900182100181d001819001815001811000c5f000c5e001c5bd3f45a001c57001c56000c53000c52000b5f000b5bd3d35a000b57001b56000b53001b4f001b4e001b4d000a5fd3c25bd3a257000a53000a4f000a4e000a4d000a3f000a3e001a3b001a39000a33000a32d3223100095fd0b15bcb615700095300194fd3714d00194b001949001947001945001943d3514100093f00193b001937000933bf612fb7712ba7c12795412300085f00185b77405a00185700185600085300184f00184d00184b00184900184700184500184300184100083f00183b00183700083300182f00182b00182700182300181f00181b001817001813000a3e000a3200084a000846000b4e000b4d000a5a000a56001a4e000a4dd3324c001a3e000a3d00085a000856000a5a000a56000a4e000a42bf523e83923200095e00095a00095600095200094e00094a00094600094200193e19b13a05f13600193200092e00092d00085a00085623f02914a02100181dd31019001815147011000b5a000b56000a5e000a5a000a56000a52000a4e000a4a000a46000a42001a3e19b23a05f236001a3200095a00095600094e000942bd013e95313200092e00092d00085a00085600182d23d029001825d2f02123e01914901100082000095a00095600094e00094200193e2e413200192e14812200085e00085a00085600085200084e00084a00084600084200183e00183a001836001832d2d02e23d02ad2c02614702200081e00081d000c5f000c5b000c57000c53000b5f000b5b000b5a000b57000b56000b53000b4f000b4d000b4b000b4a000b47000b46d32345000a5f000a5e000a5b000a5a000a57000a56000a53000a52000a4f000a4e000a4d000a3f001a3e000a3d00095f00095b00095700095300094f00094b000947000943bf413fb7613ba7a13795213300092f00092d00092bd30129000927d2e12500092300092100085f00085b00085a00085700085600085300084f00084b00084700084300183f45803b00183738903300082f00082d00082bd2b02900082700182500082300082100181f23b01b001817145013000b5e000b52000b4e000b42000a5e000a5a000a56000a52000a4e000a4a000a46000a42000a3e000a3dbcb13da7713583412d19b129a7812519a12100085a00085600182dd29029001825386021000c5d000c59000c55000c51000b5d000b59000b55000b51000a5e000a5d000a4e000a42000a3e000a32ad315d19b159a6415519a15100094a000946bca12da7612500185d456059001855d2705100084a00084600082800083038802000095e00095a00095600095200094e00094a00094600094249513e45713a3ce13638713229712e1f512a1961260ed12200085e00085a00085600085200084e00084a000846000842d2503e45603ad2403638603200182e01502a19702600182200081e00081dd1f020 16 65535 7 127 11 2047 24 16777215
def cc_52_106 : Nat → List (Nat × Nat) := unpackCursorV4 0xeda2ed80ed80ed01ec81ec80ec01e887d3aabeaa94d48f8a8e0381996b2d6a026a006a00678556a25680489c478247014700450435200f4c0e020e000d02001a 0x95e00095a00095600095200094e00094a00094600094200193e40013a0019362e613200192e24312a00192614f12200085e00085a00085600085200084e00084a00084600084200183e00183a001836001832d6002e24202ad5f02614d02200081e00081dd5a010d59044d59014d5a12400085cd5805400084c00184408f03c001834000b4f000b4b000b47000b43000a4f000a4b000a47000a43000a3f000a3b000a37000a3300094f00094b00094700094300093f00093b000937000933bfc12fb7d12ba8512795b12300084f00084b00084a00084700084600084300083f00083b00083700083300182f00182b5200272e6023d5d01fd5c01bd5b017d57013000b4f000b4b000b47000b43000a4f000a4b000a4a000a47000a46000a43000a3f000a3b000a37000a3300094f00094b00094700094300093f00093b00093700093300192f00192b00192700192300084f00084b00084700084300083f00083b00083700083300182f00182b001827001823bfb01fb7c01ba8301795a013000c5f000c5b000c5a000c57000c56000c53000b5f000b5e000b5b000b5a000b57000b56000b53000b52000b4f000b4e000b4d000a5f000a5b000a5a000a57000a56000a53000a4b000a4ad51249d50248000a47000a46000a43000a41000a37000a36001a3500095f00095b00095700095300094f00094b00094700094300093f00093d00093bd63139000937d61135000933000931bfa12fb7b12ba8212795912300085f00085b00085a00085700085600085300084f00084b00084700084300083f00083d00083b00083ad5e039d56038000837000836001835d5503400083300083100182f45902b00182738a02300181f24001b00181714b013000c5c000b6cd4f364000b4c000a5c001a54000a3c000a38000a34000a30000b4c000a6c000a3c000b5e000b5a000b56000b52000b46001b45000a5a000a56000a46001a45d33244000a3e000a3dbf913db7a139a8113595813100085a00085600084a00084600183d001839001835001831000b4f000b4b000b47000b43000a4f000a4b000a4a000a47000a46000a43000a37000a36001a3500094f00094b00094700094300093f00093b00093700093300192f00192b00192700192300084f00084b00084a00084700084600084300083f00083b00083a00083700083600083300182f00182b00182700182300181f00181b001817001813000b4c000a5c00195400094c000934d4d018001814001c5e000c5d000b5d000b59000b55000b51000b4d000b45000a5d000a59000a55000a51d4f249000a41000a3e000a3d000a3c001a35000a32d4e15dd13159cc2155d4c15100094dcc114500185d00185900185500185100084d00084a000846001845001844d1525acc0256001a4a001a46bf823e84823200095ed1315ad4a15600095200094e00194a00194600094200093e19b13a05f13600093200192e00192d77f05a00185600182d00182500181d00181900181500181100182c77d02000182c77d04ad4604600181d001815000a5ed4825acc2256000a52000a4e001a4a001a46000a42000a3e19b23a05f236000a32d1415acbe15600194a001946bd513e95713200192e00192d77c05a00185600182e00182d00182c001829001825d47022001821d4502000181d001815000c5f000c5b000c57000c53000b5fd5335bd52357000b53000b4f000b4ed5134dd5034c001b47001b45000b43000b42000a5f000a5e001a5b001a5a001a57d4b256000a53000a52001a47001a46001a45000a3f000a3e000a3d00095fd1015bcbd15700095300094f00194b001947000943bf713fb7913ba7f13795613300192f00192d00192bd49129001927d4412500192300192100085f00185b77905a00185700185600085300084f00184b00184700084300183f00183b00183700183300182f00182d00182b00182900182700182500182300182100181f00181b00181700181300094c00093c00183cd41030000c5d000c55000b56001b55000b4e000b4a000b46000b42000a5dd3b255000a4e000a42000a3d000a39000a35000a31cbc13dd42139d40135d0c13100085a00085600183d001839001835001831 16 65535 7 127 11 2047 24 16777215
def cc_52_107 : Nat → List (Nat × Nat) := unpackCursorV4 0xc582c580c580c580c580b0aab0019d269c819c809c809c809b829b8085ac8501848173a2730173007300730073005e2a492a1dd71d80109a1080019e01010002 0x81a234863154000b4f000b4b000b47000b43000a4f000a4b000a47000a43000a3f000a3b000a37000a3300094f00094b00094700094300093f00093b000937000933d0212fb4d12ba8c127d7e12300084f00084b00084a00084700084600084300083f00083b00083700083349f02f45c02b3d302738d023d7d01fd7c01bd7b017d7a013000824000b5a000b56000a5e000a5a000a56000a52000a4e000a4a000a46000a4283423e19b23a05f23689323200095e00095a00095600095200094e00094a000946000942bdb13eb8213aa5e13696013200092e00092d00085a00085600182d246029001825d7802129b01d2480191ae015155011bdc2541a6238d73230000b4f000b4b000b47000b43000a4f000a4b000a4a000a47000a46000a43000a3f000a3b000a37000a3300094f00094b00094700094300093f00093b000937000933d7612fb8212ba5e127cd312300084f00084b00084a00084700084600084300083f00083b00083700083349e02f45b02b3d202738c023d7501fd7401bd72017d7101300081800082000095e00095a00095600095200094e00094a00094600094249d13e42713a3d11362ea13229912e24712a1ad12615412200085e00085a00085600085200084e00084a00084600084232303e00183a0018362e9032d6f02e24602ad6e02615302200081e00081d2eb054000b4f000b4b000b47000b43000a4f000a4b000a47000a43000a3f000a3b000a37000a3300094f00094b00094700094300093f00093b000937000933bff12fb8112ba8b12795f12300084f00084b00084a00084700084600084300083f00083b0008370008337b102f42702b3d1027d6c023d6b01fd6a01bd69017d68013000b4f000b4b000b47000b43000a4f000a4b000a47000a43000a3f000a3b000a37000a3300094f00094b00094a00094700094600094300093f00093b00093700093300192f00192b00192700192300084f00084b00084700084300083f00083b000837000833bfe02fb8002ba8a02795e02300181f00181b001817001813000c5f000c5b000c57000c53000b5f000b5d000b5b000b5a000b57000b56d85355000b4f000b4b000b47000b43000a5f000a5e000a5d000a4f000a4e000a4dd8424c000a4b000a4a000a47000a46000a45d83244000a43000a42000a3fd8123e000a3d00095f00095b00095700095300094f00094b000947000943bfd13fb7f13ba8913795d13300092f00092d00092b00092ad7f129d79128000927000926d77125d7012400092300092100085f00085b00085a00085700085600085300084f00084b00084700084349c03f45a03b3d003738b03300082f00082d00082b00082ad6d029d67028000827000826001825d6602400082300082129801f24401b1ac017151013000a5e000a52000a4e000a42b2223aa8823600095e00095a00095600095200094e00094a00094600094206013e00193a00193619a13200092e00092d00085a00085600181dd6401900181514d011000c5a000c56000b5e000b5a000b56000b52000b4e000b4a000b46000b42000a5a000a56001a3d060239001a3519a23100095e00095200094e00094200093e00093db7e12aa8712600085a00085600183d242039001835d62031000818000820150010 16 65535 7 127 11 2047 24 16777215
def cc_52_108 : Nat → List (Nat × Nat) := unpackCursorV4 0xab00ab00ab00a983a686a68095a2940393819105900290008f028a898a808a808a8089038783878087017a1a52cf528052804b0f352c202a1f81129a12010024 0xd9e35cd9d15cd9c050b42268d9b264a96234ad316c83513c000934cfe25acc8256c6924ac42246c0423db4723aa9c236a95235a9223400095e86115a8a015600095200094e00194a00194600094206013ec0413d00093a000936c9213500093419a13282512eb4212d78105a65905624e02915c02100181dd9901900181515901130a56cd96068001864d8e054d9616c41b1600018644150547aa03400185cd9005000185cd8f0502b356c3d946cd9436c000b606b326cd9316cd9216000185cd8d050d9035cd8f150d8e05c41b168d8d16400186c06a0207ae15a6b115655d14a4f514642313a3d813629f12e15b12200085e2e905a32405600085200084e00184a00184600084200183e00083a000836001832d8b02e24c02ad8a0261590222b301e41b01dda945fda845ed8145ddab35f001b5d000b5b000b59daa357001b55000b53000b51000b4f000b4b000b47000b43000a5f000a5e000a5d000a4f000a4eda924bda8249000a43000a42d85241000a3f000a3ed5223bd3a237000a33000a32da715fda515dda315bb40159d9f157ac9155d9a153d9815100094fd1614bcc714700094300093fc6713bc41137000933c0812fc0312db8512ba9b127a91125963123d9705f00185dd9505b41a059d91057001855d8c053d8905100084f7ca04b78004a6b004765804600084300083f55b03b4f40370008334a202f45e02b3d702738f02329e01f24b01b1b2017158013000b5e000b5dd8725e000a5dd8625c000a4d000a45d8223e000a3d00092a0009264a103d3d603500082a000826000b4f000b4b000b47000b43000a4f000a4b000a4a000a47000a46000a43000a3f000a3b000a37000a3300094f00094b00094700094300093f00093b000937000933c0212fb8412ba9012796212300084f00084b00084a00084700084600084300083f00083b0008370008334a002f45d02b3d502738e02329d01f24a01b1b1017157013000b4f000b4b000b47000b43000a4f000a4b000a47000a43000a3f000a3b000a37000a3300094f00094b00094700094300093f00093b000937000933c0112fb8312ba8f12796112300084f00084b00084a00084700084600084300083f00083b00083700083300182f00182b00182700182300181f00181b001817001813000a5c000b5e000b5dd82355000b52000b4e000b42000a56d82255000a4e000a4a000a46000a42000a3e000a3d83613da8d13583412d89d129a7812586112100085a00085600182d31f0290018252e902100082c000a5e000a5a000a56000a52000a4e000a4a000a46000a42c0023eb4d23aa8c23686223200095e00095a00095600095200094e00094a00094600094289f13e19b13a05f13686113200092e00092d00085a00085629c02d2490291af02515602100181dd80019001815153011 16 65535 7 127 11 2047 24 16777215
def cc_52_109 : Nat → List (Nat × Nat) := unpackCursorV4 0xef03dc07b807602d039a0033816406c30b8406fc1df80bf01525a981d300a5034015467a586460a8018d4597862f00267048086850b0416002410009 0x10712c00182c05404a053046000a5eac325aa64256000a52000a4e001a4a001a46000a42000a3e19b23a05f236000a32d1915accd156bee13e966132bea12e83412d78505a661056dbe02e00182d00182c252029001825dbd022dbc021dbb02081a234db912caa024489c238db8234892164d0414c83413c49b2646b624c2e923cdb5038001834daf024db513c31e1300018347a315a6b51564a413e32e13200085e2b305a2b105600085200084e00184a00184600084200083e00183a001836000832db302e25202adb20261600222e901e31e01d31f23c00182cdae020daf02c31e138dae1343150647b504c00183c000c5f000c5b000c57000c53000b5f000b5edca35dda9357da8355000b53000b52000b4f000b4ed5334bd3c347000b43000b42da9257dc9256da8255000a4f000a4edc824b001a4adc7247001a46000a43000a42000a3f000a3e000a3d00095fd1815bccc15700095300094fc6b14bc45147000943c0d13fc0913db8713baa7137a9f135965133dc612fbe812ddc412bdc2129dbf127dba125db712389a12100085f7cb05b78405a6b405766005600085300084f55e04b4f70470008434a303f45f03b3da037391033db602f00182ddb402bdb1029db0027001825dad02331d0212a101f25001b1b401715e013000c6c000b68001b64000a48000a44000a3c000d6cd3b46c001b5c000b50000a6c000b6c000b5c000b50000a3c78305865b054000b5e000b5d000b4e000b42000a5e000a5d000a5c000a3e000a3dc0713da9a13588e56c000a5c835250da4168ad4164a9712483445d000c59833455000c51001b5d000b59001b55000b51000a5d19a259000a55060251ad4156a64155d1714acc9146c6a13ac43136b8612aa9d12600185dda605900185524c05178204a65a04624f01915d011d9d154da426cb42260a64164b3b154cf8134ad515cd9e150acd15cd9c15082556ca9e46cda236c000b60ccb26cad415cd9b150da106cda0060 15 32767 7 127 11 2047 24 16777215
def cc_52_110 : Nat → List (Nat × Nat) := unpackCursorV4 0xeeaad9aab24fb200a51aa500971c9681958284a28401840084008381838082036d2a582a30cf30802c091f1a1c0619061606158112861280041d040004000008 0xb4f000b4b000b47000b43000a4f000a4b000a47000a43000a3f000a3b000a37000a3300094f00094b00094700094300093f00093b000937000933c1412fb8e12baf212796e12300084f00084b00084a00084700084600084300083f00083b000837000833de802fde702bde6027de4023de301fde201bde1017ddf013000b4f000b4b000b47000b43000a4f000a4b000a4a000a47000a46000a43000a3f000a3b000a37000a3300094f00094b00094700094300093f00093b00093700093300192f00192b00192700192300084f00084b00084700084300083f00083b00083700083300182f00182b001827001823c1301fb8d01baf001796d013000c5f000c5d000c5b000c5a000c57000c56000c55000b5f000b5e000b5d000b4f000b4e000b4d000a5f000a5b000a57000a53000a4f000a4b000a47000a43000a3f000a3d000a3bdfb239000a37df7235000a33000a3100095f00095b00095700095300094f00094b00094700094300093f00093d00093bdf2139000937dee135000933000931c1212fb8c12baef12796c12300085f00085b00085a00085700085600085300084f00084b00084700084300083f00083d00083b00083ade9039dde038000837000836001835ddd03400083300083100182f46102b00182739402300181f25701b001817166013000a5e000a52000a4e000a42b2f23aaaf23600095e00095a00095600095200094e00094a00094600094206013e82513aab013619a13200092e00092d00085a00085600181dddb019001815163011000c5e000c5a000c56000c52000b4d000b49000b45000b41000a5a000a56ad624d060249a6424519a24100095e00095200094e00094d00093e000932b8b12aaae12600085a00085600184d255049001845dd904100081800082016501000095e00095a00095600095200094e00094a0009460009424a613e40313a3dd1363321322a412e25612a1b712616412200085e00085a00085600085200084e00084a00084600084200183e2b303a3de036001832dd702e25502add602616302200081e00081d404054dd0010dd012400085c0c9054000b4f000b4b000b47000b43000a4f000a4b000a47000a43000a3f000a3b000a37000a3300094f00094b00094700094300093f00093b000937000933c1112fb8a12baac12796a12300084f00084b00084a00084700084600084300083f00083b0008370008334a602fdd402b7a7027332023dd301fdd201bdd1017dcf013000b4f000b4b000b4a000b47000b46000b43000a4f000a4b000a47000a43000a3f000a3b000a37000a3300094f00094b00094700094300193f00193b00193700193300092f00092b00092700092300084f00084b00084700084300183f00183b00183700183300082f00082b000827000823c1001fb8901baaa017969013000c5f000c5e000c5d000b5f000b5b000b57000b53000b4f000b4d000b4b000b49000b47000b45000b43000b41000a5b000a5adca259000a57000a56000a53000a51000a47000a46dc9245000a3f000a3b000a37000a3300095f00095b00095700095300094f00094d00094bdda149000947dd814500094300094100093f00093b000937000933c0f12fb8812baa912796812300085f00085b00085a00085700085600085300084f00084d00084b00084add5049dce048000847000846001845dcd04400084300084100083f00083b0008370008334a502f46002b3dc0273920232a301f25301b1b6017161013000b56d82355000a56dcb255d86254000a3e000a3d00085a000856d8245e000c5d000b5d000b59000b55000b51000a5e000a5d000a4ed82249000a42000a41000a3e000a32ad315d825159a6415588e15183512daa612500185d2b305900185530a05100084a000846000c5c000b5c001b54d4f264000a4c000a3c000b5c000b50000b40000a5c001a48000a40be4264ccf24c86123caa3144dc5138bea134db9124c0c24cdc523c89c23000094ca8d144a78134cf025acce256c0e23ec0b23daa22358ab23200095e82515a82415600095200094e00194a00194600094200093ec9c13d00093c19b13a05f136aa213500093286112e89c12d78705a66305600181ddc3019001815160011000b4ca8d34489d23cc0a14cbea12cdb8120dc103cdc0030 16 65535 7 127 11 2047 24 16777215
def cc_52_111 : Nat → List (Nat × Nat) := unpackCursorV4 0xa5028c2a30225a89021c28701adc6a05a806809a004e693804c093003070bc12d08b012a08222080020007041c0040c10004000c10300003 0x182cdfe020000b5e000b52000b4e000b42000a5e000a5a000a56000a52000a4e000a4a000a46000a42000a3e000a3dc1813daf9135c1612ddff129dfd12597012100085a00085600182ddfc029001825396021af8234000934000c5a000c56000b5e000b5a000b56000b52000b4e000b4a000b46000b42000a5e000a52000a4e000a42000a3e000a3ddfa13db90139afa135df9131c1712daf712500085a00085600183d463039001835df803100092800183cdf5030000a5e000a52000a4e000a42b9223aaf623600095e00095a00095600095200094e00094a000946000942df613eb9013adf413697013200092e00092d00085a00085600181ddf3019001815168011af5134000924000c5a000c56000b5e000b5a000b56000b52000b4e000b4a000b46000b42df123dc16239afa235df023100095e00095200094e00094200093e00093db9112aaf412600085a00085600183d259039001835def03100082800083039802000081800082016a01000095e00095a00095600095200094e00094a00094600094200193e46413a00193639713200192e25a12a00192616912200085e00085a00085600085200084e00084a000846000842ded03e46303adec036396032deb02e25902adea02616802200081e00081dde5020de513400085c317054de0010de012400085c0cd054 14 16383 6 63 11 2047 24 16777215
def cc_52_112 : Nat → List (Nat × Nat) := unpackCursorV4 0x864043005ec58e12a66152835d4100a0804f4227a011b448d01468023400fe387f003f801f410fa006c2235c09ae00d7005d9c2ec017404ba005c8127cd0a13c019e0001 0xe1e244000b4f000b4b000b47000b43000a4f000a4b000a4a000a47000a46000a43000a3f000a3b000a37000a3300094f00094b000947000943e2213fe2113be1f137e1d13300092f00092b00092700092300084f00084b00084a00084700084600084300183f00183b00183700183300082f00082b00082700082300181f00181b001817001813000b4f000b4b000b47000b43000a4f000a4b000a47000a43000a3f000a3b000a37000a3300094f00094b00094700094300093f00093b000937000933c2112fb9b12bb0512797e12300084f00084b00084a00084700084600084300083f00083b00083700083300182f00182b00182700182300181f00181b001817001813000b4f000b4b000b4a000b47000b46000b43000a4f000a4b000a47000a43000a3f000a3b000a37000a3300094f00094b00094700094300193f00193b00193700193300092f00092b00092700092300084f00084b00084700084300183f00183b00183700183300082f00082b000827000823c2001fb9a01bb0301797d013000c5f000c5e000c5d000b5b000b5a000b59000b57000b56000b53000b51000b47000b46000b45000a5f000a5b000a57000a53000a4f000a4d000a4b000a4ae42249e3b248000a47000a46e38245e31244000a43000a41000a3f000a3b000a37000a3300095f00095b00095700095300094f00094d00094b00094ae2d149e26148000947000946e23145e1c14400094300094100093f00093b000937000933c1f12fb9912bb0212797c12300085f00085b00085a00085700085600085300084f00084d00084b00084a001849e1b048000847000846001845e1a04400084300084100083f00083b00083700083300182f00182b00182700182300181f00181b001817001813000a3097b13000182ce17020000b5a000b56000b4e000b4d000b4cd3e345000b42000a5e000a5a000a56000a52000a4e000a4d000a4c000a4a000a46d3e245000a42000a3e000a3db9813997a131c1e12de18129e1612597412100085a0008564690393a003100182de1502900182539b021000a34000b5e000b5a000b56000b52000b4e000b4a000b46000b42000a5a000a56000a4e000a42000a3e000a3de1313db96139aff135e12131b9712997912100085a00085600183d467039001835e1103146802939f02100093097812000183ce0e030000a5a000a56000a4e000a4d000a4cc48245000a42c1c23e97723200095e00095a00095600095200094e00094d00094c00094a000946c48145000942e0f13eb9613ae0d13697413200092e00092d00085a00085625f02917202100181de0c01900181516d011000934000b5e000b5a000b56000b52000b4e000b4a000b46000b42e0a23dc1e239aff235e0923100095a00095600094e00094200093e00093dc1b12e97612200085a00085600183d25d039001835e0803125e01917101100083000082000095a00095600094e00094200193e39e13200192e17012200085e00085a00085600085200084e00084a000846000842e0603e46703ae0503639b032e0402e25d02ae0302616d02200081e00081d000c5f000c5e000c5d000c57000c55000c53000c52000b57000b56000b55000b4f000b4e000b4d000a5f000a5b000a57000a53000a4f000a4d000a4b000a47d3d245000a43000a3f000a3d000a3be14239000a37e10235000a33000a3100095f00095b00095700095300094f00094d00094b000947c4714500094300093f00093d00093be0b139000937e07135000933000931c1a12fb9412bafe12797212300085f00085b00085a00085700085600085300084f00084b00084700084300083f00083d00083be0203900083700183500083300083100182f46502b00182739902300181f25b01b00181716b013000c5f000c5e000c5d000b5f000b5e000b5d000b4f000b4e000b4b000b49000b43000b42000b41000a5f000a5d000a5b001a59000a57001a55000a53000a51000a4f000a4b000a47000a43000a3f000a3d000a3b000a37001a35000a3300095f00095d00095b00195900095700195500095300095100094f00094b00094700094300093f00093d00093b000937001935000933c1912fb9312bafd12797112300085f00085d00085b00185900085700185500085300085100084f00084b00084a00084700084600084300083f00083b00083700083300182f00182b00182700182300181f00181b00181700181300093c 17 131071 7 127 11 2047 24 16777215
def cc_52_113 : Nat → List (Nat × Nat) := unpackCursorV4 0x87870f021c0b92a7182e1097732ec05d80bb01683ad00598287b10c0a18041085e90bc017802f005b0cb60168118542f045a101e6038007000e00007 0xe3d12000183ce3f030e3d234000b4f000b4b000b47000b43000a4f000a4b000a47000a43000a3f000a3b000a37000a3300094f00094b00094700094300093f00093b000937000933e4112fe4012be3e127e3c12300084f00084b00084a00084700084600084300083f00083b00083700083300182f00182b00182700182300181f00181b001817001813000a44b0a234000934000c5e000c5a000c56000c52000b5a000b56000b4d000b49000b45000b41000a5e000a5a000a56000a52000a4e000a4d000a3e000a3a000a36000a32e3a14db9d149b0c145e39141c2612dba0129b0912598412100085a00085600184d00184900184500184100182d001829001825001821ae9458000c50001a4c000a40e3313000184ce35040e33244000b4f000b4b000b47000b43000a4f000a4b000a4a000a47000a46000a43000a3f000a3b000a37000a3300094f00094b000947000943e3713fe3613be34137e3213300092f00092b00092700092300084f00084b00084a00084700084600084300183f00183b00183700183300082f00082b00082700082300181f00181b00181700181300092800093098312000183ce2f030000a5e000a5a000a56000a52000a4e000a4a000a46000a42c2323eb9f23ab0823698223200095e00095a00095600095200094e00094a000946000942e3013eb9d13ae2e13698013200092e00092d00085a00085600182d00182900182500182100181d001819001815001811e2812000183ce2a030e28234000b4f000b4b000b47000b43000a4f000a4b000a47000a43000a3f000a3b000a37000a3300094f00094b00094700094300093f00093b000937000933e2c12fe2b12be29127e2712300084f00084b00084a00084700084600084300083f00083b00083700083300182f00182b00182700182300181f00181b001817001813000944b07134000924000c5e000c5a000c56000c52000b5a000b56000b4d000b49000b45000b41e2524dc25249b0c245e2424100095e00095a00095600095200094e00094d00093e00093a000936000932c2212eb9e12ab0612698112200085a00085600184d00184900184500184100181d001819001815001811ae8458000c50001a4c000a40e1e13000184ce20040 15 32767 6 63 11 2047 24 16777215
def cc_52_114 : Nat → List (Nat × Nat) := unpackCursorV4 0xa01a00904024000000000 0x53c000c6130c4c000616722020000ebc001d68003ab000752000e9c001d28003a3000742000cbc0019680032b000652000c9c00192800323000642000c7c0018f709c9edd0939b0b26b30a4c709496f22929e4324b3004840022d00045600187a0030e40061a800c3100185a0030a400612800c21 12 4095 6 63 10 1023 23 8388607
def cur_52 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_52_114 (Nat.sub p 3648)) (cc_52_113 (Nat.sub p 3616)) (Nat.blt p 3648)) (cc_52_112 (Nat.sub p 3584)) (Nat.blt p 3616)) (cc_52_111 (Nat.sub p 3552)) (Nat.blt p 3584)) (cc_52_110 (Nat.sub p 3520)) (Nat.blt p 3552)) (cc_52_109 (Nat.sub p 3488)) (Nat.blt p 3520)) (cc_52_108 (Nat.sub p 3456)) (Nat.blt p 3488)) (cc_52_107 (Nat.sub p 3424)) (Nat.blt p 3456)) (cc_52_106 (Nat.sub p 3392)) (Nat.blt p 3424)) (cc_52_105 (Nat.sub p 3360)) (Nat.blt p 3392)) (cc_52_104 (Nat.sub p 3328)) (Nat.blt p 3360)) (cc_52_103 (Nat.sub p 3296)) (Nat.blt p 3328)) (cc_52_102 (Nat.sub p 3264)) (Nat.blt p 3296)) (cc_52_101 (Nat.sub p 3232)) (Nat.blt p 3264)) (cc_52_100 (Nat.sub p 3200)) (Nat.blt p 3232)) (cc_52_99 (Nat.sub p 3168)) (Nat.blt p 3200)) (cc_52_98 (Nat.sub p 3136)) (Nat.blt p 3168)) (cc_52_97 (Nat.sub p 3104)) (Nat.blt p 3136)) (cc_52_96 (Nat.sub p 3072)) (Nat.blt p 3104)) (cc_52_95 (Nat.sub p 3040)) (Nat.blt p 3072)) (cc_52_94 (Nat.sub p 3008)) (Nat.blt p 3040)) (cc_52_93 (Nat.sub p 2976)) (Nat.blt p 3008)) (cc_52_92 (Nat.sub p 2944)) (Nat.blt p 2976)) (cc_52_91 (Nat.sub p 2912)) (Nat.blt p 2944)) (cc_52_90 (Nat.sub p 2880)) (Nat.blt p 2912)) (cc_52_89 (Nat.sub p 2848)) (Nat.blt p 2880)) (cc_52_88 (Nat.sub p 2816)) (Nat.blt p 2848)) (cc_52_87 (Nat.sub p 2784)) (Nat.blt p 2816)) (cc_52_86 (Nat.sub p 2752)) (Nat.blt p 2784)) (cc_52_85 (Nat.sub p 2720)) (Nat.blt p 2752)) (cc_52_84 (Nat.sub p 2688)) (Nat.blt p 2720)) (cc_52_83 (Nat.sub p 2656)) (Nat.blt p 2688)) (cc_52_82 (Nat.sub p 2624)) (Nat.blt p 2656)) (cc_52_81 (Nat.sub p 2592)) (Nat.blt p 2624)) (cc_52_80 (Nat.sub p 2560)) (Nat.blt p 2592)) (cc_52_79 (Nat.sub p 2528)) (Nat.blt p 2560)) (cc_52_78 (Nat.sub p 2496)) (Nat.blt p 2528)) (cc_52_77 (Nat.sub p 2464)) (Nat.blt p 2496)) (cc_52_76 (Nat.sub p 2432)) (Nat.blt p 2464)) (cc_52_75 (Nat.sub p 2400)) (Nat.blt p 2432)) (cc_52_74 (Nat.sub p 2368)) (Nat.blt p 2400)) (cc_52_73 (Nat.sub p 2336)) (Nat.blt p 2368)) (cc_52_72 (Nat.sub p 2304)) (Nat.blt p 2336)) (cc_52_71 (Nat.sub p 2272)) (Nat.blt p 2304)) (cc_52_70 (Nat.sub p 2240)) (Nat.blt p 2272)) (cc_52_69 (Nat.sub p 2208)) (Nat.blt p 2240)) (cc_52_68 (Nat.sub p 2176)) (Nat.blt p 2208)) (cc_52_67 (Nat.sub p 2144)) (Nat.blt p 2176)) (cc_52_66 (Nat.sub p 2112)) (Nat.blt p 2144)) (cc_52_65 (Nat.sub p 2080)) (Nat.blt p 2112)) (cc_52_64 (Nat.sub p 2048)) (Nat.blt p 2080)) (cc_52_63 (Nat.sub p 2016)) (Nat.blt p 2048)) (cc_52_62 (Nat.sub p 1984)) (Nat.blt p 2016)) (cc_52_61 (Nat.sub p 1952)) (Nat.blt p 1984)) (cc_52_60 (Nat.sub p 1920)) (Nat.blt p 1952)) (cc_52_59 (Nat.sub p 1888)) (Nat.blt p 1920)) (cc_52_58 (Nat.sub p 1856)) (Nat.blt p 1888)) (cc_52_57 (Nat.sub p 1824)) (Nat.blt p 1856)) (cc_52_56 (Nat.sub p 1792)) (Nat.blt p 1824)) (cc_52_55 (Nat.sub p 1760)) (Nat.blt p 1792)) (cc_52_54 (Nat.sub p 1728)) (Nat.blt p 1760)) (cc_52_53 (Nat.sub p 1696)) (Nat.blt p 1728)) (cc_52_52 (Nat.sub p 1664)) (Nat.blt p 1696)) (cc_52_51 (Nat.sub p 1632)) (Nat.blt p 1664)) (cc_52_50 (Nat.sub p 1600)) (Nat.blt p 1632)) (cc_52_49 (Nat.sub p 1568)) (Nat.blt p 1600)) (cc_52_48 (Nat.sub p 1536)) (Nat.blt p 1568)) (cc_52_47 (Nat.sub p 1504)) (Nat.blt p 1536)) (cc_52_46 (Nat.sub p 1472)) (Nat.blt p 1504)) (cc_52_45 (Nat.sub p 1440)) (Nat.blt p 1472)) (cc_52_44 (Nat.sub p 1408)) (Nat.blt p 1440)) (cc_52_43 (Nat.sub p 1376)) (Nat.blt p 1408)) (cc_52_42 (Nat.sub p 1344)) (Nat.blt p 1376)) (cc_52_41 (Nat.sub p 1312)) (Nat.blt p 1344)) (cc_52_40 (Nat.sub p 1280)) (Nat.blt p 1312)) (cc_52_39 (Nat.sub p 1248)) (Nat.blt p 1280)) (cc_52_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_52_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_52_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_52_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_52_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_52_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_52_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_52_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_52_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_52_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_52_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_52_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_52_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_52_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_52_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_52_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_52_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_52_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_52_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_52_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_52_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_52_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_52_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_52_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_52_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_52_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_52_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_52_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_52_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_52_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_52_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_52_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_52_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_52_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_52_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_52_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_52_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_52_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_52_0 p) (Nat.blt p 32)
def f_52 : Nat → Nat × Nat := unpackForestF 0x390c94f22020e4324bc349278f097f1e12be3f061c7849f8f51a71e123e1a491c725378e4a0f0d245e3227fc644ef8d420719137e33489c644cf8692271713ee2f061c5c4db868a4f1392fe27257c540c389c93f14234e27247c3452389126f12241e1a28bc3a4ff8749df10040e1d26fc3c91387499f0d144e1a091c34110005a7f0a929e17041c2a49785414f01239e1127bc224c784418f01235e0c27dc1c0c38309b706019e02273c108f782118f04031e0226bc060fb80c1b70182ee0304dc040e4005a5800b47dfc253bfc0837f092efe029ddd473bf04f77e098efc031ddd46bbe64fb7d4186f9936df3033bba4e77bd1eef7a31def063bba4d77a81f6f5036dea05dbd409b7741ceef82fddf057bbe09f7949a6ef823ddf03fbbe06f77c0bef0124ddf027bba0e37741a000b43ddb033b9a52776420ee6945dd605dbac09b73424ee782bdcf03fb9e06f73c0bee8124dcf027b9a12373422000a4fdcb4abb5ad776b52b6d6a4bdad48fb5a4bf7151e6d692bdc3033b5a4a77001e6e0030dad24fb760bb6ec116dd821dbb041b5a4976e4966dc234dad247b5a0bf6d49e6d682bdb205db6409b6b414ed6827daf059b5c4d36b411800a4bd896bfb12d5f62525ec4a49d892bfb4c167624aeed226cd892b7b40db3680366d0060d892afb38d73670ae6ce050d9b4c9b1254f6640cec4951d890bfb2c5b36242dec936cd922d9b245836242bec735cd8e2a1b1c173634b26c4853d8a05db1409b62428800a47d864bdb0c973599aaeb324cd66489b049575991f6c0019d66253af448f5e80febd01bd7a02faf404f598946bc021d6624bae24bf5c40feb881bd73461ae205f5c409eb3124d6e05dadc09b59814eb4023d6803fad006f5a00beb4013d66051acc09000521eb2019d55273ac40c75549aeaf82ed5f04daaa0e755c0feab81bd5702fab04935640a6ac054d57027aaa0e35541a000a3fd446b7a88d5f511a6ea234cd4c493a985775340c6a6151d444ada9455b51094ea2a5ad45045a8c11b514106a2125001477a804e7504186a0135d358b5a7c8e74d5ad69aa5bd3b8b1a6a95f4e22b69c35ad3529ba6c55b4d4a0800a37d33499a56d174c40ce95929d2f043a564974b017696026d2b0520028cf4a414e8da49d270a3a369174901f692036d1b093a3a0bf47415e8e827d1f269a3a08f4740de8d848d1b08800253f4651a672b5bd174d99cad5f4451c688a34d11271a240834449a672b4bd0c4b9a18943430ae686150ce568fa145573952ee72956ce52979ca51f3949fe80b5ad016ada024ab40414e7293ecfe4999fc4f33949de7d84ccfb0819ca4df3d12d67a256cf407d9e80cb3d018e7a030ce526d9e44f33c12267813cce52679ca07f3b49667281bcea07d9d40db3940ce72817ce70399cc4933940980094bca56bf94ad5f2952fe70049ca54bb9bcdb32952de6d36ccda0d99b41832952be6b35ccd64b99ac143355b2652a53cd224d9a40a729528e66b6cccd6c199a4a333492652a4bcc84b9990943320b6664160ca548f97cdb32f9b065f26ccc30a197c9932f92a65f128cbf4a197c4932951de5bc68cb78c196e9b32dd3065b94ccb728194a8df294a5e52949ca50bf9645b32942de5736ccae4d995c9832942be5535ccaa4a19541732a4b2652853ca607d94c0db29428800947ca22bd9445732012ae4014cc8028993c0a72009f64b92bc9724792e0bf25c15e4b827c970479004f325418e40136c8d25791a48f23417e4682bc8f26191a09f23411e40134c8b2ab9004bb2201f644036c800339040bf20815e41027c8204790404f2000c6400140012878fc0a71bd1ce3e041c6f46b8f20fb1e41b637839c7105f8e20af1c413e39134c730498e41531c411e37838c6f0680024ff1b410636134c4e6b78d09b31a13063416cc4e6af89c96f1392be2724dc4e4998bc9771841462f251c5e48b8bc527138ab62cb5ac596ad8b296b1652b62713ec4f6b58ac14313dab627a5ac532a189e95b13c19628046c4f06189c4d80049de25239c4b0618948d70ce2d624139c336b588c9730cd2de21460c422d98845830cd2be1e45ac3c6b5878d5b0f12d61e256c3349b86ed6b0ddab61ba5ac374ad8669070ccade1a458c332ae0024df0c4a6614a45c2f0538524fb0b418e14936c2a07d8540db0a40c800933c206b1840d530812c610254c202b18405530802c610054ba38bf83692306d2260d948c1b28974716ee8e2be09b48c1368982692304d22609848c1308974714f0402c608054ba36bf81c4a2e8dade0512ac0a25381449ae8dad5d1b57c048bd80897b0112ee02151ba36ad7fc972ff92a5ff128bfe0517fc092e8da9dfd848bfb089746d3efe22e5fc128ba3697746d1efd4945d1b43bf16d17e2162fc42a5d1a5fbee6d97dc492e8d2ddf4a3dbeb2797d249afa414dd1a5abe76b174695ef8a2f5f1249be24837c4146e8d2b5f025cbd96c97b2972f652a5ee254bd92497b20a2f64125d1a53ba349f7aad72f54925d1a4bba348f7a4932f35aa5e6924bcf48979a0a2f34125d1a43bc76b178ed52f1d325e3858bc70a974657ee8cadde136cbc26c1784952e8cabddd95cbbb2a9776532eeca25dd818bbb02974654eed9a45db344bb609176c112e8ca7dda25cba3297762d72ec5a85d1947ba328775a972eb52a5d182fbab4897544f2e8c15dd4056ba305374609ee94165d2134ba30460024bee69ac5cd354b9a4b1734952e68ac5cd154b9a0b1734152c422fdcab48b9568972a522e54a258845bb108af71a922e35225c6948b8d28971a122e3422588453b894a9712162e242a58835fb106b770c9b2c41abdc035cb806a97008d2e001c5c0034b106a76f8912df0245be044b1069f6f5172c41a5dbc25cb1068f620d0edd02c5ba054b104bf6e4532c412ddb713eb6e27b6dc4d6c412d588257b688bd6d0946da0af5b415db104ad6c4572d88aa5b114cb620316c4052c4129daf848b5f08962093ed71ae5ae14cb1049762091ed64a6588243b1047f6a696ad4d2b5a9926b5324b6208fad409b5a8135b1047b6969a2d2d2c5a5858b4b0a962057ed1d365a3944b4727962056ed051eda0935b434696824b6d040cd8815ab3f4b162055ecde2f59ba4db3748b66e526cdca0d9b92db370a362055acd4ae596a64b2d2b965a552cc4aa596944b2d27965a062cb40a588153b1029f650972ca0a259413cb1029762051ec94a658fa54b1f28963e4f2c84a258f818b1f02962050ec409b58812eb1a2b9634552c400fd8c144b1725962006ec542b588019b1002f624072c4492588013001257606d62c3420581b54b034b1614502c0d2a581958b07281606552c0c2c582240b030a931117ebfda4580030aff68931116e6222bd78348afb0615e0d12bc12457c130af04895e0522bd498578144af30795e0122bc5185780449888a75da162bb42a4c435faeb8d9310d6eba1aa574154ae38bb5c7156b8c17571829ae3045310d6ab7a3656f460ade0d95bc182621abd6545eadb8b9594d7ab29a956c25caca4bd594976b552e56515eaca2bb5a4942b282f566b5cacd6a159a972b34ae565052aca0a3594142621ab563c5cac74b9583192b052e560a54ac14995820a2b04124c4353abc8d9579192af02455e04498869f575172ae62e4c434bab60b956c142621a3d5a24cab38a9310d0eaa9b4555358aaa2b1554552ab41e555058aab4815541526212fd5424c9884b754095aa811f55023daa025d5404a6a849e5501229884b5538d62a70b654e1609884af52517aa4924d49241a922bd52454aa48a8d4992ea9325b5245426212b54525ca8a4a9514932a291e545128a8a05151409262129d41948a8328950c0f2a0c24542230a8308931093ea01ae54024c9884974fa5729f4a84c4247a7b49931090e9c9b4539358a724b14e49529d41e539058a734814e4152620afd3814c9882b74cc96a9992b533156a6627d4cc4f699897533129a672794cc486620ad530b64a616b14c29b2985304c4157a548bd4a894695124d2a241a542bd4a854a950a8d2b92ea5725b4a8542950a552a1469882ad49657292caa52594ca4b2794964d292c96525818a4b02931054e91124522244a470794881229151852204498829f482972904a64c414ba3e4b947c942620a3d1e14c9882873104be8d52d51aa56a352b546c5228d4ab4c412e98825745a96a8b52b516a3ea2d2b545c5228b4ab4c412998807f428d7a851ad514350a146ad44c532851a9511b5ca236a9428d3a851a150fa48a1f48142895a850ad50da40a1b0a142855a8502d50ba40a170a142815a8500f50a01998807d40091a8452250014fa0029740051e82ca6505818a0b02940050e8252250004fa0009740011e80c2650182ca0304940010e8000fd0001b9880793fc5326201dcc40379fb0793f451262019cfc0449d86bd3b0d6a7cdae4f9b509f30b93b0d5a7c1264f82449d86a53dad727b5aa4ec34e9d86953d4132761a34ec3429e74793b096a794a84ec2569e32793b056a784a84ec1569d825d3b04a676d244ee13c9db4813b015a7601f4ec03d9880653ac15a62018ce7a489cf48939e52273ca24e78489cf089312d3e625a5cc4b479ca0713940d2625a1ce404498949f31292e710ae4e215098948f37c9326f9224df1289be24937c0a262521cc4a3f9bb6993128ee6e0a64dc14098946f3128ce6d4224c494f9892973629726c5284c49479ab2993565126ac9e4d59349ab03131250e6249fcd424c98927734a932695204c49379892673124be62495cc492798909f31212e62423ccda3999b46331211a658264cb04499606932c09262421cc483f98e29931c1726441e4c705498e06931c0926241dcc48379890673120ae6240dcc403000124f30c8d25f5ac4beb549834692fa9625f52a4be95897d2a92fa1625f42a3fb45f97b4692e6d225cda24bc2349734912e69125d40c4b9948973288fed16dfda2bcb694896d2892da1225b4223fb4539692a92d21625a42a3fb35f9672592cc8d1fd9adcb216c7f66af2bcd72579aa4af23495e0712bc0d1fd9a9cad14495a0912b4111fd9a7cabc5c957468fecd2e554ae3fb347953468fecd0e53caa4a785894f0a8fec97e5349e4a62447f64b72945b1fd92bca225c9444a9288912510144a20247f64a7280512500244a00447f649f27ad724f5223fb24b93b2b8fec91e4e5223fb24393529926a1324d4203fb2379312892621224c42248e25e91c4b523895a4a92649524492a0512540924712949383892706923893a4712548e24691c4852384fa4709ec8e13c91f0792380fa4749e48e0327f646d2305124602448c0449034bd20696a40d2b488a4c9114892220a244412481a5290e07121c0d240d27481a4a90348d20690a40c9f48193d90327920c0f240c1f48213c903064fec8d63f12447e2448fc2911f85123f02447e0448b869f1f28e23e51a45c34b8b868f1e44e23c89a4790388f32411e40d22e1a1c771448ee0911dc1122e127c5c24b8e76b91ced4239cae47385c8e70a117091e389264712448e20511c40922e121c6e35c8dc6a91b84d23701c46e0348b847f1b4d32365a645c23b8d52991aa1323542045c2378b84671704be344a345c12e8b825b1700be32ca346582e8cb05b1700ba3241245c02b8c727917009e2e011c5ca4e8c347917290a3052645ca3e8b94651724ba2e496c5e12c8bb26117211a2e416c5c0227f64691628d22d51a4588588b32611644922c42a3fb15f8af279156d122ad3645594c8ab278fec56e2a49e44da368a72791368d62889745112d8a205d14408a26d1a44d95689b27d1364f626c9744d92d89b032fec56a2651a3fb1578708bd0e0d262541a4383418704a30e0926241264480248704830e05461c0a4c4594c88b0290e0506220a844414887024d10a542214a443812587269d0e48e6204084400248724630e45261c8a0c3913987a2790f40521c898c3901e8732810ec4b21cc9843a0308730690e404a1c0924380517f62ad0dc4f2171a243615c85c4c90d28d21a4aa42e15c8674690b8552194aa42e14c8632a90b84f21709643023485c0310ba8d2174aa42e0147f62a70aa8d21651a42a8488572410ac492154223fb14f853279084d121451a42125c84f4690845b212d1a42612484b299084592108a642113c84746908406210d1a422124843299084051fd8a5c202347f628f07c4f20e5a241e14c8394a90725320e49e3fb1437f627f062d6a0c5ab418a5a8314ad0624c60c4933fb13e82d46d05a56a0b4ab3fb13d82b488fec4be0892d4112568272690448f6088ad41115682226b0444b5fd897409a3681346b0384ba0701740e0228134690348d204cad40c1248132ad02c49204c9f40a23481327afec4b60449e4083447f603f01ad12034963fb01b80b0acfec066025a23fb017807078feed120111a40201c7f72490048d1fdc363ff2347ff248ffc051fdc323fd2347fb248ff4051fdc2e3fc2347f70a8fec04c00491bf99297f324af9a925fc0aebf81517cd48afda4f9fb49b3e69497ea4bafd4945f34a2bf2b587e56a8fca961f952a3e692f7e04b0fc0951f80ac3f01547cd256facd61f59aa3eb2587db2a0fac951f58ac3ec1507d62a8fac0c1f3493be72347d3248f9c591f451a3e71587cf248f9c551f349180084f7896b6f12d5de252dbc4a577c5270f8a0e1f141a3c4a3f7c1250f820a1f04123c4a3b7bd280f7a131ef4203c4a377b8688f704a1ee0143dc024789466f120fdec5ad3d8b567b1252f62495ec4153c483e7ae298f5c0b1e241dbc48377a74b4f4e959e9c9ebd39317a7064f120d9e941e3d19447a3058f120cde2417bcd25a79a4acf344f9e689d3cd13679a264f34069e24173cb93c797058f120ade2413bc723e78e474f1c8d9e39193c715a78e2acf1c089e24133c602c78a268f140b1e241180084b785252f0c0b1e1492b5fa4b781492f02575e04a8b5fa4777a252efa0b1df4103bd12577a052ef4095afd1dbba94d775282eea135dd420b5fa3777127cee40f1dc49b35f94b76d4baeda945db4a4b5f94776627ced20f1da4183b3136766032ecc055afc9dbb0a4d761482ec2135d8420b5f9377596b4eb2d59d652d3aca5675b0a8eb20a5d6412b5f92f74f4b4e9e959d3d1f3a7a3d74f2b4e9e559d442a3a781974f02ad7e4adce1ad39c3567384b4e94541ce12b39c15a7472a0e70559ce09739c12973807ce700f5cf8a539f14673e094e7c119ce01e39c03273b0a8e700c5ce422b9c0306bf24ee6c4f1c951b39a13c72546ae5e4b9cbc96b9782e72f044e4a8d1cb51a39295a72b248e4a559c949eb9292d7270a8e4a065c940ab5f9236bf08ce3e0f9c7c1b38f82e71f04cd7e0edc6926b8d24171a29ae34505afc1bb89b5a7136ace264a5c4c92b8984a71308cd7e0bdc349f38693d70d0aae1a0b9c341335f82b7064b4e0c959c189eb8313170605ce0c0a5afc13b821346f4294de8519c041e37a1366ff078de84d5bf01737e02d6f4268df40b1be49a37a0556f407ade80b9bd01337a01d6bf046dd2969ba52b37493e6e9274dd24d9ba49937484a6e908cdd20f9ba41935f81f6e125cdc24b5b842ab7083e6e1074dc20d9b841935f81b6d847cdb08e9b611b36c2326d82b4db0559b600f36c0196bf02edac491b00a53601466c027cda4491b009936802c6c024cd9c0b1b0092b6581e6cb03ad80491b240e3641246c00aad800f9b001d3620206c006cd800c9b0016b6001d6bf026002129af0a4b5e1456824bad724a5ae492b412516b56d8d6ad81ad41434124b6b14b8d62941ac4303412476ae492d5c915a08aeb5593e6ab26cd04545a9d36353a606a7030d0452da8cae3519506a30c0d0451da753634ea6069d2d8d3a581a741434112f6976d8d2ed81a5cb634b960697030d044ada4db6349b60693060d0449da0db63482346836c0d069b1a351a341a6068a4b8d14941a0d1a34196c6832c0d0c4c1a1492341954683030d0448c00423b3e82e67d04ccfa0799f40b2e034f67205ecf44f19c815b39027672046ce407d9d49633901b67202ece404d701a733745d66e072cdc0d5700a7b360346688bacd05759a00cb340155c0286cc31799852f330a52661032cc45419840aae013b65f058cb2d39964a732c942659272cb217596428ae01376558bacaa4e59549aae004f653048c991759449232625164c0bac980b9934a83260265c0086c8b179914af32295264505cc8c941914132e003b643038c74d398e8aeb1d15163e280c7c1418e89ab1d04e63a084c740e57001bb1845e630494c609198c0af318152630294c605198c02f3180525c003ec451798892f311252622294c445198889731112d6220bcc441498882531104662204cc440797000db0345e6064bcc3c4f18192cb032526064a2c0c941819253032466174a0c0c52984ca030a1406130a0c0c5198452830304a60b280c1c50182c2830602060b068c0c1198252830301e6074a0c0c0657000bb020145c18bcb82979804922e0a525c12bcbfa9417f4922e09525fa4a0bf40b1704932fba505f7058b824957b9a72f714e5ee292bdc5097b8a0af71405ee03cbdc075704922e085e5c10a4bd45017a4922e084d5e7280bca491794222e084a5e3060bc4051704232f01305df248b82115731a4ae613e5db028b984c97301f2eb9305d7028b980c9754982e60165d3260b98055734172e68295cd044b9a085734102e60145c1088b820b9724222e082d5c103cb8c501708922e20205c3028b841117040eae001300108cb7c0d162d1fade02458b476b725016e4262c5a375b5688b6c8d16d4122c5a335af27ab640c16bc9aad79295af24ab160f96a49ead49315a925ab544816a492ac58365a0474b4c0c16811b2d013e5a0274b404d96851a2d013258b05cb308f96611d2cc236598464b304e9664902cc13658b04cb1607963097ac612b593078b1849d6451a2c612358c05eb1809d6300fac601758b03800210d62094ac4125561472b0a535614a0ab0a3558227cb044d95849cabfa4d57f482ac24d55e9a42bd34457a490af491158497abaa48575488aea5215d4a22b092b56b690ad6d115ad242b814056b488ad65215b4a02b594456b060ac249d5891a2b3234567248acc551588a42b2124562288ac40615849180083f55f0689fed6d570b02ae06c4ff6aeab40913fd2daab9605570d89fe95d5509c2aa0344ff47eaa24a15441227fa3b54e280a9c1313fd1baa534454b468a940913fd19aa383e54705c9fe5694ed2eaa1928543248a769454ed22a9d95d53e278a7c4d14eca8a9d94553b0909fe1594c1ad2983565304b4a609594c09ea9a03053026aa604a54c092a9805a4ff07ca40d694b0ae2961505206aca409694a42829025652027aa404c548096a91920523060a404954802d2900324ff06ca249694492b28923a51b060a248d9448ad28915651227ca244e94489b28a234512264a241693fc1728025a50e4b8a1c9414012b28023e500474a008d94011928015a5070a0a005594009d281920503060a004d94002d2800224ff04c0020ed3e91ca7d2354fa2729f44d52c22d27c25c4b04b69eb1813d4302582574ee6b49dcd593b92d2772564ee2729dc4d52c126a73b5a4e76ac9ce96939d2b2739294e724a960905394ae25815b4e28c09c41812c0aba6db5a4db6ac9b68e536d1aa6d95a4db2ac9605353512d26a2564d42b49a85593509f26a1364b028299c9713392826715c4ce2a099c0a12c097a6435c4c86a0990571320a82640184b0256988d71311a82620304b024e970d713051a25c3504b84b897c8d12e12825da4c4bb4809708d12e0ae25c1504b02469629352c520a5894d4b12829620b92c40f25805a00106e9508fd2a11da561404a846e952d112a49425423300106694c1611adafa5202846b6b68d6d5d2763224ea5c49d25093a49127414235b53498492930905260aea4c15146b4ac92a9512542c23595f4932688d656d2413624806046b2ae914571228a624514448a2689140611aca9a4402846b27e8d64ed214202359374824889040611ac99a3da5a47b4ac8f68f91ed1923d95a47b2ac8d64a51d1ad23a3564742b48e85591d09723a12246b24a8d89591b094a3612546c06c8d80951b41223601e46b0b40020bd199a42333444660908cc110f922da311484620908c4110f92299f235f3e46b67c8d5d16dae22da3845b4687c8d4cf91a79f23434552b08aa1611542a1f225f4520508a4090f912da26b6c44d6c089a1b1134301f22574464b888c9311192222312844605088c090f9129a21148442090884110f9127a1ea4c43d48887a0a10f4121f22433e447e7c88ecf911ba1c3443e446686c130f90ada1903e43207a8640d4f90ad217a5142f0ba7c85590b4261f215342a4ac854094f909f2139684272b07c817d08cb62118444230587c816d06cab20d93e41b06a8360b906c1320e13441b03a7c8169064ac1f20574098bc81293502522a0495d4092a28121690242520484940e05a81c09502424204846409082814511024171f20564070b880659100c222021544030587c814cf9027a0002c3e40867c80bcfd91d1fb2363f62b47ec558fd82d1fc0443f60ac7ec0f8f90171f913c3f32587e40b0f90159f20273ea4b47d4958fa89d1f51363ea0b47d4158f90131f402c3e62687cc0b0f90119f201e0010567c24a4f84929d135a3dd6d07bad60f742c1d125f3db49874496cf61ac1ec0603a24ae7a2d90f452e1e8a4c3d12507a2490f44141d12533ce6b079c160e88af9e614c3a22b6794d80e88ab9e215c3c42987884f0f109a1e20183a22a677a968ef52b1de95e3be29877c4d0ef4a91d113d3b64bc772930ee51a1db2523b62b476c558e88989da24c3a225e760930ec1201d80183a22567584f0eb0981d60403a224e7528d0ea4a61d11233a36b47464f4e8c989d183d3a305c744168004139cd34839a688734520e70161ce02439a090734110a9e2d9cc13439529072a120e5422153c533930a854ed7ca9dad9c806c2a76ae718d70e311c1c62342a76a654ed3ca9da19c41343852b070a160e142a153a5f382050704090a9d2d9be36c37c6c06f8580df0361be0602a74ae6ea970dd5261baa443752506ea0a0dd412153a533732686de520dc42a1b784836f08854e93cda5261b4a443692506d20a0da412153a432a747e6cc090a9d1d9b204c2a746e6c4d10a9d199b01442a72b66ac4f4d741e1ab13635626a6b20b8d64169ab13435625c6ac078a9cad1a8a5d3532686a2544d442e95395634e28869c4b0a9ca99a495634926c6924d0d249715394a347468685168d09269a2134342282684134a9ca319ab5a3354bc67a930cf49219aa5233526266a4b4ce49019a92533507a66c918cd41e1539363322d0664560a9c2f99716c32e09865c0b0a9c2d99613431e2b463c558ca49a18f14a31e28c64c0f0c789b18f05631e07c63c0f4c781718f02631e03c63c074a9c2d18e1582a70ae5eb178c651c17ab493170705ead04bd524989a4c3132485ea904bd4ae97a95130f0905ea534c352817a9452f50b45ea144c241217a84a3070785ea124c10169820252f50905ea118c040e17a8412fe0885fc090bd41d17e3482f506c5ec960bd92417b93c2f70285ec500bd4131538562f30b85d2590bc42a17485c2e90985d20f0bb42a1748342eb0a85d20b0ba40e1538532e62b05cc520a9c2797202c2a708654e0bcb552d16aa562df0705aa938b552116aa3e2d54645aa568b54ab16a85a2d50ac5aa128b542315382e2d22785a40b0a9c159538272c04b4580958b00ad165a502cb0a0580558b241c16014e2c02845804f8b009916005a2c22a0584140b002b1600222a704c57c0b0adc9a15b86c2bb04856e190ae41215b85c2b705854e08ca9c0f95815a2b00b4564120ac02b15801d2a703c55c4d0aa0ad1541562a825c550168aa4221540562a703a00208ca90aa1520582616be5444d0985ad94f96c29f0c04c2d5ca65ae14ca382994685324d0a641c130b532970b04c297ca540c130a5b2614ae51cd90a38ae14714c28e28851c06098529930a3f28b0304c28eca2420130a3728668850c06098519940a5d2814a2502524a04a093095627a6b44f4d589e92d13d25627a2724f44c49849f139b5a2736ac4e69689cd2b1399292732424c24d89acab13593e26b26c4dc0909ac1f13582626b02a4c21689a52e13115626226c4c41689942213105626204c4c40549841900081f25c4904b89109702412e0441ba8b64b05209602412c0441ba8a64a85609502c12a0541ba6be4a20e09441a0dd35b24c4d8498980930361260601ba6ae48ad709151c122a3424527048a0e09141a0dd353241290482120904220dd34f23c4704788d08f01c11e0341ba68637497c6e92d8dd2572354b846a9308d5220dd2531ba49e37490c6e91f8dd23b1ba46e45cd106e91991603c1ba2b64500b88a0169140251ba2b444a5448942e8dd15622307837454c8841e0dd13b21f0783744cc870ab10e0151ba25c4325a0864ac0dd05f2152d842a0d0854160dd05b20d2ac41a4b88341f10683620d04a41c4908340e8dd05a20b2b037415c7ee2f0fda5d1fb4a23f65347eca28fd85a1fb0943f61248000e9000151fb0903f61187ec208fe0441fb03c3741587e42e0fa9641f50683ec5507d4160dd0531ba09e3e40b06e8218dd03f1e64b43cc9587989e8f31351e60b43d45107982b0f30391e60623cc0786e81f0f094c1e10683c44f0784160dd03b1d82b43bc170760ab0ec05a1db0903b0158760128ec01d1ba0743740dc735ad0e6b561cd47c39a4b4734928e685a1cd0ac39a0a4734108dd0361cb0783905107201a0e402c1ba0663785686f0ab0de12e1bc0b43841206f02b0de03d1bf0783780946f4120de01d1ba0643740780040d8dba581b70b02e8d7c6d51c0ba35b1b34c02e8d5c6b5ae0d6a381ad27035a4d06b41c0ba3531aa27c3544d85d12d0d1b5e1a669834c8d068da90d195a1a32ac2e88e8669af0cfb4c19f468334d48668ad0cd15619a25c3344885d1190cb2681964b032c1605d0af8ca13c1742b6322960644300ba15718a4c8314570628a60c514418a2783140605d0a98c2a4818548030a8e06141c0ba13f1832782e84ec5f9200bf23817e4602fc1005d09b8bda4417b2782e84cc5d52d0baa3a1754642ea0b45d40f0ba05a00102e2d89205b1220b614816e0782dc0d05b0240b60440028b62d449059ca40b384816708800514c594920b11581620b02c4150009af8af83815f068004d6c565360aca601592c02b21b0564300013571526b82a48e05491a0a91381520702a40d0009a98a812414c29029c150530240a604400269e28c8e05191a0a313814607028c0d0009a18a20540024be00496c5043600125713d4b827a9304f52200125300249e00490c4e41a00123f00247626c1300091b89a3440024662644d0008ad89413e12825a25c0b04a09309412512a03c2540744a09209401e0022b424c49048d2889195d1230ba0045584809a09012c0022a623655846c9f08d92611b2480045284649a08a45a117248228904450a688a04d00228c22457043d2b08792510f04a0044f84309a08612c0022762144d0008998839241070281fa5683f4ab07e92d1030581fa4983f49287f81e0ff03a1fa4903f40b0011320f04b41e08c83c0af07b94c0f72681e05483c09d07a1200f026c1e00b43c4a307802c00224c1da5a03b4ac00105f0e92d81d20f03a41600105b0e72481a8568350ab0721240d42941a85183509f0701240d42641bc0b03509306a0560d407c1b20c03641006a0360d405c1a80b43500f06a01d0020b41a45600082b85345e0cf27014cd243341c0533410a64ba14c9443242405324d0c72a014c914298a486194c0c326814c5042982d0530510bf02814c1282f4160530490ba03a174054298240530460b703814c1042d02205a0140a6074164d202981b0581440a605c15a1102b40a0530220a72b014e5202a01e0540240a708014c0580082b05205c09a2c81441502682e04d04c09f0a81341102681e04e05409a0581340700082984b95809729000413c254160010430932800040fc209ad04135608f070104d38209a104125a0824ac1044e42089884105a0820ac104128208230410390820621040a40081f03e94c07d0780fa0b01f40e00103b0702b40e05581c09f0381320700b40ec1201c02b03803607005c0e00b41c00f03801d0020740da5001b4980010370466b40d4140119ab02325a0662a00cc1401192b03203804649c08c9081191f02313d04626a0bc0601189482e23404624208c1681612802c1500460ac08c0c81181882984a05308c08c0c01181702782c04f03808c0a41341e02302204604208e12811c2302382e04705a08c0800081b02203c03b2880761b01041a01d86403f0680761700ec1e01d82c03b0380040cc064ad00c95601929406c130064a300c85d0330a80321680c42400c8560190aa0561280ac2301583a02b06c0321500a42a00c84d0260b804c1500642280c83e0220a80441300641e80c82e01e0a803c1300641680c81e01a0a80341300640e80103200203e01c5680382d00a04800e0ac01c0f80381d00703600e06401c0740080f0061240032b400655800c9f0039240070280064c800c2d0020440030ac0040740040980001f 12 11
set_option maxHeartbeats 0 in
theorem rc_52 : dagCheckRootsV4 m_52 g_52 ep_52 3654 bds_52 (dagTraceF m_52 s_52 8 f_52) (cur_52 0) s_52 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_0 : treeBlockF 0 32 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_1 : treeBlockF 32 64 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_2 : treeBlockF 64 96 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_3 : treeBlockF 96 128 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_4 : treeBlockF 128 160 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_5 : treeBlockF 160 192 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_6 : treeBlockF 192 224 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_7 : treeBlockF 224 256 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_8 : treeBlockF 256 288 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_9 : treeBlockF 288 320 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_10 : treeBlockF 320 352 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_11 : treeBlockF 352 384 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_12 : treeBlockF 384 416 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_13 : treeBlockF 416 448 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_14 : treeBlockF 448 480 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_15 : treeBlockF 480 512 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_16 : treeBlockF 512 544 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_17 : treeBlockF 544 576 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_18 : treeBlockF 576 608 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_19 : treeBlockF 608 640 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_20 : treeBlockF 640 672 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_21 : treeBlockF 672 704 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_22 : treeBlockF 704 736 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_23 : treeBlockF 736 768 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_24 : treeBlockF 768 800 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_25 : treeBlockF 800 832 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_26 : treeBlockF 832 864 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_27 : treeBlockF 864 896 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_28 : treeBlockF 896 928 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_29 : treeBlockF 928 960 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_30 : treeBlockF 960 992 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_31 : treeBlockF 992 1024 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_32 : treeBlockF 1024 1056 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_33 : treeBlockF 1056 1088 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_34 : treeBlockF 1088 1120 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_35 : treeBlockF 1120 1152 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_36 : treeBlockF 1152 1184 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_37 : treeBlockF 1184 1216 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_38 : treeBlockF 1216 1248 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_39 : treeBlockF 1248 1280 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_40 : treeBlockF 1280 1312 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_41 : treeBlockF 1312 1344 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_42 : treeBlockF 1344 1376 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_43 : treeBlockF 1376 1408 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_44 : treeBlockF 1408 1440 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_45 : treeBlockF 1440 1472 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_46 : treeBlockF 1472 1504 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_47 : treeBlockF 1504 1536 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_48 : treeBlockF 1536 1568 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_49 : treeBlockF 1568 1600 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_50 : treeBlockF 1600 1632 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_51 : treeBlockF 1632 1664 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_52 : treeBlockF 1664 1696 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_53 : treeBlockF 1696 1728 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_54 : treeBlockF 1728 1760 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_55 : treeBlockF 1760 1792 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_56 : treeBlockF 1792 1824 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_57 : treeBlockF 1824 1856 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_58 : treeBlockF 1856 1888 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_59 : treeBlockF 1888 1920 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_60 : treeBlockF 1920 1952 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_61 : treeBlockF 1952 1984 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_62 : treeBlockF 1984 2016 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_63 : treeBlockF 2016 2048 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_64 : treeBlockF 2048 2080 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_65 : treeBlockF 2080 2112 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_66 : treeBlockF 2112 2144 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_67 : treeBlockF 2144 2176 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_68 : treeBlockF 2176 2208 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_69 : treeBlockF 2208 2240 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_70 : treeBlockF 2240 2272 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_71 : treeBlockF 2272 2304 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_72 : treeBlockF 2304 2336 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_73 : treeBlockF 2336 2368 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_74 : treeBlockF 2368 2400 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_75 : treeBlockF 2400 2432 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_76 : treeBlockF 2432 2464 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_77 : treeBlockF 2464 2496 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_78 : treeBlockF 2496 2528 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_79 : treeBlockF 2528 2560 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_80 : treeBlockF 2560 2592 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_81 : treeBlockF 2592 2624 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_82 : treeBlockF 2624 2656 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_83 : treeBlockF 2656 2688 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_84 : treeBlockF 2688 2720 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_85 : treeBlockF 2720 2752 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_86 : treeBlockF 2752 2784 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_87 : treeBlockF 2784 2816 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_88 : treeBlockF 2816 2848 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_89 : treeBlockF 2848 2880 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_90 : treeBlockF 2880 2912 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_91 : treeBlockF 2912 2944 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_92 : treeBlockF 2944 2976 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_93 : treeBlockF 2976 3008 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_94 : treeBlockF 3008 3040 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_95 : treeBlockF 3040 3072 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_96 : treeBlockF 3072 3104 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_97 : treeBlockF 3104 3136 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_98 : treeBlockF 3136 3168 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_99 : treeBlockF 3168 3200 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_100 : treeBlockF 3200 3232 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_101 : treeBlockF 3232 3264 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_102 : treeBlockF 3264 3296 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_103 : treeBlockF 3296 3328 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_104 : treeBlockF 3328 3360 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_105 : treeBlockF 3360 3392 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_106 : treeBlockF 3392 3424 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_107 : treeBlockF 3424 3456 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_108 : treeBlockF 3456 3488 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_109 : treeBlockF 3488 3520 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_110 : treeBlockF 3520 3552 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_111 : treeBlockF 3552 3584 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_112 : treeBlockF 3584 3616 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_113 : treeBlockF 3616 3648 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_114 : treeBlockF 3648 3654 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) = true := by decide +kernel
theorem nj_52_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_52_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_52_1 h1 h2)
theorem nj_52_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_1 (fun _ h1 h2 => treeBlockF_at nb_52_2 h1 h2)
theorem nj_52_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_2 (fun _ h1 h2 => treeBlockF_at nb_52_3 h1 h2)
theorem nj_52_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_3 (fun _ h1 h2 => treeBlockF_at nb_52_4 h1 h2)
theorem nj_52_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_4 (fun _ h1 h2 => treeBlockF_at nb_52_5 h1 h2)
theorem nj_52_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_5 (fun _ h1 h2 => treeBlockF_at nb_52_6 h1 h2)
theorem nj_52_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_6 (fun _ h1 h2 => treeBlockF_at nb_52_7 h1 h2)
theorem nj_52_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_7 (fun _ h1 h2 => treeBlockF_at nb_52_8 h1 h2)
theorem nj_52_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_8 (fun _ h1 h2 => treeBlockF_at nb_52_9 h1 h2)
theorem nj_52_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_9 (fun _ h1 h2 => treeBlockF_at nb_52_10 h1 h2)
theorem nj_52_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_10 (fun _ h1 h2 => treeBlockF_at nb_52_11 h1 h2)
theorem nj_52_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_11 (fun _ h1 h2 => treeBlockF_at nb_52_12 h1 h2)
theorem nj_52_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_12 (fun _ h1 h2 => treeBlockF_at nb_52_13 h1 h2)
theorem nj_52_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_13 (fun _ h1 h2 => treeBlockF_at nb_52_14 h1 h2)
theorem nj_52_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_14 (fun _ h1 h2 => treeBlockF_at nb_52_15 h1 h2)
theorem nj_52_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_15 (fun _ h1 h2 => treeBlockF_at nb_52_16 h1 h2)
theorem nj_52_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_16 (fun _ h1 h2 => treeBlockF_at nb_52_17 h1 h2)
theorem nj_52_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_17 (fun _ h1 h2 => treeBlockF_at nb_52_18 h1 h2)
theorem nj_52_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_18 (fun _ h1 h2 => treeBlockF_at nb_52_19 h1 h2)
theorem nj_52_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_19 (fun _ h1 h2 => treeBlockF_at nb_52_20 h1 h2)
theorem nj_52_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_20 (fun _ h1 h2 => treeBlockF_at nb_52_21 h1 h2)
theorem nj_52_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_21 (fun _ h1 h2 => treeBlockF_at nb_52_22 h1 h2)
theorem nj_52_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_22 (fun _ h1 h2 => treeBlockF_at nb_52_23 h1 h2)
theorem nj_52_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_23 (fun _ h1 h2 => treeBlockF_at nb_52_24 h1 h2)
theorem nj_52_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_24 (fun _ h1 h2 => treeBlockF_at nb_52_25 h1 h2)
theorem nj_52_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_25 (fun _ h1 h2 => treeBlockF_at nb_52_26 h1 h2)
theorem nj_52_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_26 (fun _ h1 h2 => treeBlockF_at nb_52_27 h1 h2)
theorem nj_52_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_27 (fun _ h1 h2 => treeBlockF_at nb_52_28 h1 h2)
theorem nj_52_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_28 (fun _ h1 h2 => treeBlockF_at nb_52_29 h1 h2)
theorem nj_52_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_29 (fun _ h1 h2 => treeBlockF_at nb_52_30 h1 h2)
theorem nj_52_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_30 (fun _ h1 h2 => treeBlockF_at nb_52_31 h1 h2)
theorem nj_52_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_31 (fun _ h1 h2 => treeBlockF_at nb_52_32 h1 h2)
theorem nj_52_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_32 (fun _ h1 h2 => treeBlockF_at nb_52_33 h1 h2)
theorem nj_52_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_33 (fun _ h1 h2 => treeBlockF_at nb_52_34 h1 h2)
theorem nj_52_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_34 (fun _ h1 h2 => treeBlockF_at nb_52_35 h1 h2)
theorem nj_52_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_35 (fun _ h1 h2 => treeBlockF_at nb_52_36 h1 h2)
theorem nj_52_37 : ∀ i, 0 ≤ i → i < 1216 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_36 (fun _ h1 h2 => treeBlockF_at nb_52_37 h1 h2)
theorem nj_52_38 : ∀ i, 0 ≤ i → i < 1248 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_37 (fun _ h1 h2 => treeBlockF_at nb_52_38 h1 h2)
theorem nj_52_39 : ∀ i, 0 ≤ i → i < 1280 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_38 (fun _ h1 h2 => treeBlockF_at nb_52_39 h1 h2)
theorem nj_52_40 : ∀ i, 0 ≤ i → i < 1312 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_39 (fun _ h1 h2 => treeBlockF_at nb_52_40 h1 h2)
theorem nj_52_41 : ∀ i, 0 ≤ i → i < 1344 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_40 (fun _ h1 h2 => treeBlockF_at nb_52_41 h1 h2)
theorem nj_52_42 : ∀ i, 0 ≤ i → i < 1376 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_41 (fun _ h1 h2 => treeBlockF_at nb_52_42 h1 h2)
theorem nj_52_43 : ∀ i, 0 ≤ i → i < 1408 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_42 (fun _ h1 h2 => treeBlockF_at nb_52_43 h1 h2)
theorem nj_52_44 : ∀ i, 0 ≤ i → i < 1440 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_43 (fun _ h1 h2 => treeBlockF_at nb_52_44 h1 h2)
theorem nj_52_45 : ∀ i, 0 ≤ i → i < 1472 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_44 (fun _ h1 h2 => treeBlockF_at nb_52_45 h1 h2)
theorem nj_52_46 : ∀ i, 0 ≤ i → i < 1504 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_45 (fun _ h1 h2 => treeBlockF_at nb_52_46 h1 h2)
theorem nj_52_47 : ∀ i, 0 ≤ i → i < 1536 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_46 (fun _ h1 h2 => treeBlockF_at nb_52_47 h1 h2)
theorem nj_52_48 : ∀ i, 0 ≤ i → i < 1568 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_47 (fun _ h1 h2 => treeBlockF_at nb_52_48 h1 h2)
theorem nj_52_49 : ∀ i, 0 ≤ i → i < 1600 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_48 (fun _ h1 h2 => treeBlockF_at nb_52_49 h1 h2)
theorem nj_52_50 : ∀ i, 0 ≤ i → i < 1632 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_49 (fun _ h1 h2 => treeBlockF_at nb_52_50 h1 h2)
theorem nj_52_51 : ∀ i, 0 ≤ i → i < 1664 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_50 (fun _ h1 h2 => treeBlockF_at nb_52_51 h1 h2)
theorem nj_52_52 : ∀ i, 0 ≤ i → i < 1696 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_51 (fun _ h1 h2 => treeBlockF_at nb_52_52 h1 h2)
theorem nj_52_53 : ∀ i, 0 ≤ i → i < 1728 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_52 (fun _ h1 h2 => treeBlockF_at nb_52_53 h1 h2)
theorem nj_52_54 : ∀ i, 0 ≤ i → i < 1760 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_53 (fun _ h1 h2 => treeBlockF_at nb_52_54 h1 h2)
theorem nj_52_55 : ∀ i, 0 ≤ i → i < 1792 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_54 (fun _ h1 h2 => treeBlockF_at nb_52_55 h1 h2)
theorem nj_52_56 : ∀ i, 0 ≤ i → i < 1824 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_55 (fun _ h1 h2 => treeBlockF_at nb_52_56 h1 h2)
theorem nj_52_57 : ∀ i, 0 ≤ i → i < 1856 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_56 (fun _ h1 h2 => treeBlockF_at nb_52_57 h1 h2)
theorem nj_52_58 : ∀ i, 0 ≤ i → i < 1888 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_57 (fun _ h1 h2 => treeBlockF_at nb_52_58 h1 h2)
theorem nj_52_59 : ∀ i, 0 ≤ i → i < 1920 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_58 (fun _ h1 h2 => treeBlockF_at nb_52_59 h1 h2)
theorem nj_52_60 : ∀ i, 0 ≤ i → i < 1952 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_59 (fun _ h1 h2 => treeBlockF_at nb_52_60 h1 h2)
theorem nj_52_61 : ∀ i, 0 ≤ i → i < 1984 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_60 (fun _ h1 h2 => treeBlockF_at nb_52_61 h1 h2)
theorem nj_52_62 : ∀ i, 0 ≤ i → i < 2016 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_61 (fun _ h1 h2 => treeBlockF_at nb_52_62 h1 h2)
theorem nj_52_63 : ∀ i, 0 ≤ i → i < 2048 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_62 (fun _ h1 h2 => treeBlockF_at nb_52_63 h1 h2)
theorem nj_52_64 : ∀ i, 0 ≤ i → i < 2080 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_63 (fun _ h1 h2 => treeBlockF_at nb_52_64 h1 h2)
theorem nj_52_65 : ∀ i, 0 ≤ i → i < 2112 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_64 (fun _ h1 h2 => treeBlockF_at nb_52_65 h1 h2)
theorem nj_52_66 : ∀ i, 0 ≤ i → i < 2144 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_65 (fun _ h1 h2 => treeBlockF_at nb_52_66 h1 h2)
theorem nj_52_67 : ∀ i, 0 ≤ i → i < 2176 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_66 (fun _ h1 h2 => treeBlockF_at nb_52_67 h1 h2)
theorem nj_52_68 : ∀ i, 0 ≤ i → i < 2208 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_67 (fun _ h1 h2 => treeBlockF_at nb_52_68 h1 h2)
theorem nj_52_69 : ∀ i, 0 ≤ i → i < 2240 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_68 (fun _ h1 h2 => treeBlockF_at nb_52_69 h1 h2)
theorem nj_52_70 : ∀ i, 0 ≤ i → i < 2272 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_69 (fun _ h1 h2 => treeBlockF_at nb_52_70 h1 h2)
theorem nj_52_71 : ∀ i, 0 ≤ i → i < 2304 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_70 (fun _ h1 h2 => treeBlockF_at nb_52_71 h1 h2)
theorem nj_52_72 : ∀ i, 0 ≤ i → i < 2336 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_71 (fun _ h1 h2 => treeBlockF_at nb_52_72 h1 h2)
theorem nj_52_73 : ∀ i, 0 ≤ i → i < 2368 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_72 (fun _ h1 h2 => treeBlockF_at nb_52_73 h1 h2)
theorem nj_52_74 : ∀ i, 0 ≤ i → i < 2400 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_73 (fun _ h1 h2 => treeBlockF_at nb_52_74 h1 h2)
theorem nj_52_75 : ∀ i, 0 ≤ i → i < 2432 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_74 (fun _ h1 h2 => treeBlockF_at nb_52_75 h1 h2)
theorem nj_52_76 : ∀ i, 0 ≤ i → i < 2464 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_75 (fun _ h1 h2 => treeBlockF_at nb_52_76 h1 h2)
theorem nj_52_77 : ∀ i, 0 ≤ i → i < 2496 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_76 (fun _ h1 h2 => treeBlockF_at nb_52_77 h1 h2)
theorem nj_52_78 : ∀ i, 0 ≤ i → i < 2528 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_77 (fun _ h1 h2 => treeBlockF_at nb_52_78 h1 h2)
theorem nj_52_79 : ∀ i, 0 ≤ i → i < 2560 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_78 (fun _ h1 h2 => treeBlockF_at nb_52_79 h1 h2)
theorem nj_52_80 : ∀ i, 0 ≤ i → i < 2592 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_79 (fun _ h1 h2 => treeBlockF_at nb_52_80 h1 h2)
theorem nj_52_81 : ∀ i, 0 ≤ i → i < 2624 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_80 (fun _ h1 h2 => treeBlockF_at nb_52_81 h1 h2)
theorem nj_52_82 : ∀ i, 0 ≤ i → i < 2656 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_81 (fun _ h1 h2 => treeBlockF_at nb_52_82 h1 h2)
theorem nj_52_83 : ∀ i, 0 ≤ i → i < 2688 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_82 (fun _ h1 h2 => treeBlockF_at nb_52_83 h1 h2)
theorem nj_52_84 : ∀ i, 0 ≤ i → i < 2720 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_83 (fun _ h1 h2 => treeBlockF_at nb_52_84 h1 h2)
theorem nj_52_85 : ∀ i, 0 ≤ i → i < 2752 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_84 (fun _ h1 h2 => treeBlockF_at nb_52_85 h1 h2)
theorem nj_52_86 : ∀ i, 0 ≤ i → i < 2784 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_85 (fun _ h1 h2 => treeBlockF_at nb_52_86 h1 h2)
theorem nj_52_87 : ∀ i, 0 ≤ i → i < 2816 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_86 (fun _ h1 h2 => treeBlockF_at nb_52_87 h1 h2)
theorem nj_52_88 : ∀ i, 0 ≤ i → i < 2848 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_87 (fun _ h1 h2 => treeBlockF_at nb_52_88 h1 h2)
theorem nj_52_89 : ∀ i, 0 ≤ i → i < 2880 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_88 (fun _ h1 h2 => treeBlockF_at nb_52_89 h1 h2)
theorem nj_52_90 : ∀ i, 0 ≤ i → i < 2912 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_89 (fun _ h1 h2 => treeBlockF_at nb_52_90 h1 h2)
theorem nj_52_91 : ∀ i, 0 ≤ i → i < 2944 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_90 (fun _ h1 h2 => treeBlockF_at nb_52_91 h1 h2)
theorem nj_52_92 : ∀ i, 0 ≤ i → i < 2976 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_91 (fun _ h1 h2 => treeBlockF_at nb_52_92 h1 h2)
theorem nj_52_93 : ∀ i, 0 ≤ i → i < 3008 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_92 (fun _ h1 h2 => treeBlockF_at nb_52_93 h1 h2)
theorem nj_52_94 : ∀ i, 0 ≤ i → i < 3040 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_93 (fun _ h1 h2 => treeBlockF_at nb_52_94 h1 h2)
theorem nj_52_95 : ∀ i, 0 ≤ i → i < 3072 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_94 (fun _ h1 h2 => treeBlockF_at nb_52_95 h1 h2)
theorem nj_52_96 : ∀ i, 0 ≤ i → i < 3104 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_95 (fun _ h1 h2 => treeBlockF_at nb_52_96 h1 h2)
theorem nj_52_97 : ∀ i, 0 ≤ i → i < 3136 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_96 (fun _ h1 h2 => treeBlockF_at nb_52_97 h1 h2)
theorem nj_52_98 : ∀ i, 0 ≤ i → i < 3168 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_97 (fun _ h1 h2 => treeBlockF_at nb_52_98 h1 h2)
theorem nj_52_99 : ∀ i, 0 ≤ i → i < 3200 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_98 (fun _ h1 h2 => treeBlockF_at nb_52_99 h1 h2)
theorem nj_52_100 : ∀ i, 0 ≤ i → i < 3232 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_99 (fun _ h1 h2 => treeBlockF_at nb_52_100 h1 h2)
theorem nj_52_101 : ∀ i, 0 ≤ i → i < 3264 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_100 (fun _ h1 h2 => treeBlockF_at nb_52_101 h1 h2)
theorem nj_52_102 : ∀ i, 0 ≤ i → i < 3296 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_101 (fun _ h1 h2 => treeBlockF_at nb_52_102 h1 h2)
theorem nj_52_103 : ∀ i, 0 ≤ i → i < 3328 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_102 (fun _ h1 h2 => treeBlockF_at nb_52_103 h1 h2)
theorem nj_52_104 : ∀ i, 0 ≤ i → i < 3360 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_103 (fun _ h1 h2 => treeBlockF_at nb_52_104 h1 h2)
theorem nj_52_105 : ∀ i, 0 ≤ i → i < 3392 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_104 (fun _ h1 h2 => treeBlockF_at nb_52_105 h1 h2)
theorem nj_52_106 : ∀ i, 0 ≤ i → i < 3424 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_105 (fun _ h1 h2 => treeBlockF_at nb_52_106 h1 h2)
theorem nj_52_107 : ∀ i, 0 ≤ i → i < 3456 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_106 (fun _ h1 h2 => treeBlockF_at nb_52_107 h1 h2)
theorem nj_52_108 : ∀ i, 0 ≤ i → i < 3488 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_107 (fun _ h1 h2 => treeBlockF_at nb_52_108 h1 h2)
theorem nj_52_109 : ∀ i, 0 ≤ i → i < 3520 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_108 (fun _ h1 h2 => treeBlockF_at nb_52_109 h1 h2)
theorem nj_52_110 : ∀ i, 0 ≤ i → i < 3552 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_109 (fun _ h1 h2 => treeBlockF_at nb_52_110 h1 h2)
theorem nj_52_111 : ∀ i, 0 ≤ i → i < 3584 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_110 (fun _ h1 h2 => treeBlockF_at nb_52_111 h1 h2)
theorem nj_52_112 : ∀ i, 0 ≤ i → i < 3616 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_111 (fun _ h1 h2 => treeBlockF_at nb_52_112 h1 h2)
theorem nj_52_113 : ∀ i, 0 ≤ i → i < 3648 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_112 (fun _ h1 h2 => treeBlockF_at nb_52_113 h1 h2)
theorem nj_52_114 : ∀ i, 0 ≤ i → i < 3654 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := block_join nj_52_113 (fun _ h1 h2 => treeBlockF_at nb_52_114 h1 h2)
theorem nc_52 : ∀ i, 0 ≤ i → i < 3654 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 3654 (dagTraceF m_52 s_52 8 f_52) cur_52) i = true := nj_52_114
theorem lb_52 : LowerBin m_52 s_52 g_52 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_52 kn_52 sub_52 gl_52 rc_52 nc_52

def g_53 : Nat := 0x15171777157757ff
def ep_53 : Nat := 0x604088000002600000428800020060006200a8040606000400020010121222102202001514144415445400
theorem epk_53 : ep_53 = edgePack fullMask g_53 := by decide +kernel
def bds_53 : List (Nat × List Nat × Nat × Nat) := [(m_42, s_42, 8, g_42), (m_45, s_45, 8, g_45), (m_40, s_40, 8, g_40), (m_50, s_50, 8, g_50), (m_44, s_44, 8, g_44), (m_49, s_49, 8, g_49), (m_47, s_47, 7, g_47), (m_52, s_52, 9, g_52), (m_48, s_48, 7, g_48), (m_17, s_17, 7, g_17), (m_46, s_46, 7, g_46), (m_51, s_51, 8, g_51), (m_41, s_41, 6, g_41), (m_39, s_39, 6, g_39), (m_20, s_20, 7, g_20), (m_43, s_43, 6, g_43), (m_24, s_24, 5, g_24), (m_23, s_23, 5, g_23), (m_18, s_18, 5, g_18), (m_19, s_19, 5, g_19), (m_25, s_25, 5, g_25)]
theorem kn_53 : KnownBin bds_53 := by
  intro b hb; simp only [bds_53, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_42
  · exact lb_45
  · exact lb_40
  · exact lb_50
  · exact lb_44
  · exact lb_49
  · exact lb_47
  · exact lb_52
  · exact lb_48
  · exact lb_17
  · exact lb_46
  · exact lb_51
  · exact lb_41
  · exact lb_39
  · exact lb_20
  · exact lb_43
  · exact lb_24
  · exact lb_23
  · exact lb_18
  · exact lb_19
  · exact lb_25
theorem sub_53 : ∀ b ∈ bds_53, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_53, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_53 : ∀ b ∈ bds_53, canon b.1 g_53 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_53, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_53_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xa39d73a59e6421492eb8bcd309fb5f9b4bd24274daedc5ad9ef3b086b5b9aeaa59d3eeba4a6743bb27a5a4e323190eb2b6d64a394940091a1c1deac2dfbc40378711e0a67807ba4005e00001 0xb5bcad6e0b5b40c6f031b40c6b031a40c67031940c63031840c5f031740c5b0315c0c550314c9b6f1edb44b6b12da47b671ed944b6312d842b5f0ad6c2b570ad4c0b4f02d2c0b4702d0c1a6f069b40a6b029a40a67029940a63029841a5f0696c1a590295c1a53069440a4f0292c0a470290c1a3f068ec1a37068ccd96f1a5b4d96b225a4d9671a594d96322584295f0a56c29570a54c094f0252c09470250c493f264ec9937124cc192f064ac19270648c586f161b4386b0e1a458671619438630e184285f0a16c28570a14c084f0212c08470210c483f0e0ec58370e0cc182f060ac18270608c581f0e06c58170e04c0d6f035ac0d670358c2c6f131ac7c670b18c0c5f0316c0c570314c1b6f06dacab6a06d9c1b6606d8c0b5f02d780b5d02d5c1b5502d4c0b5206d3c1b4b06d1c1b430a9bc2a6e2a9acaa6a2a99de2660a98c2a620295c0a56069544a4f129389a4b269289a47269184a43129080a3f028f80a3d0a5bdc16b4259c29630257c095b0255c09531253c994b2651c4943064fc193b064dc19332a4bc692d2a4ac89292a49c69252a48c89210a1bc386b1619c28630217c085b0215c08531213c384b1611c3843060fc183b060dc1833160bc582d0e0ac38291609c58250e08c38211607c381b1605c38130b1e81c76031b80c6d071940c620adf82b7a0add82b7202d981b6512d789b5a26d584b5202d380b4d0a9f82a7d1a9d42a72029a80a66229689a561a8f48a391a8d48a310a5d86975025b8096a02598096212578795a1e558495206538194a0651819422a4f8893d2a4f0893a224e489382a4d889354e4d08932224c489300a4b8292d160f43839160d43831160743819160543811035bc0d6e035ac0d6a0b59c2d660358c0d62031bc0c6b031a80c670b1980c630317c8c5e031742b6f0adac2b670ad8c9b5f26d744b5b12d649b5726d544b5312d440b4f02d2c0b4702d0c1a6f0a9ac1a670a98c1a5f06974ca5b2a9641a5706954ca532a9440a4f0292c0a470290c1a3f268ec1a37128cc296f025ac29670a58c095f02574295b0a564095702554095302544094f0252c89490251c094302504493f224ec6937124cc692f064ac19272248c286f0a1ac28670a18c585f16174385b0e16458571615438530e144084f0212c08470210c483f0e0ec58370e0cc582f060ac18270e08c581f0e06c58170e04c2d6f035ac2d670358c2c6f0b1ac2c670b18c0c5f1316c9c570314c1b6f0adac1b670ad8c0b5f70d6c1b5702d4c1b4f3ad2c1b4712d0c2a6f0a9b82a6d0a99c6a650a98c2a620297c8a5b229686a57489580a531293c8a4b229286a47389184a431a8fc1a3b068dc8a330a59c29661a594095f02578895b2256889576c558095302548494f12538794b1e52889471e518494312508893f2a4f8193b064e81937064d88933224c8292f0a4b8292d0a1bc286b0a19c28630217c385b1615c08531213c384b1611c3843160fc183b060dc3833160bc382b1609c38231607c581d0e06c38191605c58150e04c3811035bc0d6e0b5ac2d6a0359c0d660358c0d62031bc0c6b031a80c670b1980c630315c6c56031542b6f0adac2b670ad8c9b5f26d744b5b12d649b5726d544b5312d440b4f02d2c0b4702d0c1a6f0a9ac1a670a98c1a5f06974ca5b2a9641a5706954ca532a9440a4f0292cca490291c0a43029041a3f268ec1a37128cc296f0a5ac09670a58c295f0a574095b02564095702554095302544094f02534094b0251c69450250c493f1a4ec6937124cc692f064ac19271a48c286f0a1ac28670a18c585f16174385b0e16458571615438530e144084f0212c08470210c483f0e0ec58370e0cc582f060ac18270e08c581f0e06c58170e04c2d6f1b5b82d6d1b1bd946d031ac0c691b19c6c650318c0c610b17c0c5b0b15c0c531adbc7b6d12dac4b691ad9c6b6512d8c4b610ad7c2b5b0ad5c2b5302d3c4b4b26d1c0b43069bc1a6d1a9ac6a690699c1a651a98caa610697c2a5b0695c2a530293d0a4b0691c0a43068fcea3b068dc4a330a5bc296e0a5b4295f0a578295b1a56429530a54829510253c694b5852869471a5180943124fc693b404e869371a4d849331a4bc192b0649c6923161bc586d0e1ac38691619c58650e18c38610a17c285b0a15c28530213c384b1611c0843120fc383b160dc3833160bc182b0609c38231607c381b1605c3813071f81c7d071d42c72031a80c66271681c5606dd81b7502db80b6a02d980b6212d787b5a1ed584b5206d382b4d0a9e82a76029b80a6d1a9940a621a8f48a391a8d48a310a5f8297a0a5d8297202598696512578895a26558495206538194a0651819422a4f8893d2a4f0893a224e489382a4d889354a4d08932224c48930024b8092d160f43839160d438311607438191605438110b5bc6d6e0b5b40c6f031ac0c690319c0c63031840c5f0316c0c570314c6b6f12dac6b6712d8c2b5f0ad6c2b570ad4c0b4f02d2c0b4702d0c1a6f1a9ac1a671a98c1a5f0a96c1a570a94c0a4f0292c0a470290c1a3f268ec1a37128cc696f1a5b8896d0a57c295e0a56c09570a54c29520251c09461a514493f224ec893a224dc9936124cc892f064ac19272248c586f0e1ac58670e18c285f0a16c28570a14c084f0212c08470210c483f0e0ec58370e0cc582f060ac18270e08c581f0e06c58170e04c2d6f235b82d6d031bc0c6d031ac0c690319c0c650318c0c610317c0c5d0316c0c57031540c5326dbc7b6d12dac4b691ed9c7b6512d8c4b610ad7c2b5b0ad5c2b5302d3c0b4b02d1c0b43069bc1a6d369acaa690699c1a653698caa610697c2a5b0695c2a530293c0a4b0291c0a43068fc9a3b068dc4a330a5bc296d025ac09690259c09650258c09610a57c295b2256409570a54c29510253c094b0251c0943124fc893b1a4dc49331a4bc192b0649c8923161bc586d0e1ac38691619c58650e18c38610a17c285b0a15c28530213c084b0211c0843120fc383b160dc3833160bc182b0609c38231607c381b1605c3813035bc0d6b0359c0d630b1bc4c6b1f19c2c630317c0c5b0315c0c5306dbd736b06d9c2b6302d7c0b5b02d5c0b5306d3c9b4b06d1c4b430a9bc8a6b229a86a67589982a630297c0a5e029740a571a9540a53029484a4f2292c6a471290c6a3f068ec1a37228cc296f0a5b8896b225a889675459829630a58809570255869551253c494e2252c894a2251c99461250c4942224fca93e064ec193a064dc1936224cc8932024bc092e024b4286f0e1ac58670a18c085f0216c08570214c484f0e12c58470e10c583f060ec18370e0cc582f0e0ac58270e08c581f16074381b0e06458171605438130e0440d6f035b40d6b0359c0d650358c2c670b1986c650317c0c5e0316c0c5a0315c0c560314c0c520adbc2b6b0ad9c2b6302d7c0b5b02d5c0b531ed3c7b4d12d2c4b4926d1c7b4512d0c4b41069bc2a6b0699c2a630297c0a5b0295c0a530693c1a4d3692caa490691c1a453690caa41068fc9a3b068dc4a330a5bc296d025ac29671a59429630257c095b0255c09530253c094d0a52c29490251c09450250c0941124fc693b1a4dc49331a4bc192b0649c69230a1bc286b0a19c28630217c085b0215c08531613c584d0e12c38491611c58450e10c3841120fc383b160dc3833160bc182b0609c38231607c381b1605c38130b5bc2d6e035ac2d670b58c2d62031bc0c6b0319c0c630317c6c5e031742b6f0adac2b670ad8c6b5f26d744b5b1ad5c6b5512d4c0b4f02d2c0b4702d0c1a6f0a9ac1a670a98c1a5f1a96c1a571a94c0a4f0292c0a470290c1a3f268ec1a37128cc29670a59869651a57c695e22574094f02538094b0251c094302508493f1e4ec8937124cc892f064ac19272248c286f0a1ac28670a18c585f0e16c58570e14c084f0212c08470210c483f0e0ec58370e0cc582f060ac18270e08c581f0e06c58170e04c2d6f0b5b86d6b4d5a86d671b5982d630b5880c6f031ac0c670318c0c5f1b1780c5d0adbc4b6b1ed9c2b631ad7c9b5d12d6c4b591ad5c6b5512d4c4b5102d3c0b4b02d1c0b43069bd0a6b0699c2a630697c1a5d1a96c6a590695c1a551a94caa510293c0a4b0291c0a43068fc9a3b068dc4a330a5bc696b485a869671a59829630257c095e02574094f02538094b1a5240943025080941124fc693b1a4dc49331a4bc192b0649c69230a1bc386b1619c28631617c585d0e16c38591615c58550e14c38510213c084b0211c0843120fc383b160dc3833160bc182b0609c38231607c381b1605c38130b5bc6d6e0b5b46c6f031ac6c670318c2c5f0316c2c570314c2b6f12dac4b6912d9c4b6312d842b5f0ad6c2b570ad4c0b4f12d2c4b4702d0c1a6f1a9ac1a671a98c1a5f0a96c1a570a94c0a4f2692c1a470290c1a3f128ec1a37128cc696f1a5b8896d0a57c295e0a56c29570a54c29520253c894b225288947265180943124dc49361a4d4892f064ac19272248c586f0e1ac58670e18c285f0a16c28570a14c084f0e12c58470210c483f0e0ec48370e0cc582f060ac18270e08c581f0e06c58170e04c2d6f035ac9d670358c2c6f131ac4c670b18c0c5f1316c4c570314c1b6f3adac1b670ad8c0b5f26d6c1b5702d4c1b4f12d2c1b4712d0c2a6f229ac8a6a1a99d02660a98c0a5f2296c6a570294c4a4f129384a4d1291c6a451290c4a421a8fc1a3b068dc8a330a5bc296e1e5ac796a2259c79660a58c29620257c095e2256c895a2255c99560254c09521251c49461a514893f2a4f8193b064e81937064d88933224c8492f124b8492d0a1bc386b1619c28630217c385b1615c08531213c384b1211c3843160fc183b060dc3833160bc382b1609c38231607c581d0e06c38191605c58150e04c38110b5bc0d6b0b59c0d630b1bc2c6e0b1ac2c670b18c2c620317c6c5b271686c571b1580c530adbc2b6b0ad9c2b6302d7c4b5b12d5c0b5312d3c6b4e12d341a6f0a9ac1a670a98c0a5f2696c1a570294c1a4f1a92c1a471a90c1a3f068f44a3b068dc1a35128cc29670a59869650257c895b2255c09531a53c694e22534493f124f8493b0a4dc4933124c8892f064ac19272248c286f0a1ac28670a18c085f0e16c58570214c584f0e12c58470e10c483f0e0ec48370e0cc582f060ac18270e08c581f0e06c58170e04c2d6f035ac9d670358c2c6f0b1b86c6b1f1a86c671b1982c630b1880c5f031786c5b271686c571b1580c53031482b6f12dac4b670ad8c0b5f12d6c4b5702d4c4b4f1ad384b4d069bcea6b0699c2a630297c9a5b0695c0a530693c1a4d1a92c6a490691c1a451a90caa41068fc1a3d128ec1a37068d44a330a5bc696b385a869671a59829630257c695b1a55c09531253c494e12534493f124f8493b1a4e44933124c849311a4bc192b0649c69230a1bc386b1619c28630217c385b1615c08531613c584d0e12c38491611c58450e10c3841120fc383b120dc3833160bc182b0609c38231607c381b1605c3813039f80e7d0b5f80d7d0b5b80d69035880d612f1f87c7d1f1f04c791f1d49c72131c44c70031749c5506df41b7906dd41b712e9f86a7d529f06a7a1a9e46a782e9d86a752e9d06a721a9c46a700a9b82a6a0a9982a62029780a5a029580a52129386a4a269184a42068f86a3d1a5f8697d1a5f069791a5d4b9721a5c48970064e81939064d86931064981925161f43879161d43871160b438291609438210b5bc6d6e0b5b4dc6f2f1b40c6b031a4dc672f1940c63031842c5f0316c2c570314cdb6f1edb44b6b12da47b671ed944b6312d842b5f0ad6c2b570ad4c0b4f12d2c9b4702d0c1a6f069b41a6b069a41a67069941a63069841a5f0696c1a590695c1a53069440a4f0692c1a470290c1a3f068ec1a37068cc196f065b4196b065a419670659429630a584295f0a574195b0a55c69550a54c094f1a52c69470250c493f1a4ec6937124cc192f064ac19270648c586f161b4386b0e1a458671619438630e184285f0a16c28570a14c084f0e12c58470210c483f0e0ec58370e0cc182f060ac18270608c581f0e06c58170e04c2d6f0b5b8cd6b2f5a8cd672f5982d630b5880c6f031ac0c670318c0c5f1b1780c5d0adbc4b6b1ed9c2b6326d7c9b5d12d6c4b5926d5c9b5512d4c4b5102d3c0b4b02d1c0b43069bc1a6b0699c1a630297c0a5d0696c1a590295c0a550294c0a510293c0a4b069240a470290c0a41068fc1a3b068dc1a330a5bc696b1a59c29630257c095d0256c09590655c19550254c09510253c094d0252c09471a5140943124fc693b1a4dc4933024bc192b0649c19230a1bc386b1619c28631617c585d0e16c38591615c58550e14c38510213c084b0211c0843120fc383b160dc3833060bc182b0609c18231607c381b1605c38130b5bc0d6b3159c0d630b1bc4c6b1f19c2c630317c4c5b2715c0c5306dbc1b6b06d9c1b6302d7c1b5b06d5c0b5306d3c1b4b06d1c1b430a9bc2a6e1a9ac6a6a1a99cb2660a98c2a620297c0a5e1a96c6a5a1a95ca2560294c0a521293c4a4e1a92c6a4a1a91cea461290c4a42068fc1a3e1a8f4296f1a5ac69670a58c095f1a56c69570254c494f1a52c69471250c193b064e81939064dc1936064cc69310649c192606494286f0e1ac58670a18c085f0e16c58570214c484f0e12c58470e10c183f060ec1837060cc582f160b4382b0e0a458271609438230e084581f0e06c58170e04c4d6c035b42d69035940d61031b40c69031940c6120db89b6d3edb04b6926d949b6212d844b60069b41a69069941a61065b419691a5941961161b43869161943861039f80e7d0b5f80d7d0b5b80d69035880d612f1f87c7d1f1f04c791f1d49c72131c44c70031749c5506df81b7d06df01b7906dd4ab7206dc4ab702e9f86a7d1a9f08a791a9d48a72229c48a701a8f41a3a068d81a352e5f8897d1c5f0897a225e489782e5d889752e5d08972225c489700a5b8296d0a5b0296a0a598896536590296202578095d02570095a02558895532550095212538894d12530894a2651889450c5104942064f8693d064b8192d161f43879161d438711607438191605438110b5bc8d6e0b5b4dc6f2f1b40c6b031a4dc672f1940c63031842c5f0b1740c5b0b15cdc550314cdb6f1edb44b6b12da47b671ed944b6312d842b5f0ad6c2b570ad4c0b4f12d2c9b4702d0c1a6f069b41a6b069a41a67069941a63069841a5f0696c1a590695c1a53069440a4f0692c1a470290c1a3f068ec1a37068cc296f0a5b4196b065a4196706594196306584295f0a56c89590655c29530a544094f2252c69470250c493f224ec6937124cc192f064ac19270648c586f161b4386b0e1a458671619438630e184285f0a174285b0a15c58550a14c084f0e12c58470210c483f0e0ec58370e0cc182f060ac18270608c581f0e06c58170e04c2d6f0b5b8cd6b2f5a8cd672f5982d630b5880c6f031ac0c6a0319ccc660318c0c5f231780c5d0adbc4b6b1ed9c2b6326d7c9b5d12d6c4b5926d5c9b5512d4c4b5102d3c0b4b02d1c0b43069bc1a6b0699c1a630297c0a5d0696c1a590295c0a550294c0a510293c0a4b069240a470290c0a41068fc1a3b068dc1a330a5bc896b1a59c29630257c095d0656c19590255c09550254c09510253c094b2252409470250c0941124fc893b1a4dc4933064bc192b0649c09230a1bc386b1619c28631617c585d0e16c38591615c58550e14c38510213c084d0212c0847161140843120fc383b160dc3833060bc182b0609c18231607c381b1605c3813035b80d6d0b1b80c6d0b1780c59031480c512edb8fb6d3edb0bb691ed94bb6246d851b6002d34fb45069b41a69069941a611a5b489691a5948961161b438691619438610b17c0c5b0d15c0c530ad7d1b5b1ed5c2b5302d3d1b4b3ed1c0b430697c1a5b0695c1a530293c1a4b0691c0a43068fc1a3b068dc1a330a57c895b1a55c29530253c894b1a51c0943124fc193b064dc1933064bc192b0649c19230a17c385b1615c28530213c384b1611c0843160fc383b160dc3833060bc182b0609c18231607c381b1605c38130b5bc0d6b1959c0d630b1bc4c6b1f19c2c630317c4c5b2715c0c5306dbc1b6b06d9c1b6302d7c1b5b06d5c0b5306d3c1b4b06d1c1b430a9bc8a6b1a99c2a630297c8a5b1a95c0a531293c8a4b1a91c4a43068fc6a3d068ec1a3a068dc1a36068d4296f0a5b8896b225a889671459829630a588095f02578895b22568895710558095302548494f12538894d12530894b2252889473a518894508510494312508193f064f8693d064bc192e064b4286f0e1ac58670a18c085f0e16c58570214c484f0e12c58470e10c183f060ec1837060cc582f0e0ac58270e08c581f16074381b0e06458171605438130e0442c5f0316e14570314c2b5f12d6c7b570ad4c0b4f12d2c9b4702d0c1a5f7c96c1a570a94c0a4f7492c1a470290c1a3f3a8ec1a37128cc295f6856d81570a54c094f5052d11470250c493f3c4ecd137124cc912f064ac19270448c285f0e16c58570a14c084f0e12c58470210c483f0e0ec58370e0cc582f060ac18270e08c581f0e06c58170e04c003f 19 524287 7 127 11 2047 18 262143
def cc_53_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x1a9ada758069 0xd6f035b80d6d031bc2c6e031b40c5f0b1780c5b031640c53031480c5126dbcbb6e1edb47b6c12dac4b691ed9c7b6512d8c9b6212d844b600ad7c2b5b0ad5c2b5302d3c0b4d02d2c0b4726d140b43069bc1a6d2e9acaa690699c1a652e98caa610697c2a5b0695c2a530293c0a4b0291c0a43068fc9a3b068dc4a332e5bc696d2e5ac89692e59c69652e58c89610a57c295b0a55c29530253c094b0251c0943124fc993b264dc4933304bc192b0649c6123161bc586d0e1ac38691619c58650e18c38610a17c285b0a15c28530213c084b0211c0843120fc383b160dc3833160bc182b0609c38231607c381b1605c3813035bc0d6e035ac0d6a0759c1d660358c0d62031bc0c6b031a80c670b1980c630317cac5e031742b6f0adac2b670ad8c9b5f26d744b5b12d649b5726d544b5312d440b4f02d2c0b4702d0c1a6f029ac1a670698c0a5f029741a5b069640a57029540a53029440a4f0292c1a490291c0a43029041a3f068ec1a37068cc296f0a5ac29670a58cc95f1a574c95b22564c9571a554c95322544094f0252c09470250c493f264ec9937124cc192f064ac19270648c286f0a1ac28670a18c585f16174385b0e16458571615438530e144084f0212c08470210c483f0e0ec58370e0cc182f060ac18270608c581f0e06c58170e04c2d6f035ac2d670358c2c6f0b1ac2c670b18c0c5f1316c9c570314c1b6f06db81b6d06d9c1b6506d8c2b6202d7c1b5b2ad681b5706d580b5306d3c1b4b2ad281b4706d181b430699c1a66069940a5f02978aa5b2a968aa57809580a53029484a4f129387a4b1e928aa471e9184a43129081a3f068f82a3d0a5bc296b0a59c29630257d715b4255c09531253ce94b3a51c4943064fc193b064dc19332a4bc692d2a4ac89292a49c69252a48c89210a1bc286b0a19c28630217c385b1615c08531213c384b1611c3843060fc183b060dc1833160bc582d0e0ac38291609c58250e08c38211607c381b1605c3813 15 32767 7 127 11 2047 18 262143
def cur_53 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_53_1 (Nat.sub p 32)) (cc_53_0 p) (Nat.blt p 32)
def f_53 : Nat → Nat × Nat := unpackForestF 0x18af0256052dbc9981496db5b6cab0256d98da095755b5aa99952cc094b4ab5245a8128e8266049d9c5a8126e5567293314958125e436e1cbe0559c22cc11560e2b845101246003f 6 11
set_option maxHeartbeats 0 in
theorem rc_53 : dagCheckRootsV4 fullMask g_53 ep_53 34 bds_53 (dagTraceF fullMask rootStock 10 f_53) (cur_53 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_53_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_53 ep_53 bds_53 34 (dagTraceF fullMask rootStock 10 f_53) cur_53) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_53_1 : treeBlockF 32 34 (dagCheckNodeV4 fullMask g_53 ep_53 bds_53 34 (dagTraceF fullMask rootStock 10 f_53) cur_53) = true := by decide +kernel
theorem nj_53_1 : ∀ i, 0 ≤ i → i < 34 → (dagCheckNodeV4 fullMask g_53 ep_53 bds_53 34 (dagTraceF fullMask rootStock 10 f_53) cur_53) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_53_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_53_1 h1 h2)
theorem nc_53 : ∀ i, 0 ≤ i → i < 34 → (dagCheckNodeV4 fullMask g_53 ep_53 bds_53 34 (dagTraceF fullMask rootStock 10 f_53) cur_53) i = true := nj_53_1
theorem lb_53 : LowerBin fullMask rootStock g_53 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_53 kn_53 sub_53 gl_53 rc_53 nc_53

def wg : List Gate := [⟨GateOp.and, [4, 5]⟩, ⟨GateOp.or, [5, 4]⟩, ⟨GateOp.or, [1, 4]⟩, ⟨GateOp.or, [6, 3]⟩, ⟨GateOp.and, [3, 8]⟩, ⟨GateOp.and, [2, 9]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.and, [1, 7]⟩, ⟨GateOp.and, [11, 13]⟩, ⟨GateOp.or, [14, 0]⟩, ⟨GateOp.or, [13, 12]⟩, ⟨GateOp.and, [15, 16]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (3941132424 * 2 ^ 32 + 3934824448) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (3941132424 * 2 ^ 32 + 3934824448)) (12 - 1) := by
  rw [show canon fullMask (3941132424 * 2 ^ 32 + 3934824448) = g_53 by decide]
  exact lb_53

end PEqualNP.Outside.L_meta_93308

theorem PEqualNP.Outside.L_meta_93308 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132424 * 2 ^ 32 + 3934824448) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132424 * 2 ^ 32 + 3934824448) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_93308.table2_from_lowerBin (3941132424 * 2 ^ 32 + 3934824448) 12 PEqualNP.Outside.L_meta_93308.root_lb PEqualNP.Outside.L_meta_93308.wg 17 rfl PEqualNP.Outside.L_meta_93308.wfits PEqualNP.Outside.L_meta_93308.weval
