import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128132__k11_aux

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

-- Backward extraction: NatReach d roots p bank + Avail d bank T -> RunD d (T &&& d) s ws!
theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

-- Essential variable lemma + lower_slice + lower_base + lower_iso!
theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

-- moveBits & lower_iso!
def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

-- lower_slice!
def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

-- poolCut (compact 52-bit hint!) + covers + eval6 + bar!
def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

-- covers, eval6, hw256, hk, bsr, bar, bar_all!
def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

-- Fast bitmask-decorated covers (150x faster than per-pair testBit!)
def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let x := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519 +
            (((w >>> 64) &&& 4294967295) ^^^ seed) * 3266489917 +
            (((w >>> 96) &&& 4294967295) ^^^ seed) * 668265263 +
            (((w >>> 128) &&& 4294967295) ^^^ seed) * 374761393 +
            (((w >>> 160) &&& 4294967295) ^^^ seed) * 1274126177 +
            (((w >>> 192) &&& 4294967295) ^^^ seed) * 2869860233 +
            (((w >>> 224) &&& 4294967295) ^^^ seed) * 1640531527) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

-- Bridge: HasCircuitSize 8 fG s -> Lower mask256 xs256 (enc256 fG) lb -> lb <= s!
def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    -- Use gvN_step directly on roots=roots:
    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs256 : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

def pt8 (r : Nat) : Fin 8 → Bool := fun i => r.testBit i.val

theorem xs256_bits : ∀ r : Fin 256, xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt8 r.val))
    (hlow : Lower mask256 xs256 T lb) :
    ∀ t : ℕ, HasCircuitSize 8 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs256, Avail mask256 xs256 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs256 hfan 0 xs256 xs256 rfl hsup0
  have hout : (execN C.gates xs256).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs256 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs256_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r) := hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs256).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs256).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def dom_28 : Nat := 0x11111111
def goal_28 : Nat := 0xffff0f00ffff0f00ffff0f00ffff0f00ffff0f00ffff0f00ffff0f00ffff0f0
def roots_28 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_37 : Nat := 0x3300000033
def goal_37 : Nat := 0xaaaaaaaaf0f0f0f0aaaaaaaaf0f0f0f0aaaaaaaaf0f0f0f0aaaaaaaaf0f0f0f0
def roots_37 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0x5f5faaaafffff0f05f5faaaafffff0f05f5faaaafffff0f05f5faaaafffff0f0
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xfff00000ffff0f00fff00000ffff0f00fff00000ffff0f00fff00000ffff0f0
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xf5faaaa0ffff0f00f5faaaa0ffff0f00f5faaaa0ffff0f00f5faaaa0ffff0f0
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xf5feeee0ffffcfc0f5feeee0ffffcfc0f5feeee0ffffcfc0f5feeee0ffffcfc
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_28
def pairsG : List (Nat × Nat) := [(0, 4), (0, 16), (8, 12), (8, 24), (28, 12), (28, 20), (28, 24)]
def r1sG : List Nat := [0, 0, 8, 8, 28, 28, 28]
def r2sG : List Nat := [4, 16, 12, 24, 12, 20, 24]
def mpG : Nat := 0x7f
def pool6G : List Nat := [30907054687236]
def xsM : List Nat := roots_28.map (· &&& dom_28)
def goalM : Nat := goal_28 &&& dom_28
def NN : Nat → Nat
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x7875916e4947a2ab1b62bd97155cb7fb
  | 4, 0 => 0x4947a2ab
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x2000200110011000000888c444000202020200110011
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x469a84e166883
  | 4, 0, 0 => 0xa13
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 29 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x387c1fc3803
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa5c2ba9aa3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 7 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 7 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_28 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_28 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_28 == dom_28) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_28 goalM u ys) : RunD dom_28 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_28 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_28 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_28 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_28 roots_28 goal_28 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_28 goal_28 := by
    have h0 : isConstB dom_28 goal_28 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_28

theorem low_28 : Lower dom_28 roots_28 goal_28 5 := S_28.noCircuit

namespace S_37
def pairsG : List (Nat × Nat) := [(0, 4), (1, 5), (1, 33), (36, 4), (32, 33), (36, 37)]
def r1sG : List Nat := [0, 1, 1, 36, 32, 36]
def r2sG : List Nat := [4, 5, 33, 4, 33, 37]
def mpG : Nat := 0x3f
def pool6G : List Nat := [39737641665540]
def xsM : List Nat := roots_37.map (· &&& dom_37)
def goalM : Nat := goal_37 &&& dom_37
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x2efdd135
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3300000000c0000000c2200000022
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 38 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x38a06
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x34af6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_37 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_37 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_37 goalM u ys) : RunD dom_37 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_37 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_37 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_37 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_37 roots_37 goal_37 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_37 goal_37 := by
    have h0 : isConstB dom_37 goal_37 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_37

theorem low_37 : Lower dom_37 roots_37 goal_37 4 := S_37.noCircuit

namespace S_53
def pairsG : List (Nat × Nat) := [(0, 4), (0, 16), (1, 5), (1, 17), (1, 33), (36, 4), (53, 21), (32, 33), (32, 48), (36, 37), (36, 52), (53, 37), (53, 49), (53, 52)]
def r1sG : List Nat := [0, 0, 1, 1, 1, 36, 53, 32, 32, 36, 36, 53, 53, 53]
def r2sG : List Nat := [4, 16, 5, 17, 33, 4, 21, 33, 48, 37, 52, 37, 49, 52]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [58502638994436]
def xsM : List Nat := roots_53.map (· &&& dom_53)
def goalM : Nat := goal_53 &&& dom_53
def NN : Nat → Nat
  | 4 => 25
  | 5 => 18
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfbba17ddf66b4e06deeda3dfdddb893fd6ebbf24d0f2582fcf1e7bb9c3d1acaeb3399fb6ac23ff76a456bc0b9f0353f59736108a937325b5701ec6ec600260f050a540c04b506e333fdbe7603ddc1e4c360edae130c22fcb2ff20cfc22d1617b1963c6e3
  | 5, 0 => 0xefae9e0ce28df28bd6ebbf24ac23ff76a9f456bea7355e989f0353f58c308bbb8ae29d8277ec0a576f7e33ba531db19e4e565e094b506e3343ca2f9134e74be6327f83aa218c6610
  | 6, 0 => 0x531db19e
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x880088008800033003300000000440044004400443000300030003cc000000cc00030003000300030c000c0000000022002200000000
  | 0, 1 => 0xcc000000cf3003300300030880088008000822002200220022c800c800c800ca000200020002088008800cc00cc0000000330033
  | 0, 2 => 0x33002200330022cc00c000cc00c32003200000000cc00cc00cc00011001100000000cc00cc008800891001100330033
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x30c40418808430c454188a8430c504131e8470c2c430c4d418988430d6a430c49418928430c47430c04430ca44188204
  | 4, 0, 1 => 0x3308f41d04c498c40430c52430d8443080f41b0884308af488c404
  | 5, 0, 0 => 0x186c2200c31010c31058a61898a5018622a1ac31314c35898a03098f4998626280c31311c61898a0189884898626298626214c31308a6a8c4c5
  | 5, 0, 1 => 0xc31300a6189855
  | 6, 0, 0 => 0x30c4c4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 54 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe103fe01e8c19fe103e60f983840
  | 0, 1 => 0x1efffe0e10385cf9f3840e17c01f
  | 0, 2 => 0x385cf983e60ff807a0fff07bf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6b63f90948d19ad52ae65b801a90
  | 0, 1 => 0x2ad7ff56b51adcfbf4a446bfc06f
  | 0, 2 => 0x3fdefdbfe90ff6a500ff7256f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 23 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 23 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 23 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 23 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 5
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x77ec0a57531db19e447c45c440f5afb82f79f196
  | 5, 0 => 0xc718bdfc9c09c6a742547b2615d5e500
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_37 roots_37 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_53 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_37 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_53 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_53 goalM u ys) : RunD dom_53 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_53 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 25 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 25 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 18 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 18 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_53 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_53 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_53 roots_53 goal_53 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_53 goal_53 := by
    have h0 : isConstB dom_53 goal_53 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_53

theorem low_53 : Lower dom_53 roots_53 goal_53 7 := S_53.noCircuit

namespace S_60
def pairsG : List (Nat × Nat) := [(0, 4), (0, 16), (36, 4), (8, 12), (8, 24), (28, 12), (44, 12), (28, 20), (28, 24), (32, 48), (36, 52), (40, 56), (60, 52), (60, 56)]
def r1sG : List Nat := [0, 0, 36, 8, 8, 28, 44, 28, 28, 32, 36, 40, 60, 60]
def r2sG : List Nat := [4, 16, 4, 12, 24, 12, 12, 20, 24, 48, 52, 56, 52, 56]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [66229402600452]
def xsM : List Nat := roots_60.map (· &&& dom_60)
def goalM : Nat := goal_60 &&& dom_60
def NN : Nat → Nat
  | 3 => 3
  | 4 => 34
  | 5 => 15
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x9de50405894eae1c3e00cbac
  | 4, 0 => 0xff40d953fc577dbce8951503e0a4577cdcd60f90cb46512ecafadef3badd5a32a489255e980d044593cf20378edf29518e2e83048e2654997eeb9f5d7ca248d17b30a6027b16a493508079144b37cd0043470f792fcd118c2e5b6ebd2cb1de5c2c666c2127dc5405266ab1361ce827af1ac9e4f8194e25ad15856b540851d1c607957ffa007a74cf
  | 5, 0 => 0xd3febf1ace11fda890cbf55b8a6aa157872987d57f38ca4e69d022d736a177171edfd11c1b36bba31b2067e019c518d4099c5c18037515a8020372d9
  | 6, 0 => 0x729331ec
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x88008800880088040400000404000000002222000022231111111000000008000808080008084444444404040406222000022220001000100010001000
  | 0, 1 => 0x80008000800084444444444440002200220022000000111011101110111880088888800888c040404040404040022222200222223111101011111010
  | 0, 2 => 0x880000008800044444444440000000000000000022230101010101000008800000088000004404440444044404202020202020202011001100110011
  | 0, 3 => 0x10000000100000008800800088008004440444044404442222222220200001111110011111100
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x4194c811988203
  | 4, 0, 0 => 0x9d54424d4547066a422805422a054206514104f1470540470550422d4542054f4705aa42054c42056a4205494220e64
  | 4, 0, 1 => 0x21e254704f142074042064a4104ea4b04ea4c84ea420671471d4542626a4205574220204b066a420411420630409d554
  | 4, 0, 2 => 0x2055c42076a4
  | 5, 0, 0 => 0x813c509809d4a409d465204ea2a808751500e09d4840e8ea5010335210279a94040a8084404ea50102a8210275454813a80a409d505
  | 6, 0, 0 => 0x204ea4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 61 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe7e31a0397fe44d793e5fc6831e0
  | 0, 1 => 0x1013fe4e780e1fffff5e4397f5e4
  | 0, 2 => 0x3fe4006f5e4c683bfb286c607
  | 0, 3 => 0x31a0c783dfcff939f8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa5e148001b7e0001b7f12fe48068
  | 0, 1 => 0x5217f92a443f97a5f54ed5bbffff
  | 0, 2 => 0x5a0bf1001b5480a442b7aac49687
  | 0, 3 => 0xa5e3dfdfa03ffa
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 29 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 29 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 29 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 29 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 16
  | 5 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xeb338516d77fb34dcfc8c9a2ce5726d3bd6fe1afb4aa18dfb38ea90d9ef85324993f5d6b97cdba9c8890cd19729331ec520760e23bbb95d436f13e690532299d
  | 5, 0 => 0xf09bd3b4f07aa1cdefd9b35ed0aeebb5789b6152729331ec67c4e5854a69f4f64211f51b27253feb
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x84100401000610002100000000a100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0xa639418d1408
  | 5, 0 => 0x9249249
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_28 roots_28 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_60 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_60 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_60 goalM u ys) : RunD dom_60 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_60 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 34 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 34 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 15 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_60 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_60 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_60 roots_60 goal_60 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_60 goal_60 := by
    have h0 : isConstB dom_60 goal_60 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_60

theorem low_60 : Lower dom_60 roots_60 goal_60 7 := S_60.noCircuit

namespace S_61
def pairsG : List (Nat × Nat) := [(0, 4), (0, 16), (1, 5), (1, 17), (1, 33), (36, 4), (8, 12), (8, 24), (9, 13), (9, 25), (9, 41), (28, 12), (44, 12), (29, 13), (28, 20), (29, 21), (53, 21), (28, 24), (29, 25), (32, 33), (32, 48), (36, 37), (36, 52), (53, 37), (40, 41), (40, 56), (44, 45), (61, 45), (53, 49), (53, 52), (60, 52), (60, 56), (61, 57)]
def r1sG : List Nat := [0, 0, 1, 1, 1, 36, 8, 8, 9, 9, 9, 28, 44, 29, 28, 29, 53, 28, 29, 32, 32, 36, 36, 53, 40, 40, 44, 61, 53, 53, 60, 60, 61]
def r2sG : List Nat := [4, 16, 5, 17, 33, 4, 12, 24, 13, 25, 41, 12, 12, 13, 20, 21, 21, 24, 25, 33, 48, 37, 52, 37, 41, 56, 45, 45, 49, 52, 52, 56, 57]
def mpG : Nat := 0x1ffffffff
def pool6G : List Nat := [67333225972740]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 3 => 1
  | 4 => 77
  | 5 => 1035
  | 6 => 1486
  | 7 => 359
  | 8 => 25
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x5b97f790
  | 4, 0 => 0xd813f626d5aaae2dd448caa3ca7f080cc81572f4c5a31fa1c4ece6bdc4dec96cc30e90bac2808ec7c0b1d86cbc14145bb4c844eeb33e0cebb11a6a75b0bbb9bdab01aee2a95ce49da69ade62a66a865da4fa2c56a3d1bd56a25949819c326bf89ae04a96952ebd758fdfaf028db0c0ff801c52627f77c5057df814297c8914556e0ff0f06bc2dae16ba5fec76b642a296aa1797c66f9ce0164999d9361e4e6a85fa29cc25e6ee67d5609171e4934bf893fb0f3113ef7a2b73ce1c28c363cd5942a5440c828e74b08289b82671e330ffd1bc32bc31a129c65172f617a16e487ff0add744d0a22b7e50912dccd075e48780609680001f1472300bb68db00403ab5
  | 4, 1 => 0xf923fc0af786d9a0f4f9db74f49b2107f38d5097ef140179ec3e3697e8eeb3b5e27c21b2e1101705ddd5a2b9d9a37655d843816a
  | 5, 0 => 0xe9c86a20e63ee0f0e1f84460dd7dab00dcadab80d64447a0d540b9a0d4f8a640d4d555c0cf1811c0ced9c6a0cebea690c64b5050bbe8f450b9aea750b6c6ca90b6510230b48de8b0b080c3a0a8827650a68b0ef0a5bfb470a24fe350a17790109e55c450986ab8d09844875097ee06d09679779095948e608fa982e08c0a5e20814016f076aa0640707f80d06f8938406f0e5a506dbfdb5067d4cfd066ec2d00648e0b005e0d01205b9714a053e912d05131fce0506b30d04f357bc04c6045804a9283e046753a0045e9e73045629b903da44dc03d9751c035b7b700347724c031f080302f493e902aefae701cf32fc01af70f801a52fff0064f62100389016
  | 5, 1 => 0x1e25964f1dcf54221dbf4b9c1d45a3db1cecba091ce006dc1c8540a21c513e781c268fea1c0f9cf21c0b07fe1bb025731b7b949c1b537a471b4851241b29aeaf1aacf0d91a9a94dc1a5e92ba1a158af01966ee49187aee7c17fbb4eb17e97a27178c0a6c1746c1aa16d2ef681660bc71160f474d15f932e615ecd45615a1f3c4158c3dcc1518330814ede7d514e8a6b714cf583a14bcfc081462ee58145ba716144b2e1f141546c513bb90ce13ab6d15138479511325423d12f865f212e76add12c74be612bcfa3a12a749d4127ad37012798dbc123c07f6122cbf1912288ace1175b3f610d1718010644eb91044de7f101d38f30fdcd7210f80333c0edccfc9
  | 5, 2 => 0x2af2d97e2aa75c7629b23f4e29a648b62965e1fa2940820d2907314228f88e7128e2d87928a867e628a14e672899ddb92887f41628051462279c45f1276ebff3275efd342743719f270207c226faf6db26d2e9d526d178fa26aa58f626920b9d264c99ae2622987825e471402592a2a32539f6ff2533f1eb24d6e65524cc4ea324c96190247278c2246d9deb23e4d78923cd9f8923aac5ad237d9dff237bd8fa235de8fe23120f4722b5e6dc228a21372285fbe82279652d22274b30219c489e219b6410215d97a4212e755d20eb6d9c20cfc4a520aaa647201521611f890e021f864f411f200dc21f1529f21ec539a51ec3f2831ec0ddb11e9f79381e40c880
  | 5, 3 => 0x3bd2aea93b5baf0f3afcfe573aa9af3e3a93a8c33a6a8cbb3a37b00d38ea3ba838a1b82a37da4de437ce79313755e0783750a40d374b8ecc37427bf3373f247537274c02371277c236d0fbfa36b483ab363cd59435714f223535956f34f1febd34e2bf9234d556ae34d522a33462984633e3740d336bbc0e3361aed7330a88e93304ff0632dfa8af32ccc635329c8f283217785e31ad44ce3197632d3195561731513d2330cce6d130b0bb45300515a82fe9c4652fe1c2162f7d2a972ef31e7e2e7418022e5e9ca52e40698c2de804a32de473c42d601b2f2d44e0782c7732f12c1f1a352bfb5b7c2bf29f882b668c292b524f982b49f6012b4014d42b03bd35
  | 5, 4 => 0x4e2dac924e23faa74e0049eb4df49db74dea43704da199334d6018974c6723224c5c32904c4e38b94c3ed84f4bdf30344bcc7e894b73253d4acf225f4aad48584a93015b4a2381da49c8f18a495fa1cd493348e648c7b82848a735874886d2e5483e444f480d887d47fabf86473a05714727f9f6470d9dec470d09fc470888ab46df82e946b849844668563746031dea44a005a444262ce34423817e43e3178f42e8151342b27c71429294fc426b12b742600e14421848df4215d5a741f0099141d4ffd0413e9f504113f5f340fe5c2540cc3f6940af7a94406d8eb13fb5d63e3f95a7163f6f1ce63f493a353efe5bf63ebd26d63cb3cff53cad652e3c7cfc3e
  | 5, 5 => 0x601ecabc5fee14665ec9bfea5ea649185e4bd0355e3438cf5cce42365ccc72cc5c8fdf565c5e89545bfdd0345bcafb405b1806fb5ab17c6f5a90a01e5a6975045a5f23585a1fe3eb5a131ab55a01cab359b501e359604851586c4034581a9334576ca3d75758fe5557155afb569f5576563eafc056202d3555796df95562fcac551032d4549901545430a73b542c86ff5410ea82539b699d532d61e352fcd26152ec41c352aa3558528b0e9e525c562d523af3a6521b53045204394e51aee04751a24a3f5086f7d4507ca6285061d0dd504d6c865031b9464fe9f4114fc532284fb23ba24ef485fa4ee212a34ebe7a064ebd30f24ea8a5284e8c5d4a4e539904
  | 5, 6 => 0x726f00d771ed415f71bb795b71a8bbf27184bf03717d6bed715de2797122443b711743597112fe92709ef3ce7060e3db6fe9af1e6fe67a036f3db5286f3960126e0ce2ff6dae32476d5c06836d5865606d32c8436c77f44a6c5832466abc47e56aaf99026a948cf36a6bf5a86a63908f6a50e84a69b0691f692fa66268eee12068d008a668b3ce9b687157ee6862cdc16847a8686807589a6720663266f2044a66df31b365c87eb5658cf0b7657054b4655ad3fb64fc234364ad178763f2ed3763a40733639ac235635f294e62e1de0662aa2597628f7b646213cb9f61eca4e061e295b461d5d58e6185b892616a719b61387fab604cc51e602fe904602858bc
  | 5, 7 => 0x8040c1b2802a8d767f558db17ee2f26e7ebe08137e8beb577e54df857e2d3a9f7e110ec07dffffcc7deedce37d2e77497c52e3867c219eea7c1c96787c0995e17bc7f29b7bb9686e7b768f547b5ab7b67b0f5fd07b0d10077aceda117ac13d387a89cf967a69b9577a3e0c9d7a18502779c2f0b479c1faff79b1f93e795e601d7932d5c2791560a078f1d5e978e21e1a78e0dac178d24cbe78c4b0de78bb1b917854c76277965db8776e244977691ede76dd0b7f76b24c767656c442757be880752c703b751f6e41751265d27504bc95750213a474f6687f74d2bc1a748e1d9374865273746a40a77430cf65741dd7c67401af4273aae24d73494c6472f42985
  | 5, 8 => 0x8e28533f8e0368e38dfd04eb8dbad0958d8c1f178d35bcdc8d198b618cdc2bc48ccb00c98c91df148c88cb6a8c634a0a8c04d9d78bab620f8b683b7e8b4cb1578b12b3008afb3c338a96c3e88a3ccd9a8a37314b89f7cd3689f5b06c8979cf6a896b446989646c1e8951c79989483a8688cd2de888a08543887a77df886f66d5885b57428852ad49882fe1dd88172af0880fb7cf87c0db5487ba154f87876a128757dece871f4dbb86b3c94c86afb6eb85fc3b9585567b998548165184ee96d584db59b084c872fc847ca8f88478dee88469993f832306b782e06d848269b8bf82433bc0823b7f4a81ef82f881063e4780aa842b80a1f434808cb03a8052816c
  | 5, 9 => 0x9bf452d19bceb01d9bbdd6ea9ba60e379ba4acec9b6042049b42ccb89b10affc9ae6a8279ab1ff449a849c9d9a25ebe599defe2299be9252992165fd98e52c0498dee5d298616076984c527e9845c69a9808dc7d97e680ca975ca05f971ff43f96e9a49396e94abc9607a16895e8d62294fc6e7e94c27ba59492eb879474437d942d631e940ea34894011ed893a91c1993a14fbf93975c5f9330c63d92ed43d092a78be192a5c3a891ec32ed91ac6cca913d335e9101caeb90e6c6d890bc5635908511f6903b63f19015a395900123508fde585b8fa97e338f7839978f750ff18f6a34d38f60308e8f4acd7b8f017fd68ef225218e5851788e5386fb8e32ec3f
  | 5, 10 => 0xae70f792ae5e9fbcae55269fada95b0cad3b564aac9eb3a8abe3cfbfaafefa07aa17de34a8d38ddaa8cf68f3a82e9d01a8233c7da7e51545a7d4f97fa7d21222a7b19b49a7903d84a76c2d72a73a9b04a72082e6a6f7ea6ca6cac248a6bb5e17a69939b4a69083bca628b032a604705da5134e09a4ea823fa48ac53ca456b9f0a425bc41a3fbb35fa3df09afa3944943a3334de6a2d068aaa2cbaa9ea1bb3910a189b207a15a6e23a102716fa0e4f3caa01e92409fdf66179f9ba4999f7e17fc9f6a0a4c9eeac9979ebed62b9e51d6e09e0c710c9def94f29de6ceda9dd600989dc3cfc89dadc0549d9f09a59d1f69bd9cc039ac9c5baca29c24f24a9c13a4dc
  | 5, 11 => 0xba9135b1ba6e0381ba3284f9ba2d09deba215cf5ba11f8c4b9e984a9b9e71e69b9daf1e9b9b0172eb98ad3f1b95b0b0ab9516676b9514812b94a3deab9351e98b8d4e650b8ccbbf5b8411cecb7e54a1ab7bdf4f8b77e89e2b76e9528b7408b20b7363974b72d2784b6e7999db6d6f3a4b5e6c57fb55d01d9b55609a6b54aeac7b53bc2a9b526a7fdb4e04cb4b4dd8df3b4d057f5b49d332db4819bfcb47f198fb471b2d8b4536b19b3fa5b64b3ade8d3b3a4b8e4b315c5dcb2e21b8db2cd8ad6b2c8e5eab2b046f2b298c380b282c2d4b2417777b205b9adb1c15b30b166dba4b096f39aaf97ab48af81a905af814b74aefca8e4aed2aa80aea7c376ae9df82c
  | 5, 12 => 0xcd29e0c1cca90501cc1332e9cc11937acbd825ffcb004294caec1fd2cac52fd5ca667f1dc9fb638bc9a20c52c98153f5c927d3aec861c79bc859982dc82cdbfbc82404e7c822ddd5c7d836a9c7d5b43cc7770384c75fe04dc732a4e1c72692c3c69ca2d9c656423fc6242583c6110971c606e19fc5c574cbc5981224c57ded31c539616cc527468fc507e4a6c4d8c478c4c91eecc4936e5dc3b5db57c2fbe08ac2e0929dc2af3925c229452dc189d7dac0f68211c0e7710ec0e2b2a5c07514ddc069a9e0c05f1a23bf3886d6beb473fabea5776cbe362e76bdeec7ddbda34a63bd52f6a6bc2a2887bbcb77cfbba3d860bb910b76bb061627baeadfadbae2d2cf
  | 5, 13 => 0xe153f531e123bd3be07707c6e0033ac6dfff9faedeb82e6bde87aeeade58224cddfb9b8bddf07985dd75b150dd51fe38dcf34d80dcb22074dc73deacdc03a164dbfe87d6dbf47ffbdbc20f31dba67ac8db5eb593db5a289eda8f3b51da7ce6dfd9ca573bd9acdcecd9846d19d967a41ed91c0f78d8b5a44dd88ffc19d8849dfed85e7f53d7db8991d78b5852d6fd501ad6adad39d6559ad7d5f5b019d5e46dafd5c4cd63d5585a50d551809ad538ba04d4f02396d468dee0d404dd53d3bfa991d3b5b4d0d3af844cd378c9f4d2985d4fd26274e2d24e108bd1e91a53d1dace4bd0c5d896d01fe124d0004716cfa4988ccefd3010ce7c0223ce41fc3ecdb1979d
  | 5, 14 => 0xeeaa5ed5ee569f88ee55f68bedd8e107edcf04afedc37ee6ed6b6649ed64ce2eed575736ed38bc0ded332d90ecdb07c6ec9ab376ec9530f8ec3e0990ec30d88bebb1f631eb52d63eea9a1828e9af1405e98bb3bce983c5b1e897f78ee862ec8ae8504445e7fd5374e7e24d50e7d724e9e78d94bce75b7800e7061ef9e6fcc748e6ee3d1be6cf64a1e6b32a96e6adbb8ce6a76e41e6913b42e670b3e9e5bdf211e5a4ab38e594a56de588f7f8e5779b5fe55fcd53e545fa80e5457ea3e54132c3e4e6cdebe4dbe22ae495b76ee3db9710e39debb6e3855db2e356e1c3e337b9b8e317cb19e2f8d7e5e224aa4ae210ac05e1f24932e1a340c7e19896ebe183cc20
  | 5, 15 => 0xfdd9878bfdd8b9d6fd5b5bbbfcee43d2fcddebc7fcd0b8c3fca415aefc66344cfbaa8c39fba928fafb67601bfabbbf96fa95053bfa08f1dcfa045639f9fe08eef9c74e96f9a5a581f8d74dfdf8b66800f8a5c639f89c952df857b748f8391cb8f7fd42dff7ecb5ccf79f254cf79c1ae1f73231bdf6e036bcf6cc1d38f68ec198f68c5e80f656b24cf62dadc8f602ae39f5f2f537f5f2332df5d3a22ff5abf1dbf5a4f608f58f15c1f564f364f5455318f53dce4bf46fa4dcf3dc434df3856308f31eca3cf2fb6e97f2d8a32bf271cdb7f2670aa2f20ec918f1cca8daf1b01860f1484df9f137e862efa817edef77229def5e556bef43f832ef0c4095eeb78703
  | 5, 16 => 0xfff2f26cffef80e8ffc70108ffbb8dbaff94a43dff8d1aedff57668aff28c280ff0890defe401dadfe08349f
  | 6, 0 => 0xb0ee3e80ac049920aa129480a81c4440a70b1350a5bfb470a58534d0a105bd40a0a9cd009a30c00099fbfb7099a67ec0987dd5f09844875097e8971097482900962e8c90957035d09445b48091d43da08f8ea8b08ef0edd088cd44a081ab13507fd437207fcdf9a079e92ba0771e4020751f67906a33364065943a3062d716305b3af8105a6a92d05829868056415dd0547f8750547ce5905304ddc05282ac10523e7b004dfd185046ca063041564fb040fd09403fc830603f026fd03706fa7036e20e2032ccafc02d7b68402a29839027cd0f702714a8b02589efc01f1a8db00beac1800aa3dab00988d36008c8f5c0068266e002ddea400007bfd00006513
  | 6, 1 => 0x15a1f3c41593513f14e144fd1482944514771cb5144b2e1f1402bb0c13ecd6f213e2e65e13a1637e1397b8da138f51e21356ffc013454406130f100a12ff09cb12f84f08126f517a1257c25d123c07f6122c26871210a0c211f1778311d3640c1175b3f6113e1e6411308d881116768010a1b877108a63211064af33106286b010542b00103ba9710ff6b1030fbb749a0f962cb10f8950ec0f73d1ac0f4114950f377bf90f31fd0e0f2f613b0f2aa0340ef484be0eb501360ea46b590e63f7880e5b356e0e5217930e481e010dea31c00de725430dd7dab00dcb48790d19e4080c727b3b0c6b88730c5f4e270c4e4c2a0c0a5d120c009d6f0bec9c250b48de8b
  | 6, 2 => 0x1fd22f531fc707d01fae64591fa4cc831f97fb031e819dd01e13f64e1dfaa2761ddbc15e1dcf54221dcbb9561d95d35e1d7d5a771d689b2a1d61377d1d4061881d01a1981cf21aef1cd5241e1ccbf28d1cb848041cae7afb1c8540a21c7348851c268fea1c0bb61d1c03242b1be735261bbbdcf21bb4ed7c1b89b6581b714be21a849a341a683b9b1a4cf6831a2584ef19eb869819afde50198cd5e01920984418f451c718b7336f18b63c991886e8891862019b182a9b31182837d1181a09cd17f7b74317e97a2717d8cb9f17cbea7917bb591517ab75b7170e74f716de645816c4552116c0ba0f16afc43f16a25f60165250f916164c0116100c60160f474d
  | 6, 3 => 0x2b7657d22b62a3b82b5507272a087c4c2a0525e029ddfa7a29d4cf5d2990e189298b2285295203b2295090ee29365b902920456c28a92d1028960ff828656f4e2835be912830ec142805146227ff0439274fdedb273c0a55268fa2cf25f6f3c025a9ce35259e50442594ed482581b441257a3c15256c3388250d82d0250250e224a7f7c5244e871c2445fc4c2436085924126eda23f747cb23e1b79223cec50a23bbdd1523ae294f237d08bb234597ea2303157423023de522a29bc8227d91a821fb060621e3765d21d924b121d771f321b2e97f21b130e6217ebc01214a01882148754020e21bb5206b8f0f2056e73a203353ec200d1511200cde572008c929
  | 6, 4 => 0x3710706d3704c3fc3692d141367256dd365eea0d364822623622e515360f8f683608b4393606bde235faff6935eea06935ac59143558d5023544809034db400534acdb6834abd18134a8d38234421b7c33c091a033ad81e73381c8b23380842e334716b3334395c832ffb61d32eae61a32e5fbbc32af3863322c4a9131fd291f31cdce4131bde17b316bcf5531430c2d31351f3231325c0b3100ae8d30d3ab5330b6f8ce3096fc353096c4622ff04dcb2febb1242fcbb9c42fc5287b2f7433cb2f6d090c2f3bfa4f2f1debb22f0c8e7a2eed41ef2ec19a4a2eb3c6e72e99af172e612e902d98c82d2d75a4bc2d721f4e2c1882392c11c1a42bf052752b7ed27e
  | 6, 5 => 0x448e0885448811b44479b8b043f5b56d43bf601d43b26b0043008fa742e8151342c236e442a4eb80426b12b741e9ac5041bc2ef441b7c93d41392adb41301b9540e53e48404ce24540318ff140003edd3e9725ae3e5839243e003c703dbd5c563d40ed933d06ba2c3ce23cdb3ce1bd323cc3a49b3c3acca63c03b1ee3bf3ce3a3bf3ac6b3befd8773bea28ae3bd7cf943bb0bb333b8b77f63b8786c13b5baf0f3b520a7b3b35c29d3b148db93b0a3c0d3ae0e58b3acd5ffa3aa9af3e396f392d3936639938d45f0e38cc7b1e38a1b82a386973fe37fe927237c89a2d37bbfe18379695f13782679e3773ca85375b13983756adab3752c5a8373de641373c66ae
  | 6, 6 => 0x4e1d3c024e13d6ee4dfbd7bd4d6e0a354d337d9a4d2ab7824d00c0834cf62a714cf1a8fc4ce89eff4ce1f6d64c7d78f44c74ad244c3d69cc4c12efb64beac60e4bdbe7f74b9eac244b6c17214b2543844b1298c54afca5f14ab3e80d4aa42aac4a9ddf6a4a45f1694a30969649d6584149b4329d499ebd0f4977a78949027afa48e3e2ba48cc845748c248d248a73587488af78448857f2248853202484a82fe483ab6544826ce6a47f2487547ce016f47cb400d4798b6294789af42473a05714712da5747112220470888ab46315d0e462d8d3b462be4ac462160a7461f957b45b8d229457466f9455a346d452cbeca44f70ae944ecb93d44cb2da344afdd2a
  | 6, 7 => 0x57f6541e57eed49157dac60e579023d9575c5ef45758fe55574eb2af57395e095715faca57155a6f5712ef0b570b119656fdae3c56e74faa56e33db356d4262c56b74a1256b43e5356ade22f56848cfb565f283956572a54561356f655f8799c55ddadd455d9b5bb55d90bb555812b98557b050355796df954f5183954d2733454a05678549e10465489a33d5441a5c05430a3cd541443195411fce753fd8fde53b5926153a37cf2539aa298534194a05323465c52bf7f6b5282c4d3521abafe5204394e51f028f751721eca513da3025123367650f8266550c391e2507c9ee5504427885022cee54fc41e2d4f8caf9e4e9710de4e6dc7a44e365eae4e236951
  | 6, 8 => 0x65089af964d37f3d648ed36f647fab516475cfa36441aedf63d8fa3863b59b8063993af0637a4980635499366352d6ca63399cf262f8a4c862e0403b6295dd25627dbf496259ae8461b6f3b9614e4bb2613cb4a9610543d860fb85df60c765b66092468060874bb8607e143d604de788603b525760054b155fcf18d05fc1d4295fad04265f5d82335eb096645e808d765e1693285df47a175db4e03a5d95c95f5c71ae835c3651d75bcfe9955b5385f95ab648525aac00e45a90a01e5a7195f35a5ccf2e5a569ccd5a33ed0059dc2d9659bd3d11598e48545964ac0c59253870590234f558e558db58cbfcfd58a3843d588a5663587661425868d539582c0669
  | 6, 9 => 0x6f4395556f368d816ef92c106eda84236e5265b26e42c72f6df992576dc4f0fa6d5b18e96d345f606d32b0856d1998bc6cee8fea6c8146386c7bd31d6c6fb46c6c6d42cd6c55b9546c3ea6896c2fff5d6b9970e96b8c57c16b3ac0316b3550aa6b1f31d96ae7c1086a69113f6a4385496a0de4bf6a0ab3d069ff235c69dcfde069766da16970f286693f81c06936644368f971c968d008a668afe765688e2692687f3925687157ee6862cdc16841394668009e0e67c8283a67c2fad667783f646775887e67651b55674622a8670b12c766e771f066ba0f4966928c8d667a221c665b5e9166251b3c66096fec65e79ed065ac7140653e3486653957de6513c231
  | 6, 10 => 0x788d02857854c76277ac95e0779422d47789e4f1775b4bc3772bb15377080f7576d08fcc76a3c8f57663c368760512b075ec77d275669c00755dfea5755c4a547549ea967517cdda7501b14d74fc129c74d7e0ad74cc1eb474c1d5d974b91d2274ae2f40746a5acf7466764a744bcd4e7420dc2d741e95fb741cad20740a28f273dde66573c22b7573186ed672f37b1a72a604c0729535bd723fc9327236850571e0d50c71c74ca771aaa56a71a9c8347196cd267184bf03716d2dd5714bf4b271407fca70db53be70b8c2a970b76d157096c18c704f6a7b704f405f702e15dc702b59b67007986c6fc4add06fb8fd856f7d8d696f77469b6f7333326f466796
  | 6, 11 => 0x83bbbd3683a5db0c8379f8b283472a54833412e78331b2ce832fa9d7831b47fa831b26848303923982d35c7f82c2cb1b82bc97c5826f3090824349a481a07daf8171e0ae815e7021814c4096810934e38047eb6b802c4955801619aa7fda2b907fce6d3d7fac54017f8a064b7f5585d07ede8fcc7eda77787ebbd0217e8bd46d7e4549697e4118b87e01132b7dffc10e7dbfeacb7dbfabec7dab303e7d42e22e7d33988d7d1f09167d1db9a07d19c8467ce05acb7c68dc7b7c198fe07c0995e17b8229dc7aa66a3e7a8c3bf37a32123a7a30087a79f9cd9e79d44c5679c35ddc79bff56a79bc1d3b79a4238d79977b8279600a99790ece09790159e178c53c9d
  | 6, 12 => 0x8dad5c028dabd6c28d9f164c8d8503ae8d1690178d11e9cc8cfd434a8cf2901b8c88cb6a8bf7d2038bde5c2f8bdce7f08ba063bc8b84ec7a8b7271ea8b6a74c78b59eceb8b4b0ab58b05f7d98afb3c338aea63708ab5d65f8ab4490989e996f4891ac6ba890e3fe388c855c188b4995288993fae887af40c88781570885e59d588343d628824ec5a881fa4aa88049df987e244fd87c886a687ba154f87b9bfce87a267fb8787395a8773de8b8743b743872e01f08728cec686c6a85d868c30458681f4c08667f7a58631b38a8621599685f195e185da1921858dad5d8562be0d852d6f01852cf6f5849447e6845fad4b844cecdf844b04f983cd2fa283c23494
  | 6, 13 => 0x9894ba3b9868fda19867979697e650a6978ec3319758eedd9723ca4f971b0d919714a889971257e396c5199796b7f1f196864484964a896895f7133e95d77efe95d40ec995bf65209545e80b94fb764f94f909f794f7185c94cce0a094c9e0f59498538f9489e328947b777594586662944ff15a9439a2d7942ffcbe940ce75093a14fbf938a2981934eaee692e1d45e92d2158592a9bcdc9234cfd6922feb1e922c566e91ca0015918eaddd91565bbb91240e5190f7ab039082e8fc906ead75905bd9739037f2ca900ffcbd9005c1388ffba9988fd98b258fd87eb58fc23c1d8ee2e2648ee127168ed77b7e8e640b2e8e0972278e03d3768e01c44c8dfb956e
  | 6, 14 => 0xa430b761a427ef35a40c3fe8a3e41a62a3b38d84a3ad8f30a381103ca3630f8ba33c42eba2aa506da2a3f5d2a25f9f20a23f573fa235de8ba2357b91a233f7f1a2279e0aa21c8bd3a217e273a1ce2105a1c674a6a1c3cf59a1b2a572a19872e6a189b207a186f346a1840059a1454ee0a0c8151fa0b850b6a0a3c0b7a0149a53a00d4589a00196509f969f5f9f80f8d19f5651309f34f6dc9edbc1f79e77176b9e6aeb0a9e50293d9e4b05179e1040f79e0c5a229e0c3a529dd18b4e9d4031a19d39bb9f9cc922b49c9d02eb9c853e399c6730b89c1ef06e9bcb15519baa37139ba60e379b771d799b008e719af1573c9a747b1299dbb6c898c7ae5998c55f94
  | 6, 15 => 0xb0dfc320b07bd8ffb063fa5db061a673b054e1abafff3aceaff630f3afe8a8a8af7c78beaf606266af589e78af567914af00d1c0ae6267dbaddbcc24adc48476ad76e9bdad67302ead52f39dad4ae950ac21d46fac17f8c1ac04f855abe1ec29aba98fabab6d8ab3ab4adef3ab20e971ab0ed9fbaaab48c3aa9acde6aa0e8c9ea9ffa83ea9cf9bb0a963c469a9639a4da959f9bea949cb16a8d38ddaa875c240a84d3db3a7e9aee1a7e07dd5a76381fda7515fada73a9b04a7309e74a6e0c42ea6ccfbeda692e9fca6821376a6597c81a65713e7a5e01288a582f11ba574f01aa5209ac2a511cc70a4f2dd85a4ea823fa4893bc0a4869feda46a8545a4353d8f
  | 6, 16 => 0xba811426ba288869b9d8ae23b9d797f1b9ab478db97c19d7b95528a5b938f644b8b527b0b87d7526b7ef446eb7d4bed7b7bfb45ab76e9528b7686052b746addbb7086f98b6f2a2c2b6bcd302b6b8c8e9b6a9bee0b69fb3f2b692dd98b6476d72b641033ab62cb58ab5c135a5b573c72eb54990dfb54439cdb50b2ceeb4e04cb4b4cd6a3ab48279d5b47f198fb44a66aab418b767b3ed10e6b3ba53cfb3ab3c48b38ca408b36186d4b32e4070b3015292b2e377a2b2d57375b2cd8ad6b29f6418b2417777b2387c91b2146000b1d7302eb1d34426b1cdb218b1b4e60cb19e047eb18124adb13e73d8b128d2adb1131ba4b10d327fb107ec5eb0edb9d2b0e918a7
  | 6, 17 => 0xc578a196c5736119c56afaadc52b8e1fc507e4a6c50133acc4ff5e1bc4d02674c4bd2509c49f93cdc43709a2c420c707c40b0599c3b5c344c359bc8ac323a93ec2ff002ac2cce36ec2b6fd13c29f156cc26e32b6c24acf77c240d00fc2247b87c2052042c200e2e2c1f781b0c1e21f57c1bebc18c1bbb059c1b4dbd0c18bff01c0e51fdac0bdcadbc0866f22c0827709c06dc6b1bfc70b64bf9cb82dbf83c6e9bf5fbafebf4917c6bf2ffbe6bf2c0e0fbf010a46becd5e59bec41be4bec119ecbea7cfa0be2c405ebe04800fbde06f4abd3d155bbd2ad0debd1531bebce18990bc934907bc34984fbbe7b66dbbd776b0bb57a392bad50313bacb9033ba865145
  | 6, 18 => 0xd1eee3f6d1ea9816d19e029ad1356bc1d0e4bf6bd0a1804cd097b4e3d0887213d06e3f87d000edf0cfd5d8a8cfa23d38ce81bb86ce4f0824ce022e36cd133ccacd050845cd02e0a9ccdeae88cc898c83cc49308ecbb4d6a2cb52c0f3caff4bdccacd285ccab23c09caaad92fcaa7d98cca64f439ca520936ca36d2a6ca136dafca124bb1ca0e2c82ca064381c9fb638bc99d7d69c9321dd8c9294ec4c9289dfbc9113a5fc90fd9b8c8747b1ac8708705c83d3a6ec7fefa66c7f8b3dec7f647f5c7f40393c7de89b6c7bed724c7bec6acc7974970c7678797c7645b27c72d62cfc6f7aeeec6b376ffc6242583c60e3780c5b30f05c5af86c8c5981224c58b717a
  | 6, 19 => 0xdbb5a5e8dba8e39ddb60ec56db559513db3f4424db2c3c61dad82947dab059bada83fd7cda6ce439da254cc4da226c55d9cf4590d9b83d9bd8ea315ed857ce59d84b19ead826c121d7f91da1d7dfd7b4d7cf10cad7ce1e12d772c0fcd7640807d75d2b5ad6cb58f8d6bfe655d6875a47d6671eeed6423237d6394e9ed63720b5d62d2b04d628a98fd5fe33e3d5c7f327d5c0b213d5908256d53c801ad523ea61d50a6d91d49b026ad494b939d48bb2a3d477dd1fd43c0180d404dd53d3b6616ad3af844cd3993d1cd3979c4fd378c9f4d3667cc4d33ad984d3149b08d3118831d2f8a0bad2e20c89d2ba175ad2a1d1a6d26c8d5bd2612bc9d24e108bd210eaf4
  | 6, 20 => 0xe8a9d479e8508ae2e7fe7f57e7929c2de73700aee72101e6e6cf64a1e6adbb8ce68f7774e670b3e9e5f86c53e5d2ac75e5b79219e5a4ab38e55fcd53e5134bd5e50bf72fe503ae33e4e2820be4e0e440e4c76770e4a5b7dde494df46e4797e17e45c47f4e45a81cde43b5a18e408cbe7e3e339b9e3db9710e3b78f57e335c3d3e2fa4938e2ecdce2e2a42ef3e292ea85e255572ee24d6923e248e7aee2393588e2179a92e1eeb86be1cbebd6e1cb552ce1c2782ee19fd5cce16d3b1ee15b89b7e10c84b6e07cf128e0510ecee0106600e00b26bfdff51e1cdfa09acbdf7c0d52df725160df6b6dd5dec99d7bddca0a6add073baedcc57bf1dc2087f0dbd461b5
  | 6, 21 => 0xf2ed0811f2d73ca8f2bf7865f2967b3cf279266ff23a5ff6f22bfdbbf1a3f6bcf16f69abf15e3fc4f12132c2f0fad114f0ebcd70f0951f63f07636edf059a541f0436b34f0028f8fef5bbceeef25171aeefea1dfeef9bee6eeeef94ceee01453eedaafb9eec7984cee78984fee58d64bee3b84edee2d71d7ee22ba00edfac2efedc013ebedb6abe4edb2c75bed45c391ed3b880ced35e97cecf1f586eca0fdf6ec9530f8ec65e227ec4740a9ec30d88bebf14dd6eb4fb84eeb3695abeb014306eafe14eceab3c607e9fe9c03e9f2de2be9eda633e9d7916be9d1d6d0e99032ede987511ae9693b99e960fb0ae90cd113e90a8ae1e901b1bae8f61dd8e8ec85b1
  | 6, 22 => 0xfd0db40cfcc0b634fc8b3068fc838915fbc42bfdfbb29d43fba7258ffba01b38fb35ccaefb0d333efaf09eadfaa4ff3afa9d1d9ffa6b00e3fa556b67fa18ebdbfa0c502bfa0937d6f9deed84f9d6ea03f99701bdf98263eef9803cccf9294722f90cda32f908b37af8fb9b35f8ddaf84f8dc3238f8d133d1f8ae297af8aa157cf89820d7f84fe37af84b64c4f81e021df7f92999f7bf5165f7bb7936f7674005f72d1440f700b5dcf68ec198f68c5e80f686f678f64c7153f643cd3ff634be31f62dadc8f602ae39f5ab74e9f59c75b0f533e051f51912dbf4f9314df4bd66c2f4ba6223f3ce8b32f3b91edef3856308f34b7220f3270037f3219928f2f73578
  | 6, 23 => 0xffc08ed0ffa1cb45ff75a1eeff4c5157fed58bdafe9adcd6fde075a5fdbfdbd3fd82cde1fd54e1cbfd4a901ffd33c874fd2e2c18fd1f66ec
  | 7, 0 => 0x2e2278742d6c78762c9b71eb2c694f432a26680829ea52e627770a2125a9ce352548fb5824a032fc243ffb44241886782306141d22b8f4bb22a464bc2289184522023a552124bdb42100a28120a3a60d1eb71bda1e1e6ccb1ddbc15e1d3015511c9766421c751f171c5d81641c3278921bb39d141ad67adb1a1fb86a19876df11886e8891794ea17174486b61698f794163e719b163a46dc152d7348126e845a121598db103f816c0fac7ac70f85a7b30ef334200ea8706b0e1515b80dc70b680d4a772e0d14f4620cb67a640a78b975092ea5f5091b8bef072d9afa0694ebeb05304ddc04dd395404d4008404c36f2003b7da4a018aaa50005bada700006513
  | 7, 1 => 0x50e66cfc50825f8b4d8eedbf4cb2e00e4c65983e4c06e7864b29f2c94a9ddf6a4a751f1f491f9f7047bcca594798b629479898e74779459b470ee362470002204637ada745ab9a4844b1ccd1449fb971449839e4444174144405c44743fbf3be43e2c35c43bf601d43bc545e438ca306437d8b7f43008fa742e5c3df42ca85374287132742831b0e418d44024149bbcb40bda86c401f7a963ddc935b3cfa3ba43ccc34383c618c953b68b60b3aa0a12e38481177382d598f37bbfe1835abe04d358d480d352ee47534e41ba734dae90734d6177a34421b7c337a6745332976b2327c7d0432624a7831a0703c31961e903120cccf3004e6ab2f1459e42e5426bc
  | 7, 2 => 0x81a26f4a8141b8e27fae091b7f3f611b7f346c797dffc10e7d1812c87d0dd7437c198fe07bdf91897b80e0d17a96a99b7a1ea62279bff56a790fa312788d02857853c260782e51cd7803523e775dd8ee76ccbbd775a9f64d744bcd4e73700db07295c3687276daf27192843a704f405f703c28f270235e056e66862c6da1da9f6cb46a0c6b87f51f6aaa787e6921a5eb67f910586762bf3a66c80b7566096fec65b8335c640080c5630d28bb61c1332d60ca41806070cf115f3e9b105e540abd5de2eadb5cb0fdbf59e07bb959d479d9595dcf5f58d37f4e588db3be5842d63c57c8972c5791265b56955d3e5610e49555796df9546d316053ef87fb5363749c
  | 7, 3 => 0xb4e69fc1b36c735ab2b79cd3b0b46aecb061d295af7648c1aeea3562ad8e852dac092051abd57362ab5134f3a975d895a93cae5aa6e0c42ea6821376a5e25b97a3b1d4eba3491945a3098e65a2201e7da0c6a72aa07719289ed5c8239de7d92b9dbc80f79cfe46fe9b84d4069b697f0a9a91924998d9c96598cb39c298c15e149852f4fe98459a629816f00698031e82977567949744333996f744c996dcb8859696e22a96035f11951bcd1e938a2981928b07269132a11390b5a53b8fea2f118f59f5068d9537d68b84ec7a8b7f2d768b14505d8af98e908aa3ee9d89728807857113ac856ec4e7848fb5f98415637783cd2fa28268ca738201200281a51471
  | 7, 4 => 0xe5b63f85e5537acfe4f948cde4c76770e43fecd5e3a73dc6e335c3d3e23bf65ce1f4d5eae1e6525fe1c2782ee14111c7dff51e1cdf966d64db02d8fadaa42842da69793ed94f56b4d8d4ca31d857ce59d7f91da1d6f5bc3ed614e71ed612a0ecd5fe33e3d5b63666d378c9f4d089c182cff11273cfee29d9cef6ce76cef24d01cee29adbce755129ce30270ccd718b83cd133ccaccb48c12cc9e836fcb977c60c9696d97c93de1eac8ec71bfc8d0be88c853c2b0c72d62cfc70fd321c6cbd1a8c6a98a84c692d749c628a439c50133acc44ff00ec330bf9ac13e1e8cc0c3c02ebfbe005bbeff6a1fbda7e030bd0f3121bb4e45bab9bca21db80761e7b70e598c
  | 7, 5 => 0xff343c92ff18b6cdfc3f9204fc32b63ffaf24518f908b37af7e1bbdaf74a8e9bf71871dff6b9c127f68c5e80f66afed4f64c7153f62dadc8f5fffff6f59ed49ff4a6a8c5f3d1f12df3bda158f3ab496ff354f555f34c98b7f2500e80f24fe464f22bfdbbf1120e1aed35f4afeca9e150ebdda1e5eb41a4efe9c8cc3fe8bab34ee85c0296e81063c6e7ad1545e72101e6e7146636e68852d7e6804f56
  | 8, 0 => 0xe3c1d732e335c3d3e054aec2d56418a1cc9e836fc7ac3e4dc57e2f84c50133acc2be4c71b9bca21d938a2981788d0285782e51cd6eaa85556921a5eb6888f6dc66c80b75653667d8433ec291390efd9130ead9672f8f29321acbddc71944d73e03425ce7
  | 9, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccf333000033330000c0c0c0c00c0c0c0f000300030003000888888888888888b333000033333030cc888888cc000003030303030303030
  | 0, 1 => 0xcccc00000000cccf300330033003333c0c0c0c000000000011111100333333cccccccc0000000303003033030030300cc00cc00cc00cc000333300003333
  | 0, 2 => 0xcccccccc0c0c0c0f333333330300000cc8c8888cc0c0000303030303030303c000c0c0c000c0c2222222200000000cc00cc00cc00cc03300000033000000
  | 0, 3 => 0xcc8c8888cc8c888a222222222223333ccccc0c0ccccc0c3222222230000000c0c00000c0c000030000300300003000044444400000003322222233020202
  | 0, 4 => 0xccccc0c0cccc00000003333000000000c0cc0c00c0cc0c0000000000003333cc00ccccc000c0c3332323200000000cccccccccccc0003333333333030000
  | 0, 5 => 0x4444444444444447332323233303030c0808080c0000003000030330000303ccccc0c000000002222222223232323cc00c000cc00c003303333033033330
  | 0, 6 => 0x888888880000c0c3300000033003333cc00cccccc00000330033003000300000000000c0c0c0c0303333303030303cc00cc00cc000003332323233000000
  | 0, 7 => 0x88888888cccccccf030333300000000cc00cccccc00ccce222222220202020c0000000c0000003030303030300000cc00cc00cc0ccc0f300330333003303
  | 0, 8 => 0xc0c0ccccc0c0cccc00033330000303000c8008800c8008b333000000000000cccccccc0c0c00022222222020200000000ccc00000ccc3301010133010101
  | 0, 9 => 0xcc00cc00c800c803303330333033303cc000c00cc000c03300331033003310c000c000cc0ccc0c030003000300030cc00cc00cc00c003232323200000000
  | 0, 10 => 0xc0000000c0000003300030033000300cc000000cc0003333333330303030cccccc0ccccccc0f303000033030000cc00c0c0cc00c0c3300330033003311
  | 0, 11 => 0xcccc0000cc0000033223322332233228888888880800002222222222332233c0c0ccccc0c0c0c33003333330033008080888880808889111111100000000
  | 0, 12 => 0x44444444444400030003333300030000c0ccccc0c0cccce2222222020202028888888888880000303030003030300c404c404c404c407000330030003300
  | 0, 13 => 0xc0c0c0c00000003000330330003303cc0c0c0ccc0c0c0f333323200000000000000000c0c0c0c000030300000303cc0ccc00cc0ccc03300330030000000
  | 0, 14 => 0x8888cccc000000033330303333303030c0c00000c0c0003333333301010101cc0c0c0ccc0000033033302330333028888888888888083333000003030000
  | 0, 15 => 0x8c8c88888c8c88880003030000030308c8c888800000003200320032003200c000c000c000c0c030303030303000000cc00c000cc00c0000000033333232
  | 1, 0 => 0xcc0cc000cc0cc002222222200002222cccc0000cc0c0002323232323232323888888880000cccc0003322000033224040444440404447300330333033303
  | 1, 1 => 0xcc00ccc0cc00ccc111111111111101000cc00cc00c000c3300330033013301cc00c000c000c003303330333030000cc00c800cc00c802222222222002200
  | 1, 2 => 0xcc880000cc8800030003333300033338888c8c80000000003300330033002200000000c8c8c8ca2222222333333224444444440400003333333333333030
  | 1, 3 => 0xc8008800c8008803333333333033303cc0ccc0c00000002222222200220000cccccccc00000406222222222202220cc0ccccccc0ccccf333222233332222
  | 1, 4 => 0x8888888888c888c8303000033333333cc0ccc0ccc0ccc0222222222202220200cc00cc00c800cb3033303300030004444444444004403202320232023202
  | 1, 5 => 0xcc00cc00c0000222222222222020200c000c000cc00ce2222222323232328c8c8888888888880003333000033008c8c88880c0c0000000000000003030
  | 1, 6 => 0xcc008800cc0088033030000330000008888888888888803332333200000000444444444040404330011113300111100cc00cc00cc0002222222233332222
  | 1, 7 => 0xc000c000c000cccf333333333300000808088880000000000030300000000000cc000000cc00cf0003000330030004444444404040407330333033303330
  | 1, 8 => 0xcc000c0ccc000c0c0001111000011110ccc0c0c0ccc0c0f303220233032202ccc0ccc0ccc0000330022223300222200cc00cc00cc00c3300333300000000
  | 1, 9 => 0xc000c0c0c000c003300331133003311cccccccc00000c0c30203020302030200cc008800cc008b30333033303030300c800c800c800c8303030303033333
  | 1, 10 => 0x88888888888888cf0303030300030008888888800cc00cf33333333333030300c0cccc00c0cccf300330333003333cccccccc000c000f303230333032303
  | 1, 11 => 0x4444444400004447200323232003232cc04cc04cc04cc07000300030000000c000c444c000c447030303033333030cc0ccc0ccc00cc03333333300010001
  | 1, 12 => 0xc000cc00c000c003300000033030303cccccccccc00cc0000000002222333300000000c0c0ccce22222220000202000cc00c000c000c3300333233003332
  | 1, 13 => 0xc000c000000003303331333033313cc000c00cc000002323000023230000cccccc00cccccc03300333033003300cc00cc00cc00ccc3330333000000000
  | 1, 14 => 0x888888888c8cccce22222222222232300c0008000c000800300033003000338888888800800082222222233333232cccc0000c0c00003333333300300030
  | 1, 15 => 0xc0c0c000c0c0c002222222222232223cc008c00cc008c0330033333300333000000000ccccc0c030302020303020288888888c0c0c0c0030003000300000
  | 2, 0 => 0x888888880c0c0c0f300300033000000cc00cc04cc00cc07333003033330030cccccccc0000cccc033003000330000cc00cc00cc0ccccf300330033003303
  | 2, 1 => 0xcccc8888cc008800000030300003333cc04cc44cc04cc44000000003033333888888888888c8c8000000033303330cccccccc00cc0002222222233323332
  | 2, 2 => 0xc000c040c000c043300000033003000cc00cc00cc000c00033003200330032c080c080c080c0822222222323222220c0c0c0c0c000c03303330033003300
  | 2, 3 => 0xcc88cc88cc880000303000003030303cc0ccc0ccc0ccccc000000033323332cccc0000cccc00c1111111111101110cc00cc00cc008801111111111111100
  | 2, 4 => 0x440044004400473333333222222220404040404040407030202030302020c8c8c8c8c8c8c8c8000000033330000cc88c080cc88c083333333333333300
  | 2, 5 => 0xccc0ccc0cc00cc00000000001010101ccccc8c8ccccc8c800000000030003088c888c888c888c80000000000300030c0c4c4c0c0c4c4e222323222223232
  | 2, 6 => 0xcccccccccccc888b333333033333300cccc0c0c0c0c0c0e233222222332222cccc0000cccc00cf333333033333330ccccccccc8c8c8cb232222232322222
  | 2, 7 => 0xccccccccccc0ccc32320000323200000000004400000047232322232323222cccccccc8c8c8c8f333330000000000ccc8ccc8ccc8ccc8000003000000030
  | 2, 8 => 0xccc0cc00ccc0cc00000000030300000000c000c000c000f030303030303333ccccccc0ccc0ccc3333333333223322cccccccc00004447333303030303030
  | 2, 9 => 0x404444404044444000000000330033ccc00000ccc00003333232333332323ccc08880ccc088832323232323200000000404000004042222232322222323
  | 2, 10 => 0xc0c0c4c4c0c0c4c7333332233333322ccccc080ccccc083333333332320000ccc8c0c0ccc8c0c3033303030333030cc8ccc8ccc8ccc8f333333233333332
  | 2, 11 => 0xc0c0c0c0ccc0ccc000003300000033ccccc0c0ccc0c0c3030303030203020ccccccccccccccc0000000000110011cccc0c0c00000000003000300330033
  | 2, 12 => 0xcccc8888cc88888b3332222323222220000000000000c0f300330033303330ccccccccc0c080833333333333333228888cccc8888cccf030000000000000
  | 2, 13 => 0xccccccccc080c0833303330333033000000040400000407333333333303300cccc0044cccc0047333333300003030ccccc0c0ccccc003322332230203020
  | 2, 14 => 0xc8c8c8c8c888c88b232323232003200ccccccccc0c0c003332222233322222ccc0cc80ccc0cc833333333323222220004000400040004000000033333300
  | 2, 15 => 0xc0c0c0c0c0ccc0cf0303030000030300000c8c80000c8c8000000300000003c0c0c080c0c0c083333303033003000cccc000ccccc000c000030303030303
  | 3, 0 => 0xcccccccccc8800032323232323222220c0c000000000003333030333330000cccccc00cc00cc0000000000000111100000000000000cf300330033333300
  | 3, 1 => 0xc4c0c4c0c4c0c4e020303020203030ccccccccccc8cccb332332233323322cccc0000cccc0c0f031303130313031888c888c888c888f030303030302020
  | 3, 2 => 0x30002000300020000040004000400043333333300110011c0c0c0c0c0c0c003333333333333232cccc0404cccc0407333222230302020
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x802003
  | 4, 0, 0 => 0x582834034030040019405818300040b8180200405818280c40b01802004058182a00407844061440684c24084088140608407840000340783800034030001a0c4058280609400800100740301408034
  | 4, 0, 1 => 0x880c4a0740580428084030040024403004280740308c1a034030400a034078000609403088020041081802144100183e144008001a0840882806074058280803407844001e405874381b40584414034
  | 4, 0, 2 => 0x586c5803415818020040581830144058401403410818000c4030440a2a407800080340b8180214405874021b4058182a1440080010264058a414034058a006254138180200411834060840300400264
  | 4, 0, 3 => 0x30d80012401044361240584414124030d400124030d00a03403004003340304424324078c400034030c0020040301406094030041a1440b0183800405844142f4058185c2d405800180840300018074
  | 4, 0, 4 => 0x584424254030342612410804000840104000124058287603403004003a40300018194030e40a034058e01403403044003741a80024084058445e2540884864084
  | 5, 0, 0 => 0x3040001212281820120a01d416061c80054a1d0d80c1207505818000322a88488310185142c1d0886c24a430304484145058f4000320a8181c0009091416062000006a110004810335000fc120803a8447c0009021416061e80078a160300076125
  | 5, 0, 1 => 0x2a0401a0304282ca65201851416062880006a0b0314000035058189e030a282c9c000902140c4e000480ea0b031342414505818980001a82c0c002580d416061785094a2103124001250e844901b01a8f4003f0401d416112380c8ca0b0804828085
  | 5, 0, 2 => 0x100189c0001a82c0c1100079416060017412a0b03044b814505818b60401a82cb40001821422002c8200ea0b03000b0555058005e55042818002f2a81d422030a0200ea060000cae0750581806142b282c06142a82140c030a1540ea0b0300400145
  | 5, 0, 3 => 0xb018001204a82c0c69000bd4161b01824d4a0b031a406145031a0000303a82c0c000219d416060019806a0b0e8442465503148000303a82c0c4e32051416003182410a0b031380662505818c20001a82c0c00300494425f2f00006a0b0880006255
  | 5, 0, 4 => 0xb818066f04a85c0c0009025416061700400a06088482824505818006e01a82c0c11000a941606368bc28a6c030000803505818700001a818203f0a01d416001e02410a0b1e800c6085030e41a0335a91062000189140c000684894a0b0304000645
  | 5, 0, 5 => 0x304000121329d00c100000d416063980006a0b031c80614505818920038a82c0c00020794161d0806c5ea430300c2809505844b60304282c00042c0214163d000f010a061e92000035000105e0803a884e01101851408030a0200ea06270007e075
  | 5, 0, 6 => 0x2a0447c0304285c0c11019e9416510000c10a0b03000247950304400033c289c0c100004940c113b80c28a06088007412505818020016a82c220033821416763480ceaa0b03148241450581800122aa82c68001e0214161d2706c06a0b031b400035
  | 5, 0, 7 => 0x58189c0031a8842200090214165b0200c10a21030002455505819000001a90c0c113f851416000192810a0b0891c247e503000064a03a82c0c10318514d8110000c10a0b03000082a505818227d0a2920f8000182141606001ec06a0b0e8a436125
  | 5, 0, 8 => 0x581822860a2818003a02049416690185010a0b4293800035031a4061403a82c006601821416060004c5ea0b0304c0614505818203c0a2818224800211416003004810a060880106245058f4000341282c0c1100205416110007810a06088003c075
  | 5, 0, 9 => 0x5874221b4428740c0d0204940c380000c0ea2103044c81450b81822123aa9200003048214160600010e2a0b030e4003c503044241413282c620017821416064380c28a0b3b14806145058c4061404282c0c001f95540c31018500ea0b03138003c5
  | 5, 0, 10 => 0x5818002f46a88400040902147a480000c10a0b03044008e505818061446a82c0c110500d416064600006a0b0322c061451381822120a282c0c0432051416064500c28a0b088005408505818241425281822001501d40c890000c0ea0b1c00006085
  | 5, 0, 11 => 0x3000080349a81822004901d4160627000fea2b030a40012505800245504282c0c110024540c00091540ea0b368000608508000240813282c0c490018d5202b0886c06a0636800060752a0181a0325282c0c8f0000d41606081fc28a0606810066b5
  | 5, 0, 12 => 0x5819320017a82c0c114d051440062900c28a0b032640614505818d20009282c22003882153097088000ea0b000107e0850581892001e2874220d0d84941606002585ea0b0325806145089dc0614042844009501821422001d04810a0b0300006945
  | 5, 0, 13 => 0x10240803a82c26030a02140c102400c28a9e032740614505844008104282c0c6d09051422000f0200ea54030441a2a508834060835a82c0c3d178514160600270aaa0b089902808505818620033aa6c0c110000d40003250200ea210581802005
  | 5, 0, 14 => 0x5819440001a82c220050821416065000006a1109050102650002c220a01a018003f2a81d42e060804828a0b08a182808503138900001a84400030424d40c110021848a064f8000607505874201b09282c001317821416061e80110a0b030d05e145
  | 5, 0, 15 => 0x5818220053a82d1e000182140c8f0000c0ea0b030a406145030f4000d0928440003530214161d0300400a4303138061450e844360303a82c0ca501851416110506c06a1703138066f5058189ca40a285c0c4e0004941606188003ca0b0300006a35
  | 5, 1, 0 => 0x2a02c0c0100282d32030a0214168f2380cfca0b0316028095058bc280904282c0c003195540c2f0a0240ea060886c24335058180013092800083f0401d416004b0bc10a0b1e80006aa505a58061404282c0c115485140c110004950a0b0e86c06795
  | 5, 1, 1 => 0x5818001246a82c7a00440214160608ab828a0b030c40071505818061456a82c0c001e1554163d1785010a0618800741250b01822000928000c0100035016310004810a0b0886c066a515818200009282c0c10002b143a1b0200c0ea0b0304556145
  | 5, 1, 2 => 0x342409042884884e0000d442310004810a0b030016609521818220017a82c0c0002175486060880c28a0b030005eb1505819640001a884881001851416060185162a061e800060750581822b00a282c0c1152051416060000d5ea170304400125
  | 5, 1, 3 => 0x30a4002f03a82c00041e021416290185010a0b03264001251e8001a1204281852030a01d416065b00c28a0608800fe0750b018000409281820005801d41611002d410a0b0d810066a5032d022030a282c0c004b04952044088e806a0b00010c6085
  | 5, 1, 4 => 0x219d822033aa85c0c04019bd42e060001024a0b0307c9c145058187a120a28ac0c11090514160608ab028a06002e8060750581822005ca82c0c34002cd4f800018200ea0b030a40058505819701301aadc00030401d41629000bc10a8f0000c10075
  | 5, 1, 5 => 0x304000ac03a82c0c4e002214223e002f410a2103048280952204000031229500c3d0680d422000902178a0b0000d7608505800261204282c22002e821416061a04828a440700006245058181c0017a90c0c040185141606270bc28a0b0303806145
  | 5, 1, 6 => 0xb844001204281822b00a01d40cc30880024a0b0330800035030401a120a282c0c3f0a0254000b030042880b0300006c150312000032aa82c0c390000d40c3d6000024a0b030017e0350b0440012042af80c1100049416062700006a110d80cd4075
  | 5, 1, 7 => 0x58183e110a281824140481d416004b04810a06080002433505a5c22006329500c110280d46800018200ea0b00258067e505818000362a82cec10019d5486110185010a06270001a1250002c220312a02c0cc40185147a00018200ea170880cde085
  | 5, 1, 8 => 0x58f424140429501a0304821416060185192a0608ab0280750304400b903a818220009321416b80980c10a21030a40012522044061412282c0c112c8514161d0d8ec5ea480001006085058198e0001a82c24140482140c000902448a6c030a400035
  | 5, 1, 9 => 0x5938000304290c0c110004940c4e0000c0ea0b03134061453a018f80001a82c0c00092c541606148007ea541e8340608505818da1b01a82c885201851416062716028a0b0313806cc5059385e140428189c2f0a01d416060185196a0b0332800035
  | 5, 1, 10 => 0x58a4001204281852000901d416006780c10a0b6100006085058c4006304281822120a0cd40c3f0a0240ea0b3b0445e755058e4000304282c0cce0185147ac00004810a0b03000c8095030e4000303ab340c11000494a8340680c10a0b03134002f5
  | 5, 1, 11 => 0x6a01822120a282c0c030a34d416060700024a170304400635058189c120a282c0c29001c5416762680ceaa0b03040b603505819a40001a8180012048994e8060000c12ad1030440012505874362f04a82c000362821442060004962a0b0334000035
  | 5, 1, 12 => 0x5844b21404285c0c11000f141606000bcaea0b031680614501018220009282c0c001e2354a8062703406a0b030bc285550581806142ba8187a0009099416060880c64a0b030400067513818001204a82c0c1100355486063480c28a062480006075
  | 5, 1, 13 => 0x5b64000304282cec112380d442060700024a6c030400003505818a40017a82c0c68018515b0060880006a21031382414505818a4030a282c0c630a02541e110000c48a212f844002f51097c22030a29500c390680d4160608801aea0b03139ac035
  | 5, 1, 14 => 0x27000060803a82c9a030a02141606080003ca062680c2807503374900001a82c0c3c0a025416100016010a06000e9b81250581800db01a819b4040181d42000178200ea06148007e075058186a0001a82c0c0e00079420030a0200ea0b031a0002f5
  | 5, 1, 15 => 0x3044000371a82c2200710214a8062483406a2108801100850581808580a282c082f0a02140c0006848aaa06020bc2807505818000370a82c0c1c0006d41606270fc28a0b03380000350581822006fa82c0cde0000d416700800c28a0b0300006795
  | 5, 2, 0 => 0x5938241404282c0ce60000d40c4e090500ea0b0816c0608500048120813282c0c7f0a0254be110000c48a0b03040002a548018680d01a87422033281d416060899c28a0b0e86c7612503000c00303a82c0c341e0515ca064e80c28a060880006e45
  | 5, 2, 1 => 0x596806140428001a04090215d0110004810a060800074125088bc280803a8f400120409941606000bc94a0b0880c64085058186c0001a82c0c00022cd4d8060880c28a0b2db9c0608503120f8030a282c0c290018d486060880084a0b0104436035
  | 5, 2, 2 => 0x5baca4030a281800032a81d416ea0000c10a0b3b0442475505818200038a82c0c0100031488110007848a0607844000350594ca40001a8800c4e01851416520d80c28a0b030443c1450581852001e282c22580a021416067480006a0b0313400125
  | 5, 2, 3 => 0x30401a0335abc00c0001bbd442100004810a0b030c45e14505818220041a82c0cee0000d416350000c10a0b03040c814505819da030a282d3011760514160608800b8a0b031a45e14505844066535282ca4030a021416060000caca062900c28075
  | 5, 2, 4 => 0x5b80000304282c0c111505143a290d80c0ea0b030e0002f50581912030a282c22006f821416de0000c10a0b030e00614505874361204a82c00033c82140c110037c0ea060000cf2075058189c00322a41e2110680d40c480185012a060880158935
  | 5, 2, 5 => 0x5818da0017a82c0c120a15540060018200ea110000c10e4505818da030a284400030438d41610000fc10a0b031cc0614505818006358a87456110d849442060204828a0608000069350891c067e03a82c22005982140c4e1f8500ea170304828095
  | 5, 2, 6 => 0x5818d00009282c0c5200049416984b84428a1703044361250581822710a2808221b0181d4a8060680caaa0b030107e1451097c220009282c0c720000d4161d0882806a06088e8241450581800f32528840c110020d4160600048aea0b0304400f25
  | 5, 2, 7 => 0x581822007ba88422120a0214160608801eca0b03374000350581800037aab00220009021416060016094a0b000bc940850581806147a2818002f2501d416030a12810a060185094075058a4360335284000120401d440060880c28a000784400034
  | 5, 2, 8 => 0x58193e030a282d0a4e01851416000195810a000195410075058102414042818000409091456060004812a0b03044841450002c0c0006201808120a01d41606002b012a0608921081450581822810a282c0c0e0018d416062718c28a061492000035
  | 5, 2, 9 => 0x581822847d28580c1100221416020800006a212200c2809503044541403a818d2000181d416380185010a0b030454214505818001301a9501a0401821416111f85010a0608801f23350581800037c282c22002e02141606270f028a060880c28935
  | 5, 2, 10 => 0x58189c7f0a284424140401d40c11003c80ea0b03000244a503044000501a82cda030a021416060684c06a0b033f000035031b4061403a82c0c8f000bd420001f8200ea0b0323c061450304406145329d00c110000d416762900006a060880024fb5
  | 5, 2, 11 => 0x1081800122529d00c000200d41606273fc06a0b0e86c082f50581862120a282c0c11003f9416063484828a0b033f406145030107e1403a82c0c0001a3543a100d80c0eae5600000608505818000432282c0c8a0000d40c00580240ea110004810245
  | 5, 2, 12 => 0x5844140335282c0c230000d416100d80cd4a0b0340000035058187a030a282c22003202144e060001024a0b08000c608503001580903a910000304891416061c00024a0b03040005d505b740003042818000409099416850880c28a066e80006075
  | 5, 2, 13 => 0x3034241404a82c0ca201851416000980c10a0b08000780850581940030a2a780c9d0000d40c000980c0ea0b030d0061451081862120a282c0d010000d4223f0a0200ea0b031b40012505818003f2528580c100004940c4e2400c28a0b030f4002f5
  | 5, 2, 14 => 0x2181820030a282c0c041e0514e8110000c10a0b3b00cea09505874221b2c28c400030401d41606089fc28a1703040066f50b8182000092874221b1781d4160608ad428a0208000060750581800038129b00c890000d416060218c28a170313824145
  | 5, 2, 15 => 0x5800244a042a400c0d0200d40c00091280ea06000481233505834260304282df800018214167c0185010a0b478005e085058194a0001a82d6e030a02140c7c018500ea0b4780c28085032dc061403a82c0c4e0029144e110006c24a0b030a45e145
  | 5, 3, 0 => 0x59d8227f3aa81800960181d416113185010a0b0304400a9510910000358a82c0c110041d44e068300024a0b034140003505818225d0a282c00034682140c0001a340ea27088002408505c1000032bac0c22030a099486062700006a0b0e84406255
  | 5, 3, 1 => 0x30f4061403ab9416984b80142e060884828b09030002455503120000364a82c0c1100421416110026810a06148001a12503264000303a82c223c0a02140004090204ca212f8440063505844362f3528580c110905141606021fc28a061880024245
  | 5, 3, 2 => 0x81200003042884884e0185140013018200ea0b1a00c28085030d0061403a8740c111d04948606088bc28a0b03044010b5030007e4a03a82c0c3d001614163d000bc10a0b0323c001250588c00030428187a001781d4163d0185010a0608800250a5
  | 5, 3, 3 => 0x5874360409282c0c5b0182540c480200c28a6c031f000035360196e0001a818220d151ad4421d0886c24a0b089fc2808503044fe1403a82c0c0001ac54161d0d80c94a0608800250c536074221b01a82c680017821442440700006a5403034068d5
  | 5, 3, 4 => 0x258060803a82c0c0e0000d416062700c28a0b0313910145058183e4e00282c0c3d000494161d1c06c06a0b03000c64a50581a1a0001a82c3a110d8fd416061e96c06a0b03000ce0952a018223a09285c0c040905140c111f00c28a0b0304572145
  | 5, 3, 5 => 0xb844241404282c0c313185140c11004200ea0b030003c0950e844361203a82c005804821422480185010a0b030e4002f5000bc120803a82c0c390185141606000f094a030a0241007505818d0002ea9b00c000182541606270005ea0608800250e5
  | 5, 3, 6 => 0x581802000da82e1e062f001442061a00024a2b03000081250581800045629d00cdd0000d4160601b1428a0b0e84436715031381a120a282c7a002c021442061e80024a0b47800240851e8005e0803a82c0c290905147a030a0200ea16031a000125
  | 5, 3, 7 => 0x1091008030a2ad0220001821416110d848d4a0b03138071150596c060904282c0c3d000fd41606248005ea0b03004000850581892030a282c0c0015025416068800c28a0b0000d620850300006b103a82c0cc40000d416762700ceaa54030a41a035
  | 5, 3, 8 => 0x30405e1403a818f80001a4d416060000e28a0b033640614503000741204a82c0c34000a94163d2d80c10a0b0313a260350e844363f03a8a400030401d4223e000bc10a0b031a4fe1450581994030a28004206008010223e0185010a060880224075
  | 5, 3, 9 => 0x58189a2f0a282c9c030a021486060884828a0b0300006cb503038000303a82c22000500d40c4e018500ea0b03000e2095058f4001204281800045801d456110004810a0b03040b014505818000364a8187a000901d416101785010a0b0880158085
  | 5, 3, 10 => 0x5818c0030a282c0c34001c540d160000c0ea060680c126b51081822880a288400120482140c480000c94a0b0319028095030e4061403a82c0d1501851416340004810a217884400125058189c002c282c9c00178214160e0000c10a06270005e075
  | 5, 3, 11 => 0x58e0360335281800045601d4161d0886cc6a0b0304000b3505874222f32a8001601000210420f0880006a00030040007422000080312282c0cd00185140c000182526a211e8002408505818011701a82c0cce0000d41606001805ea0b3b04406755
  | 5, 3, 12 => 0xb818223c0a28181a040905140ce80884828a0608800eec6505818da033aa82c7a001f8214161d0886c78a061e8007e07503224900001a82c0d190185142e060898c28a11002c0100750581822008c2818680d019ad420000684810a0b000fc12085
  | 5, 3, 13 => 0x5844061404282c0d1d0000d40c11018500ea0b0300c285550304400038e2874363b0181d4171b0880006a0b08a2028085059d808033aa818220044091416061c80024a000902410075058183e520a2b500c1100049416060880234a0b0313800125
  | 5, 3, 14 => 0x2700c280803a81800036581d416068300c28a0b0000d920851081820120a28f400120401d40c0001b240ea11002b0100751097c22004428180004090cd40c110280cd6a0b0880e3c08505b64061404282c0c521785140006088140680b030005e555
  | 5, 3, 15 => 0x5818203f0a288488000192940c4d0000c0ea0b030f40063508834241404282c2247179f941606000ecbaae50347c000350581822b30a282c3a290d8bd52006088e824a21031380012505818002f3ca82c0c030a1e54160001b2c10a0e0000c10075
  | 5, 4, 0 => 0x8488110007941606270007ea0b0e844365d50586c760335282c00601782140cce0000c0ea112d8f8060853b044067503a82cc0030a02140c1101851c6a0b0312400125
  | 6, 0, 0 => 0x3044061403c898167603134061460581a42110000d8000b030d0003c54802c0c000200d816110000c10bc6058189c001785180c110d80c0e3360002c0c00021616400b03044008862a018000d018258000b000105e0851082c0c113185180006000105e0750002c08030a021416760304400036
  | 6, 0, 1 => 0x5818000401c958161100490060860b02c22000182197c0b03044000360304401240181d80c110000cea076058182200019f9816060880c287a60b01822000181d816060896c06086058199c0001b198160608800246b6058189f230000d8420b030005e0960002c0c110019d4420b0300c28096
  | 6, 0, 2 => 0x325c22000181d8160661844000360b81822000181d81698030440127605818200d018518a80b03040003c60581800044200d81698030f4000360584400039382180006241f0000350304400039381da4c0b0304006146728580c110000d823230000c10076058187ac00000d8a8061a0001a036
  | 6, 0, 3 => 0x58189c000680d816060006c064a60002c22002c021416060880007296058182200560cd8000b2d0000608505a600c340000d80011000bc100758182c0c11000bd82e0b0880006086058189c111785181611004a0060869302c0c4e0000d8001101850100758182c0c1101851816760300008036
  | 6, 0, 4 => 0x581822120a1d58160608b680003605818001b02049816060800006336058197011002698000b031a40614510bac0c1100049816060000c940860581822007f8498160608800c62464802c2200018218160618c8c000361081822000d84992006088000607605818220001ca98000b03044001e5
  | 6, 0, 5 => 0x189000018254a80b03000068d605818012b019298000b030c4002f505844000392821816985b80006086058180003048918161d030005e0960304400039281d8160601850120760002c0c3101851530065b800060760581872110000d8161d0300c28096058180004019f9842060880024086
  | 6, 0, 6 => 0x3b01822000181d8161100210060860b82c0c11090518000b03044002a51e84400030401d80c110021006076059787a0001821816060880006c860002c0c380000d4160608800363f61082c0c290000d81611238005e08605818000409021816112380c280862a05c0c110000d8160608800072c6
  | 6, 0, 7 => 0x2c0c6d0000d4160698000760369002c220001821a400608800060760581a609f0000d8000b0896c060850581a5e110185180021030000812505818220001cb9a5a6c03044000360581822001f821816980304400846059d8220001821816062727406146058182200151ad816eb03044003f6
  | 6, 0, 8 => 0x2182c0c110000d8000608800741250581801340195580c110006c240764c01800030481d8173303044000360584000030a0218a80b030005e09605819bb230000d8a80b03044781460304000030a01d8173203044002f62a02c0c030a0258173203044061469882c0c100000d8000b0300024555
  | 6, 0, 9 => 0x59d822030a1d58173503044000360002d30970880140c11000481007605bac2200090218163d60000060867581822000901d8000b03000083f56682c0c110000d8160626800061460587423300d80d816110000c107e6481500c110680d816110006c240860304400033f01d816980000c12086
  | 6, 0, 10 => 0x5818220001ce18160614800060768182c22030a0218172d0322400036818182200018918000b03044c81450002c0003250214a80b030d0002f60001800032501d4167603044241469b82c0c100000d8a80b030d0061460581822030a0cd81736030440003605818000417851816981e80006086
  | 6, 0, 11 => 0x5818bc4e0000d8160608cf0000360001800040901d5a20b0304400036058742200019958420b0300006b160581822030a4458000608834066b52a02c0c110d80d8002108800240859d82c0c110000d8173a0304406146034e568110000d80c11002b00e3368182c220017821816060891c00126
  | 6, 0, 12 => 0x58000803041f9816062700c286f6058189c00090518160608800073d66a02c0c110185181606919f00614600018220001a4d40c116d000060760581823130185180c100000c0e33605938220001821816060000c12266058189c52018518000b00010240850313822000181d8e80608c8c00036
  | 6, 0, 13 => 0x5818220001905a7e067404400036058080c110000d80c110006c7e0762a02c0c290000d8160698000060969882c0c11018518160608000066f60002c0c1100285416061e800062661082c0c00090258162703000060960002c22001f821416064e844061460587488100000d80c119f00006076
  | 6, 0, 14 => 0x1082c0c0e0000d816061e800260360002c0c8f0000d4420b03138061462a02c0c1b0200d81698030400614603044003f0401d9d606088007e0760002c3a110d80d4160608800b014600084880001825416060880006cc62a02c0c117f80d81611000bc2808603044002f0a01d9200b030c400036
  | 6, 0, 15 => 0x10818000d0200d817430304400036032d170110000d816069180c2809605818003a6e00d8172d08cf8000369b82c0c11018518001100048100758182c0c1100049816980313800036a102c0c110185183a060886c06076058189c1109051816062900006146a082c0c110000d817400300006096
  | 6, 1, 0 => 0xe81852000181d8000b030c4001250002c3a1b0200d416062700c284a6058182200179958161d0300024096030440614038cd8161123800067e6058182203328518160600034065560002c0c2f0a0254161d14800360360001800041f81d64c0b0300006556058191e00018218220001820fc076
  | 6, 1, 1 => 0x5818220031821816060000c126b605818881001851a7e0b03044002f605bac0c110018d8a80b0886c0608605819704e018518a8060886c060769f82c0c110185181611238002408605cb43a110d80d8160629044061460304246480000d8161d14800060860b82c0c1100191816060880036636
  | 6, 1, 2 => 0x581822006b221816eb03044003c60581823440000d8000b030f400035058189c030a01d81600018241026605818884e0000d8172d031f00003605cb40cb70000d8161d031380614605818221b019a98160608800363c60581a721101851816066e800072560581822001e1ad83a2b0304400126
  | 6, 1, 3 => 0x3000363b0181d8163d0000c102660581a8e11000bd80021030c4001252a02c0c00090258a80b030448e03605cc80c1100049a4c0b0001006086058182200a400d81606a38440614600044003f0401d5ca0b031380614603044000303d198421100034060860581822001e021816062700007456
  | 6, 1, 4 => 0x58185200019a98160608c8d08146108182200090518001d0886c0607510910220001891816110000c104160581853230000d8420b0304406146058001a0401821816060000c284a605ba02200018218160608000740360002c0c000218d416061a000066b60101822000181d800060003424095
  | 6, 1, 5 => 0x3a018220001c958160608800074960002cf800018214172d03000060960002d6e0001821400063e00006075058f40013018218000b4780006085000196e000181d4000b030a4002f50581808030a1bd8160600010241462a02c0c4e018518000b03000083c50002c0c29018514000b03044007f5
  | 6, 1, 6 => 0x581822000d975816060880006826058196e0001b1982e0b0300c2809605818234a0000d8a80600034080360581822001f85180c1191920061461082c2000018218010308800062651081820000181da060b08800240861081822006b00d816eb0304400b560581806143a8258a80b030d000126
  | 6, 1, 7 => 0x304400120a01d81606089fc287560b01822000d849816063680006146058182200018918174c0304406146058740c11018518001603044001250581a96110000d816069c846260360002c221b019a94161d15844360361082c0c00020bd8161101994280860002c2200318214420b0301006146
  | 6, 1, 8 => 0x5c0c11019bd4169803464000360005c0c110004940c1124000360361082cbe110000d8161d0800036036033c422000181d8160608801114e60581822001d0bd80c000d80c120760353422000181d81606088e806146058440614378218161100048280867282c0c11440518000b0880078085
  | 6, 1, 9 => 0x584400d601821816064200c2809605818000304b19800430304406145030449000018218161d08000060860304400d60181d816062f001ac0362a044000d0182183a0608000060767581822480000d80c00018241007605818220001d3d8000b1e800060850b82c0c110d80d800061e80006075
  | 6, 1, 10 => 0x5a600c00019558420b088005e086058182247019a980c3d0000c100761082c22030a021816060880c286261081822030a01d816c008800060862a02c0c11018519200b030443603605d400c110000d8000b1a00006085059d80c030a0258a80b0891c060860001868000181d416100000c10076
  | 6, 1, 11 => 0x1082c0c00318258000624000080351081862000680d842e503044002f6058180004018918162b0300006096058740c00020bd8000b03048280950581808030a01d8172d030464803610b940c110185181606a984400036058740c040185181606a9000065560581aa24e0000d8160608800b8036
  | 6, 1, 12 => 0x2c0c4e178514160608000066a605874be110000d81676030443603603000060903c8980c11000fc280769f82c0c11000499200b030a400036001500c0d018254a80b08000060862a01820000181da5a060892000036058189d230185181606088002465610818220001d399ca0b0300226036
  | 6, 1, 13 => 0x5ae02200178218a80b03000082f60587422000d8bd80cb8088005e076aa02c0c110000d816b80880c280862a02c0c04018518161d0886c06146032e022030a01d816110000c1082605818220001bed816066e844000360594c0c4e018518161d03046260362a019e2110680d816060000c94576
  | 6, 1, 14 => 0x3044000303891aac060880006076058196e000185183a06088005e07605d540c110000d8161d0880c280860581a8e110004983a060880c280762f04400030401d816980001006086001500c340680d4160608000362f64c01800040181d8000b031380003505818201b01851816065c04400586
  | 6, 1, 15 => 0x44900001821416110000e8a0860581820001782180c110000e8a07605a60bc11000218000b030e4000350581820030a021800000182410075058440003040918161d030440058605d582200018218160627000360364c018bc110001d816063e0000614605874220017821816110185010076
  | 6, 2, 0 => 0x2a02c0c118980d816110000c114e60581823570000d8000b030c40063505818bc0001d399ca0b088005e086058189c00018218160608800260367282c22030a0219ca06088000624605bac0c4e0000d9ca060880c2807605cc83a110d80d8420b03044006767282c0c5e01851816061c800066b6
  | 6, 2, 1 => 0x581822001e051930110000c1007605818220001d698a80b088005e086058180004018998a80b0880c280861082c0c00019298a8060880c2807605d640c11018518160608800c61460581aa2110000d842e52f844000360002c0c2900049416060880007586000f400030401d42c06088001a036
  | 6, 2, 2 => 0x581820009200d82c0b03040000360581a60000200d92006088001a0361082c0c0002049816270300008036ad82c0c110000d816062f844002f6058189c030a1d5816060880006aa60581a460001b2581606088005e6a605818be1101851816060000c94ef61082c0c1100079816060880c286a6
  | 6, 2, 3 => 0x5a600c310000d816061a000061460b82c0c4e01851816060680c280962a02c0c001e0258420b030c4002f6058424600018218420b030c406146000447c000182140c1091800060760008488000200d416060886c5e14605818bc1198001a4c0b0300c280960594c0c1101851816061e80006146
  | 6, 2, 4 => 0x2a02c0c110199580c110000ebc0760002c2000178214175d03044000360001820001781d4000b0800c2808503044000303bed82e0b03040000360001820030a01d417400300008036058182200019ad81606088003688605818222f0a0218160608802b80360581822001d049816eb030445e146
  | 6, 2, 5 => 0x581800032501d816060000c123369882c0c7c0000d9200b0304000036058740c00019298000b27000060850581822ec01851816270880036036360740c110000d8000627000060750002c0c4d01851416060880110086108197011000498160691810061460581822003f8518000b0304000585
  | 6, 2, 6 => 0x5818200001c9580c110058406076058182360018518160608800075f6058466000018218002103044008850304660000181d8000b030105e1451082c220009021816270880006086058187a11000bd8421d0304400126088000608038918a80b030d0003c64f02c0c4e0000d816061e84406146
  | 6, 2, 7 => 0x2c3a11019954161d3b044000369b82c0cb70000d9d606088001a1260581822002e539816760313806146b182c0c110000dac40b0304400036058189c8401851816065c044003f60589c0d060000d80c11000343612610b940c11000498161d030000812605844001301821842060880074126
  | 6, 2, 8 => 0x58740c380000d81606088005e7569302c0c290000d82c0b03044002f62a02c0c00019298160608c90061460581822030a1d58167603040000360b02c0c11018518174008800060860581ac8110000d816061880006246058180004019ad8161d03044003f603044000d09021816060800108036
  | 6, 2, 9 => 0x58440003042a980cb80880024076058440614041a980c1124000061460581822030a49d8160001850120860581852000680d80c000185012076109500c11000498160608800076560584646030a0218161d03224000369882c0c00018258000b03138241450580008030409980c119180c28076
  | 6, 2, 10 => 0x2c0c112c0514000b088bc280850581820000d8498000600034081250b82c0c11000bd81766030440003605818220001c2980006088bc2807505cca9a110000d816064b84406146058742200019f982e0b030440614605ae02200090218a80b03000081268482c0c00019558161d0880036126
  | 6, 2, 11 => 0x2c2200018214000b03148061450002c2200440215200b03044002f69b82c0c00018258160608000240869882c0c340000d9200b030440614605818227f018518161d03044740360587422000902183a060880024076058f400030a02182e060880c286f6058182000019f982e060880024146
  | 6, 2, 12 => 0x1085c0c110185180021030400012505d9c0c110000d81698032dc061461082c3a110d80d816060880006fa6058740c11001c5816060200c2875603044001b0181d93c0b03044000362a02c0c11000a98172d0300008036058440003041ad9ca0b0880024086030440003039ad8160608800070c6
  | 6, 2, 13 => 0x2c2247019f94a80b03044740362a02c2200090218167603044061460b82c0c04018518163d088005e0860002c0c11002cd41606b404400036058f422030a0219ca110000c102660002c3a290d80d4420b031f0000361082c0cb70000d80c00018240e3360304400030401d8000b0300006795
  | 6, 2, 14 => 0x5da40c110000d80c11003fc060760584436030a1d58000b001800608505818be110004980cb8088007e0769002c0c11000bd8000b03040003f5058182200091a982200b080c100769002c0c1101851816060000cde09600044000d0902167e0b03044003c605874233e0000d8167603044002f6
  | 6, 2, 15 => 0x58182200179f98161101850ea08605cb422000182180c1101850ea0760300036040181d8161d5c044360360581822030a1f9a5a0608800060760348c907c0000d8160608800070e605818221b09051816980300c280960359022000181d83a06088007e07605818200017851ad40b0304400036
  | 6, 3, 0 => 0x5818000401b198000608000240757282c0c11002858a806088343603605874221b0181d80021220c4000350300008030401d8a80608834066b6059d80c4d0000d81606088482808605bac0c1109051ad80b03044000360581a4600019298176b0304400036058189c00018518420b030c400126
  | 6, 3, 1 => 0x109102200018518161d032dc000367282c3a110d80d816062f04400c662a3ac0c110680d82c0b031a0000360002c0c001792940c110000c0f0a60b82c22030a021a4c0b0313806146059d80c040185182e060880c280760002c0c030a1294160608800067a60002c200009021416060221006146
  | 6, 3, 2 => 0x2c00032a8214160607044000361082c0c340000d800060000caa075058ac0c000200d8000b03010241450581adc110000d816061e8440012605818220001db58160627034061461082c0c3d0000d816100000c107e605c3c0c110000d8a8060883406086000840c11090514161d031f000036
  | 6, 3, 3 => 0x58740c110018d8000b030447e145b782c0c110000d8160608cf8061460880036030401d8a80b0e844360360581913230000d816062200c280960002c0c11001714167608800066a6058182200019198420b0300008636058189c11000bd800110000c100750348c900001825816065c04400636
  | 6, 3, 4 => 0x58182200091d582c0b03044001260304508030a01d80c110000d8c0762a02c0c7c0000d8160608800746360002c0c690000d4a80b032dc0003603000080303c89816065c044003c67584400030401d8a81703044061462a02c0c100d80d800540303408035058187000019a9a400b2f84400036
  | 6, 3, 5 => 0x2c0c6d0185141606088000614605874001b1d80d81606000e8060960001820001f81d41606088011014603044000303dc184206080001a036030448e000181d816065c0f40003605a600c1142051816760880c28086058740c11000f18ec060880c2807605a600c290000d816114200c28086
  | 6, 3, 6 => 0xb902c0c110000d8420b08800c6086058189c9d0000d8160608800077160000008030401d6d40b0880006086058ac2200018218161d03044362f60002c22120a021416061e800060760001822000909142e0b0304400126034e422480000d80006088482807505819b200018518161d030f400036
  | 6, 3, 7 => 0x581ae8110000d842060000c1207605cd40c110185180054088340608510b940c110018d81606b9844000360593800030a0218420b78844000364802c0c110004981611000bc107e60313800030a01d9ca0b030f400036058440614041f98161d030d0000362182c0c11018518000b0e84036035
  | 6, 3, 8 => 0x1081a5e110000da4c0b080000608603046460001a4d8167608800067562a02c0c110d8bd8420b1e800060869d82c0c11018518a80b030f4000360002c0cdd0000d416066c84406146058740c29000bd816063480c28756058740c290185180c1100034241461082c00030482182200018200f226
  | 6, 3, 9 => 0x5d000c8b0000d8420608834061469002c0c11000499ca0b0300007276ba82c0c110000d816110000c104660581a3e110000da060608800060760593822030a021816100003406086480840c11000498000b0304000635059d80c110004980c4e0880c2807605818bc4e018518163d0880024086
  | 6, 3, 10 => 0x32e022480000d81606740440614605818363b01851816060800c286f6058740c119200d81606080002414605874001b018258161da6844000360002c0c000980d4000b03040003c50581823760000d9ca0b0325c000360587423230d80da4c0b030100614600018223f0a01d416060880007116
  | 6, 3, 11 => 0x58199c110000d800061880006075058740003048218160627000066f66a02c0c110000d83a060000c120760581822030a331816060880007786058182200091f98160608ddc0003605818001b1d8bd8161d7884400036058181a04018518161d0886c066a62a02c0c00020f1816062714800036
  | 6, 3, 12 => 0x900840c11000498000b031f0061450304400030a01d8000b032dc061450581800030a1558177903044000360891c00030401d816060004c0608605ae07a00018218a806080001a036108182200018cd8007403044000350580006090401d8000b18800060850e81822480000d8000b0e844362f5
  | 6, 3, 13 => 0x1082c0c4e0000d82e0608800066b62a02c0c119200d8a80b030440675605cbc22000182180c1100048102660002c0c0001a354420b03040002f60009c0c11000494420b0304006146058f400030401d8161d1e8000608605a600c4e018518000b03000244a5058180004018cd816110000c28086
  | 6, 3, 14 => 0x58180003049a98000b030012c035000440077018214177a0304400036058441a030a0218a80b088007808603044000d018918000b03044c61452a02c0003048218173208800060862a01800030481d8160627044001269901822000181d9200b03044740369302c22030a0219ca0b1e80006086
  | 6, 3, 15 => 0x2a01868000181d816060d80c2809605818220001df181606a6844061460580008030a0218160608802f60360300008030a01d8000b03264000350b02c0c001d80d816061ec8c000360002c0c111e0516620b03000080362a02c7a00018218420b030c4006364802c0c11001c582e0b03044c8146
  | 6, 4, 0 => 0x2c0c3d0185141606070000624605818220001df5a7e0b0304400886058182200b0b19a06110000c1007605819e211000bd816061a48c0003605818884e018518a80b1a0000608605819e21101851816110000c10336058189c0001929816060006c5e0960581a9a11000bd816111f00006086
  | 6, 4, 1 => 0x1820480000d4420b03124000360002c0c34018514161d03044361260581822006b0bd816060800006246058740c10000bd816060800c280760581822d60185181606000bc12086058740c1001851816065c138000362a018220d018518160601850120860002c0c3d000bd42c0b0e84436036
  | 6, 4, 2 => 0x5c8cf800018218000b088010c085058182200bf00d816061e8005e0860348cf8000181d816110044c06086058440012041f98420b030445e1460304401130181d816061e80c28086058189c000181d816065b802480369b82c0c000200d8161d03138000360002c0c34000bd4000b0004c06085
  | 6, 4, 3 => 0x58740c290004980c000200c0e3360880006140401da6e0b03464000361087488110000d9200b0e844360360360022000181da620b0880006086000440012040994160608dfc000367282c0c4e0000d8a806088000633605a600c110044d8000b03044fe1451091170110000d816060886c066b6
  | 6, 4, 4 => 0xa102c2200018218160634800061460581801240182582c0b03000060969302c0c0001929816060880007816058180004019bd8a80b031380003605a602000018219300608000060762a02c0c110d8498424408800740362a02c0c10000bd8160608c8c008462a02c0c1001851816980300006cb6
  | 6, 4, 5 => 0x597822030a0218000b00258060850317822030a01d81698030100614605a600cce0000d8161d031240003605818f80001c9581606188000614605c8c000304821816065c0445e14605818220001e09a6e0b08800060860348c00030481d8170403000064a605818000d019298a80b030e400036
  | 6, 4, 6 => 0x2c0c002c0254000b000bc12085058f646000182180006089200614500018002f0481d41606088005e2460002c061404821416060006c7612605a600c5e0885182e0b0300006096059682200018218000601850120750581822030a0918175603044061464802c0c110018d8161d030445e146
  | 6, 4, 7 => 0x5e0c0c1101851816063484406146058440003045f59200b03044003c60005c0c11090514161d03044000360581822030a5398160608000062664802c0c0001825816112d800060867282c0c11178518161d0304400886088000608038cd8000b0e844361250304400033281d81606088005f456
  | 6, 4, 8 => 0x581800039282580d3908800060760589c0c100000d8420b034640003605cb40c290000d816060880c298562a02c0c490000d816060880074036058440003378218178403044061460002c7a001782167e0b088000608605d300c110000da7e0608800060760002c7a030a02141606088005f4e6
  | 6, 4, 9 => 0x581aa24e018518002122040000354c01822030a01d8000b0300006b159882c0c4f0000d80d2324000080362a02c0c11178518000b0304400b050581870110000d80cb8088001a1261081888110185181606084c00003605ce42200018218160647800067e6480ac0c110000d8420b0304000126
  | 6, 4, 10 => 0x581823860000d8160608800c814605d000c100000d8420b03000065560b02c0c11001758167603000060960e81822000684980d470880006076058180084018258160622010061460581822000f00d80043030440003505a6022030a0219200b030d0000369002c0c110018d81611005f806086
  | 6, 4, 11 => 0x2c0c10178514000b0304400ac50581822001500d816067884400126058180003049f981606000e808036058189d230000d816060006c240960581a9a11000498000b1480006085c382c0c110000d8000614800060750581821230185180c1100034066b610b940c11002218420b0880006086
  | 6, 4, 12 => 0x2c0c0e0000d4160608801ac126058182200c480d8000b0313806145058182200c400d8161d030400012608c8c90000182182e0b030440675605818220017d798160600048120869f82c0c116b00d816060880c282660581822030a57980cb874044001260002c0c3d0004967e54030441a036
  | 6, 4, 13 => 0x840c00090254420600010060760587422000d80d8420b03044241462181822030a1d58162703044061469002c0c11002d5816530313800036058189c1b018518160608e28000360591022030a0218000b030d00012503110220001891816061e800067e60002c0c4e000bd4161d0303408036
  | 6, 4, 14 => 0x581800032a81d816100000c102660e81822000181d8002122044061459b82c0c310000d8161d030000655605e2c0c110000d816062700c2808605818236101851816eb0313806146058182200424958420b00010060864802de2110000d8160608cc006146058187a00090218160608000066b6
  | 6, 4, 15 => 0x1820000684940c1124000072560002c0c001f8254168f0000c107e605874220d0d80d8a80b0306c760362a02c0c100004981740030440614605844003a0182180000058180200403044003a0181d9ca0b08801100860581aa21101851a4c0b0e84436036058ac0c290000d8161d0880006086
  | 6, 5, 0 => 0x58740c1109051816060800c2875605cb40c100000d9e00b03000064a61084400030401d8a80b0880006086058191e110000d81606c60440003605874001b0200d8a80b03000065560581970110905181606000bc2809605a600c00019298167603044067560001822005801d4161d0300006796
  | 6, 5, 1 => 0x2c3a1b1d80d71a0b0304400036058182200095158160627000067560002c0c11440514000b00048120850580008030401d842e508800060862a01970110680d80006000481207505874000401821816060880024246058182200019a9842e503178000360e81800040181d816062f84400886
  | 6, 5, 2 => 0x58182200095398161d03045ac0360001822005601d41653030440003605818221b01851816982f25c22006058182200179ad82e0b030400614605d592e110000d8a81d030441a036058000609041f9816060880c286b6001102200018914000b03364061457282c0c11090518000b0304406145
  | 6, 5, 3 => 0x2a02c0c1109051a4c0b030f4000364f02c0c4e018518163d0000c107e605818880001929816060880c280860002c9c030a0214000b0300006cb50b82c0c4e0000d800062700c28075058440614040998160608800078e605a600c890000d8000b1e800240850002c0c0001b254a80b0304400b36
  | 6, 5, 4 => 0x581852000185181611b080c280862a02c0c110d8f181790030440003603040001b0181d816061e8001a0360581822000f0918a80b0306c0609600018220d090514a80b00010060860304400b003c89970110000c100762a01800040181d8420608800242460e844001b0181d8160608800078f6
  | 6, 5, 5 => 0x7282cbc00018218420600034060964808488110000d81606082100614605818200001b198161d3b044061460581822007f8bd8a80b03045ac0360002c0cce0000d4160608bfc061460304000030401d8000b3b0440675505818220001aa183a110000c10076058180004019a9817910304400036
  | 6, 5, 6 => 0x59d80c4e0000d8161d2f04436036058189c004200d8a80b030d0360367282c0c1100171816060886c0633603044913e0000d9ca0b4c018bc00605818222f0a1d5816060006c082f6000182200090cd40006000fc120750581836040185181676030400614605cb40c11018519ca110000c10076
  | 6, 5, 7 => 0x2a04400030401d82e0b030445e14605844001b019a98420b0304000636058182200095798e80b03044000360b02c0c110000d8162b03040000360002c0c10090514000b0e86c06095058180004178218161d030c400036c902c0c110000d816060200c280860581822030a4898a80b0313c00036
  | 6, 5, 8 => 0x1822030a01d4000b0300c2855505818220001e5580c100000c0f2260317c22000181d816110000c106a605818be5e0000d80054030401a0350304400033501d9200b0312400036ca02c0c110000d8000b0313800125058182200c980d8160618800740360581a4600019558168f0880006086
  | 6, 5, 9 => 0x2a02c0c310000da4c0b0000c1208603044001b1781d816110d80c280860581822030a3e980c110d80c280764f02c0c110185182e0608800066f60002c22002c82140c11018500e6b60002c0c00179554000b0880c280850002c0c000195d42e0b03044000360581822009400da40212204400036
  | 6, 5, 10 => 0x7581822001781d81606004932c03605bac22030a021816000680c120860002c0c00318254161d4c044360367581822030a01d816110000f1c0861082c6200018219200b030440003621818220001851800212f844000350581822000d9618160608800fe0361081862000181d816110006c5e086
  | 6, 5, 11 => 0x2c0c001e02540d230001006076059d80c11178518160638044061460581801240200d800100000c100759302c7a000182182c0b03000080360581822002c021816060880c28c6605818b4000182180c11000bc1007605bac0c1100161816eb088005e0860002c0c520000d40c110185010076
  | 6, 5, 12 => 0xb82c0c000200d800060200c28075058ac0c11018518160678844003c6030f422000181d816062f0f4000369f82c0c1100269816060891c002f61085c0c110000d8160601850de0960581800120a025816060891c06146058f4000d01821817230001006086
  | 7, 0, 0 => 0x9895016060880006e00058189c110000d80000058180004092800002103044001250000016060000c94a0b030440003041f9c000b03044001204300016eb03044001260002c0c110000cfcd2005bac0c110000dc000b03044001b093000169803000060960002c0c100000c28c009002c0c110000da6e2105818220001b80016760304400036
  | 7, 0, 1 => 0x2c220001820fcc0bab2600c110000dc420b032e0220001b800000b08800240850002c3a060886c06c000001822000901d67ee505818220001b82c0d395c044000370002c0c11000bc28d3f0581970110000dc00000581822001fa800160608cf8000360002c0c440000c12c0b03046460001851c175603178220001bd09ca0b0304400037
  | 7, 0, 2 => 0x840c110003406c212a02c0c110000de620b03046460001b82c0c110000c287570581822000680c10e0b7581822000680dc005405818221b01b498160608800060879302dd6060880006e00058740c290000d81606088001a1b01b885ca0b03044000371082c0c11000e806f260581822000d80de7e5405818220001b884161d0304400037
  | 7, 0, 3 => 0x2c22000680c10c0b03044008401851c0126058440003043150161d03044000372a02c0cb80880006e001082c0c100000d9ca0b0e818220001b800000b0e84436035058740c110000c0ee1705818220001851c000b030001a0401b00016060006c760360581970110000c0ee009302c0c000200d8000003044003f03a82c3a065c04400037
  | 7, 0, 4 => 0x2c0c110035806c00058740c100000d8005403044000d01b084160608c8c000370002c0c000182410c000002c0c3d0000d416062f0440003043800160678844000360002c0c000d80c12c000581a9a110000d8000b03044061437b0001606088002414605818bc110006c06e0b034e423230000ddca5405818220001b82cec060880006147
  | 7, 0, 5 => 0x18bc110000c0ec0005a600c000200d8161d03044000335380016065c044002f60002c0cb80880c28c0b0e81823230000dc16065c046460001b82d300608800060870015016060800006c0b75a600c110000dc16062704400030a382d30060880036037000841606088005ec00058187a0001821800210581822030a300016060800006076
  | 7, 0, 6 => 0x3941606088005ec007282c0c11018519ca0b0317c220001b800000608920000350002c0c110000e8ac000002c0003048214000b4c018bc1100302e5a980304400037000000c00018240ea00058182200018918000bab018220001b000161d03044002f60002c0c11018500ec00058740c11018518000b2f0440003043394160608c8c00037
  | 7, 0, 7 => 0x5a600c110000d8ce000581821230000d9202105818220001b800160622000080360002d30110000c10c004c01822000181d8005405818220017b000a80b0304406146000840c440880006c0b03044000d01851ca80b03046460001b800000b1e800060859302c0c110000c28e0005e0c0c110000d8175675818220001b800160608800074e6
  | 7, 0, 8 => 0x5818bc110000c28e0005d000c110000d8000010910220001a82c0c1198000360370002c0c110058406c90058740c110000dc1606088000608133800160608cc0000360008416060880024c000589c0c110000d8000b220440003043480420b03044000370000016062700006a0005818220001d798000005818200017a800000b0304006145
  | 7, 0, 9 => 0x2c2200b080c10c000001822000684940054058182200093000160608800060860002c2200018204cc0b4c018220001851c000b03044001b01b000160608800066b60039416060880024d207282c0c110000dc000b0e8182200093000000b030445e1450002c0cb80880024c902a02c0c110000dc000b03000061404b000160608c8c06146
  | 7, 0, 10 => 0x581970110003406e000001822000181d400000581800032aa82c0c1191800072579302c0cb80880006f4205818bc110000dc00170581822030a3000000b03040001250002c0c000200c10c0005818220001c89816062204400030a380016060880c287560002c0c000d81006c0005cb40c110000d8000b0304400ff01b02c0c5e0880226037
  | 7, 0, 11 => 0xc000200c0ea000002c0c110905166e0b4c018220001b82c0d392f044000370002c0c112380006c00059d80c11018518000b0304508030a300016060880006c66000182200018200ec0005bac220001821800eb03044000303b02c3a06088001a0370002c22000d80c10c0003044001b0181da4c0b0e818220001b800000b0880006085
  | 7, 0, 12 => 0x58740c5e0880006e2105a600c110000dc000008800060803a802060b03044000360002c0c4e0880c28c000581820000680d8160608c8e7c0001b8024c0b03040000360008416060000c12c0003044000303c89800002a018220d01a88416062f044000370002c0c4e0000c28c001082c0c110018d8000005800080304282c0cb87404400037
  | 7, 0, 13 => 0x15016060000c12c2105818220001891c000b99018220001b394160608801ac0370581822000185010e009302c0c11018518a80b03178220001b82dd606088000614705a600cb80880006e000581a5e110000d816060880036030a3800160608800061460002c22470000c10c000581800030481d8000b0e818000304b02c0cb8a684400037
  | 7, 0, 14 => 0x2c0d233e00006c000581822008980d8161d03110220001b82c0cb808800074570581888b80880006e5405a600c110000dc0103058440003043000a80b030d0000360002c0c110000c66c00058180004018519ca0b4c018220001b82e64eb03044000372a02c0cf10880006e0b0ea600c110000dc000b030441a030a3000a80b03044003c6
  | 7, 0, 15 => 0x2c0d390880006c000581888100000d8013f05818220001b0000c110000c0e3360002c0c110000ccac000002c0c00178254000005818061404a80016062f044061460002c0d230000c12c009b82c0c110000d8014205818220001b394160608800074e70002d30060800006c000584400030a0218000608800061403b002620b0304400036
  | 7, 1, 0 => 0x581970110000c10e0b0e81822000d80dc169803044012401b800161d03044000360581970110006c06e001082c0c000200d8000b0311022030a302c0c5e4b844000370001823232400006c0b03178220001c9dc420b03044000304388416eb03044000371082c0c110006c06e001082c0c110000d8000b0351c220001b00016980304406146
  | 7, 1, 1 => 0x85ca060880006c00058740c000200d8a80b03044001b01b950160608800066b70008416110000c10c001081822000181d8005405818220001b39416060880006087058182200018200eee50581822000d80dc161d03044000304382dd606088000607705bac3a060880006e000581822001d00d8160608800360303b801ca0b0304400886
  | 7, 1, 2 => 0x39416062f00006c00058182000018218000b08800060803b000161d0880006086000740c110000c0ec000581820000d80d8000b5c0440003043000a80b03000080360002c3a110006c06c00032e022000181d80000058189c030a2950160608800060872a02dd6060880006e0b968740c110000dc000005818001204a80016060001006076
  | 7, 1, 3 => 0x8416061880006c000581822000d8bd8012605818000304b00016060886c061460581823230000c10e0b7581823230000dc00000581822030a280016062f8440003605818220001850dee0b0304646000d80dc000b03044000335302c3a2b03044000370015016110000c10c002a01822000181d800e5058440003043001ca060880006076
  | 7, 1, 4 => 0x2c0c110000ceac000b02c0c110000d816065c04400030a3800000b03000082f50000016060200c28a00058187a110000d8172d03046460001b800160691800080360000016100000c10a000001820000181d4420b0304400030a38001606088005e0860002c0c110185010c0005bac0c11000bd8000b7581822030a300016060003406096
  | 7, 1, 5 => 0x160608800b0a000002c2200178214000003044002f03a800000b0880c280850002c0c970880006c000b82c0c110000d8000003044061403ab941606088000614705cc80cb80880006e0005818220001c9d8160608800061403b858160608800360370002c23230000c10c0b0e818220001851c000608c8c000303b00016060880248036
  | 7, 1, 6 => 0x58f42200018218000b03044008401b000160608800072560002d30065b80006c5405818220001851c009005818220001b02e641d0304400037
  | 8, 0, 0 => 0x1082c0c110000d8160608800061460002c2200018214000608800060750002c0c000200d41606088000608605bac0c110000d8160608800360360002c0c110000d41606220440003605a600c110000d8000b030000609505818bc110000d81606088001a0369302c0c110000d8000b0304400125
  | 8, 0, 1 => 0xb03044002f50002c0c11018514160608c8c000360002c0c100000d4a80b03044000367282c0c110000d816060880006076058740c110000d816065c04400036
  | 9, 0, 0 => 0xb0304400035
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 31
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 58
  | 9 => 49
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x377effe21fa003f9c22fffcc06f8009c42d38e7e21fa003f10fd001fce7f820
  | 0, 1 => 0xfc4083eff3c1bff7ff9c22040077817fffffc88107ee7fbf7c61f2007e077817ff
  | 0, 2 => 0xfffc8bfffffffe083f10fd000031807dfe6337c104e20400039e0dff81c806e800
  | 0, 3 => 0xfc43f78e4e2169f7ff9cff041f887e800fc43f40072c1bbf000ef02041f887ef1c
  | 0, 4 => 0xfe73fc1001de0408008c02040000007dfe7bf7c107f3844083fffff041fffff820
  | 0, 5 => 0x63bd2c71ff39fe083f10fd001cb1eefdffe7088104e2169f7f980df001cf66ffe0
  | 0, 6 => 0x9c4080007201bbf7f9efdf041cf06f8000003740001de05fff9e0df001fce7f820
  | 0, 7 => 0x9c43f7effffe440839efdffff3885a000e40374007f39fe0839e0dffbfcf1effdf
  | 0, 8 => 0xffffffff81de0408061020039f8810000fffc88104e20400000ec02fc1cb1ee8c3
  | 0, 9 => 0xe7837f8073c7bff7f960ddf81cf66ffe0e6037fef8c38400839e0df001fce11020
  | 0, 10 => 0x184080000c264007c61020001fffff820ffcfffeff201ba00398cdf041cf06ffc3
  | 0, 11 => 0xfc43f4007fe1fff72710b40013885a71ffffffc1073dfbff82710b4e38c7781020
  | 0, 12 => 0x63bd2c1073dfbe0800ef02fff3881071c9c42d00000c001f039e3df187cf06ffc0
  | 0, 13 => 0x18c000073c7bff7f963ddfbffce11020000003ef80c601f7f9e0dff81cf06f800
  | 0, 14 => 0x9ffc88107ee7fbf7c00000001fff910e3e58f740073c1bff72710b4001f8810000
  | 0, 15 => 0x9c42d38e01180408271020001cc06ff00e6037c0000c60000061c200400006ef1c
  | 1, 0 => 0xe6037c004e2041c73f10fd0013b9da7df9c4083ef81c005f718ef4b1c7cf1effdf
  | 1, 1 => 0xe7b37ff031de9608061f20041cf06ffc3e6037c0073c7be003980dfe013885a700
  | 1, 2 => 0xfc43f40073dfbfffe79c2204030f9003c0003778e4e21fbf718ef4b041fffff820
  | 1, 3 => 0xe40377807ffffffff9e30200138810000fffc8871ce2169c039efdfffff887ef1c
  | 1, 4 => 0x9c42d38e0001bbf7f9e3dff813885a71c187c801e73c7be0018ef4b1c1cc06ff1c
  | 1, 5 => 0x187c80104e2169c7061c2007f3887ef1c9c42d38e01de05f827102000000000000
  | 1, 6 => 0xe40377807201ba002710b4e01ffe1102063bd2c1073dfbe38c61f200413887ef1c
  | 1, 7 => 0xe6037feffffffe08271020000046010201840800ff301be0018ef021c7ffe7ffe0
  | 1, 8 => 0xe58f77ef81de0438c67320fbfc806ef1cfff3fc107201bbc7061f20041cf781020
  | 1, 9 => 0xe6337c1073dfbff8ffff22ffe030007dc1840800e73c7bff7c61c20078031807df
  | 1, 10 => 0x9c42d38fff39fe0827102003fffffffff1bfc8bfff3c7bff7ffff2207fcb1eefdf
  | 1, 11 => 0x63bc0871f319bfcf39e3dff87cc06f800e7bf7c71ff39fe0839e3dff81fff91023
  | 1, 12 => 0xe7837c007201bbf7fffffffc00004a7df000377efce204000061c20041cf66fffc
  | 1, 13 => 0x1870801073dfbffff960dd0013885a000ffc3ffe073d9bff839e0dff81ffe11020
  | 1, 14 => 0x9c42d3efce2169f7c6102000030f9003f9c4080004e21fbc73f10fd001fff91020
  | 1, 15 => 0xfe43fc004e2169c7f960ddf81cf7effe000037400000001c72710fd00030e10020
  | 2, 0 => 0x9c4083eff301be0039e3dff87f8e7e820fffc8bff8c38400839e0dffbfcf06ffdf
  | 2, 1 => 0xfc43f78000c601f7f9efdffc6000007df9c42d38e0001bbf03fff220413887efdc
  | 2, 2 => 0xe6337c107201ba0039e0dff8030e1003cfe43fc004e21fbc7006300f81cf06ffc0
  | 2, 3 => 0xffc3fc00000001f7f9e3dffbe0006efdcfc43f40031de963839e0dfe00c77a58e0
  | 2, 4 => 0x3c0011ffff6dcf006300187f887e800fe73ff9e0001ba003f90ff001ffffffe0
  | 2, 5 => 0xfff3fff000000030ff9cffe78000000009c72d39e00000007c0ef02fff3ce5b73c
  | 2, 6 => 0xffffff9e7ff9fff83f7320fbf3885a71cfc43f40ffff9fff83fffffe79f887ef1c
  | 2, 7 => 0xfffffff07e21fa00000f00047fc87ff1cfffedbffffe044003ffcffff800600020
  | 2, 8 => 0xffc3ffe00001ba0000030003ffce7fffffff3fff07fffffff3fff221c7fce7f820
  | 2, 9 => 0x3bc087180000007ff10fd001fb9fefdffc43f7807f39fe08008c020413b9da7df
  | 2, 10 => 0xfffffc71ffe1fff73f90ff001fffff820fe73fc107f39fe083ff3fffbfffe7fffc
  | 2, 11 => 0x18c03ef801e000fff9cff041fce7f820fffffff000000000ff73200000018001f
  | 2, 12 => 0xfc43f78e7e21fbc7000000fbfcf06ffc0fffffc107fffffff27ffb6ffff8810000
  | 2, 13 => 0xfffffc107ff9fff8006300187ffffffe0fc7ff411fffe44083f9cff041ff87f800
  | 2, 14 => 0xfe73ff9e7f39ffc83fffff041f887ef1cffc3ffe07fffffcf0003000060006efc0
  | 2, 15 => 0xfe73fc1fff384408008c02e780018001ffe43fc007f39fe083f13fd03e031807df
  | 3, 0 => 0xfffffc107f39ffcf000000001fb9fe800ffc3ffe000000030c0000003fcf06ffc0
  | 3, 1 => 0x1bc03ffcf396c083fffffff9ff87ffdcfc43f7efff3ffe08e713b4e3ffce7f820
  | 3, 2 => 0x7201ba00000c00041fff91023fe73fc107fffffcf3f73fd187f887e800
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3fdf7fc95f0a28d9cc05140c0039408ed6d38e7c95fefbf3f5c0d206ce1f965
  | 0, 1 => 0xf9281cb2e3c18ff94d9c000006051f96ffffc0208185271040e1f3807e0da83d75
  | 0, 2 => 0xffff034d7ffe710433f7c0d35931e069a06501cb2c76a010431e0c7f8182060280
  | 0, 3 => 0xcfdfd3cf476b6fdf7fdeff7df1da804103020e000004001000c0a000019fae0698
  | 0, 4 => 0xff7be145036a010433d6c77de00003965c7d41ebafffa01043ffff8d35fffe069a
  | 0, 5 => 0x71292c71fffbfffd41940000001080410ff780000476be9e7b1c0c77819fb63fef
  | 0, 6 => 0x8ed41ebae0818ef971f5c0d218f003d400000fcb2e7ef81a6b1e0c0d01ffee0690
  | 0, 7 => 0x8ed7ffff9b7a010431f5c7feb1da9a514000000001b38700031e0c7f958f0e3fd0
  | 0, 8 => 0x36f4feba836a0f5d4e1d38039f2500000ffff034d476b018601b407acb82160282
  | 0, 9 => 0xc7821fa067c78ff6b060c0d018f063fe106031de51838700971e0c7f817de80410
  | 0, 10 => 0x3020e0001c1670068e0a38015fff9fd75ffafffed648580a2b1d4c77cb8f063fe1
  | 0, 11 => 0xf92b014067ebeff723b5308211dade73f36f4febae3eb8ff401b534a28e2500000
  | 0, 12 => 0x71292041036a0f5433f7c7fff1dac06188ed6c30c64c581a291c2473840d003d40
  | 0, 13 => 0xc98c020803420f543263c0d35fff80410000301450042010433e2c7f958f000400
  | 0, 14 => 0x8ed402087cd7f1a6b242c0515fffa0492c98f034867c78ff6a3b5b4e39f256028a
  | 0, 15 => 0xcfdfd3cf03280e5973f7008210d043f4006001cb2e4c781a68e1e3805e0007fbef
  | 1, 0 => 0xcf0b1de5476a09453e4ac05159fbfa79e8ed41eba836a0f550c080b0c38f0e3fda
  | 1, 1 => 0xc7d31ff2b8949638ce1f3806b8f063fc2c7001ca067c781a6b1e0c7f811dac2710
  | 1, 2 => 0xc903c144036a0f5d63b50082070f9c01e0002fdb6c76bfff79c4a08001ffffffff
  | 1, 3 => 0x868213807fff8ff6b3e3008211da98418fffc0208476b69c533f7c7fffffffe79e
  | 1, 4 => 0x8ed6f39ee485fefbf3e3c7fb51dac2718387ce01ee7c60f541c4a431811d0c3f58
  | 1, 5 => 0x387ce008476b61860c1c3805f1dadff7dcfded38e036a0f5433f7c0d3400003965
  | 1, 6 => 0xc78313c0648580a023b5b4e31ffe8041071282c30e08186b84e1f380351dafe79e
  | 1, 7 => 0x6001cb2fffff1a401b5008200ca000003828e01783018ef01c4a40105efe7ffe5
  | 1, 8 => 0xc1870348000006187e6bf8d359f1e279af7f3e34063eb89e50e1f3807f8fa80410
  | 1, 9 => 0x6501ca063c18ff87fff00821930e0698387ce00f67c781a68e1d3807b931e3fff
  | 1, 10 => 0x8ed6d39e9b380e5023b53887fffffc69a36f4febae3c38ffd7fff008359f1e279a
  | 1, 11 => 0x71280c30c36b0fdd71e2c7f840c00000006001cb09b39fefbf3e3c7fa1fff80412
  | 1, 12 => 0x6801ea0608180a2bfffc7fa00005bb6d0000fcb2c76a09450e1e3804b8fae3ff5
  | 1, 13 => 0x3070000067c78ffef060c0d019217828affabffe563e98ff031e0c7fcbefe00400
  | 1, 14 => 0x8ed7dfffc76b69c70c1c3800860e9c0358ed4c20a476bfffffe4a38001fff9c435
  | 1, 15 => 0x3620fca0476b69c7b1e0c4f018fae3ff50003fdf7e4c781a6a3b53faea60e1c000
  | 2, 0 => 0x8ed7034d638180a031e0c7f81f2f7c2affffc1eba9c3c7002b1e0c7fdf8f063fc0
  | 2, 1 => 0xffff13c800420f5d71e2c7fc600063bef8ed6dfbe8001fef97fff388351daffffd
  | 2, 2 => 0x6001cb0e0818ef031e0c0d0070f9c03f0650dca2476b79c73263c0d219f163fc0
  | 2, 3 => 0xcfd7c34c648580a2b3e3c7ffe0007fbedf92be157b894963871e0c4f00e25258c2
  | 2, 4 => 0x30282011ffff69c71042401046ce1e104bef6ffbe8001f0a2b3d4f7799ffffffda
  | 2, 5 => 0xf7f31fe000008020bfffffffe0001c025bef6f39e80000002b263c3df71dadbf7d
  | 2, 6 => 0xfffff3cf7ffdfff2be6bc0d357dfde71ef92be157fffdfffbffffbfefb7dede71c
  | 2, 7 => 0xfffffffadc1170820000000437dedff5cffffd3cf7fd401003ffdffffa00a00025
  | 2, 8 => 0xf7a3ffe0000070000203000346ce1f965fffbfff2ffffeff73fff038e3fef1f965
  | 2, 9 => 0x41090c718000700bfc48f8501ffffe79ef7f3f3c25f7b71860000030c31dada71c
  | 2, 10 => 0x3670fcb2fffffff7bfdeff79dfffdc618ff73fdf69f3c7e5bf3f7f7fbdffffffff
  | 2, 11 => 0xc98fe35f802a000d7fdeff7ca6ce1b944ffffffff80001008fe6b008201019c03f
  | 2, 12 => 0xffffd3ce7fff79c70000000018f07ffe5fffcf28a7ffffff7a3b5b7efa60400000
  | 2, 13 => 0xfffcdeaa7bf9fff0000000001ffffffd0f92be155fffe0f5d7fdeff7959fa9bd54
  | 2, 14 => 0xbef6dfae5f7b0fd43fff3faa1ffefe79cf7f3ffe27fff79c70002000040007fbca
  | 2, 15 => 0x3670fcb79b380e5941b507aea000800103670fca27fbd8ef03e4bf8534010e069a
  | 3, 0 => 0xffffc34c5f7b79c7324200001f35fc69affab1fe00000061840000004b8f07ffca
  | 3, 1 => 0xf9af235d83286e597fffffffbffefffdcf92be1451b3c7e59e3b7b4e3c6ce1e104
  | 3, 2 => 0x30008400c0808043fff844333670fca07ffffffffe4af8515fff9e514
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 33 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 33 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 407 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 407 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 407 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 407 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 9 0) :: stateWiresD n (ids >>> 9)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 9 0) :: stateWiresS n (ids >>> 9)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 26
  | 5 => 1241
  | 6 => 2435
  | 7 => 479
  | 8 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf9c6325af19b8fd7f0d3f06edd7d55c1dc17f155da6ce439d775f745d51f74afcfb4134ecf16f81acbe38f20c2eef7ddbdd47c82b2e21d70b28bf266868bff8c75578c92648c24786191545a5b1806fb2f8de08126cc788a20aff57d1be33e3e17709b5e14eb5fcd
  | 5, 0 => 0xc85256d0c599a090c38efc50c37d9cd0c1ad5710c126dd00c0e8f3a0bbc24b90b929bcf0b526b9e0b3350fa0aa129480a93af490a78b9750a105bd409fa18de09dd912509cc8b7e0982a45709754a0a096c77f9095023e2092ea5f508bb2bbb08a524eb088ca3910848abcb0815f1a507e9fb13077b5260077477d70756562c0744801106ad1e9906a8555f06722b4f0655d92f061d8aa30605a8370523aabc04bd17710465887b0440a140042d554903f026fd039d170903425ce702d87595028d543f02771cd9026f7ea30251cd010210cdeb01f0347401608e450122ea9000f4937200beac1800a131bd0060933a004942e100325233000ea34e00007bfd
  | 5, 1 => 0x1864266f180575b717f35b5417e69a81179e36b01730f6bc172afb8e16e810f216abfb161698f7941671c000167155ff164faec7164a8ee9163a46dc161a56fd15fffa9415fd7ae315f1780415e90f2d15bba645159a822e158cb618155c33f9152e05601479853d144f7cf114278461141ad4851408683813ecd6f213b6960d1340a17d12f9bb5511e1968a1192374e1155832b1135ddcc10d95ab610bc193d1088182110059e010ff8e9810fec133e0fe825670fe383630fdc8ad10fac7ac70f84b71a0f5770040f2f613b0ecc112e0eb394630e9283190e8f1b8b0e3b94c50e298b700df92cb30dac06140d77e0280d1357050cb67a640c8f42d00c8eebb2
  | 5, 2 => 0x23bbdd15238463902375f199234b39ad23442c032333257e2303157422e9de3a22b35e8f22a464bc2286e2db226acd08225f670b222f91872204478521fbe65a21f62af321a67636219d1323217ebc0120f86f0420e9910f20bb71d52091f000207c38b1206fa5ed205cc11d2052e9431fd6a49d1f8f29031f11ae301e89eba71e29990f1dfaa2761df14f051dee99fd1dedc8ad1dc11f9d1d99133d1d8f17f51d53e53c1d3da1e21d2e3b9a1d1229431d0434671ce74c2c1cae7afb1c8f7de51c67022d1c43610d1bde04401b66f0871a6ca8581a317d911a09808219e9e42d19c8c5fc19acfc1f19a56a32192e727d192098441918cb9618b50ef7187ade04
  | 5, 3 => 0x31f36bba31be8e3431621c3f31599d4b3159427d30ef5b2b30a8677b2fa664f02f6409182f4dac7f2f3bfa4f2f1debb22e0fa1402de465e32de2902e2d9251832d7c2ff32d2ffa922d016a772cff9e0c2c9410582c8e63e92c6dd3f42c6175072c1882392c0fc8852c00c18c2bde62f72bb52d5a2b80e3982b29d1752a8dd4af2a8b97162a7454f329cf4121299cc6f4297d4b2e294fba6a293eaa4028ec2f5d28d8702228bc9e7228938e01288b2822285a208627716f32274318142713f20e25a9ce3525a9c1d12552f7012535970d251e595624e4ebdb24e16d5824d74cec247a7e3e246b3a15245559f92422941c2412b3ea23fe67a823e60e3023c11400
  | 5, 4 => 0x41392adb412a84c640f31a5e4051d3953fd6c7363f80805d3f568ab73f539aab3f39ae9d3f11307a3ef7d9ff3ef264443e9233e53e34dade3def0bc63ddb33f23dc0d87b3d4f20933d049a743cd14adb3ccd48333c2ab5b73bf225193be4b4bd3bc3e6c23b3845263af806e43ad58a553acd5ffa3ab4abe53a600f1b3a372b1e3a24ad3d3a2314f139cb025e39b20346396f392d3962cea33956b3c839564ec4390ca23a3876b89b3740c95036f90fdf36b3c70a367fbd94367256dd3665dc4435faff6935f245b535dd7d8835da31993592c64e357eccd035788ad134c148fe347051df34421b7c33fa87f53358d99433364c9833216f2c3321277032a4ee94
  | 5, 5 => 0x4e13d6ee4dc549ef4d5bd7454d50fd0d4cc5d3da4c633ce74c4998ec4be546e74be027974bba42a94b5ee8ac4b3660154b316e994aed6a994ad2bde14a8920714a8420724a4e97a049f9baf849d6584149189ed3490bfad248e960fb48d5677d48999bdc488ab043480d9b0447ecdc2247b8ad9447b36ea74798b6294734f5f84713610e4712da5746b993fd46a781e946999a434689e814467ad7a94648d13146429c43460d86e445816c3d4547d4e34537c6b244be328044afdd2a449fb971449edf0b446571904461f30d444174144437877643e2c35c43c3f68e4361076f42f6774e42e356aa42a5a7344233e444422c88e241e030fc41b06599418bc489
  | 5, 6 => 0x5d810a665d5bb9a75d52dfe55d37a9565c024f865be944fd5baa91565a43f4b75a2e30625a26ae1b59e07bb959b6f21959b17df259454fbe593ba224590ed2de58f67df65879563258616ae7583d3cf9582dfb5a5814cd2d57af2e7257a7c71f57395e09570da8b856aef800566b470e5636de39560db61155fb87a655dc814855cdd4235514644f54a65371547d4fff5473534a543114d053ef87fb53d013f953c8ccdd5363749c533cb97e530b74db52d95f495291ae1d528307f752752780524b84a05248fef152059abe51c8142651a36b9d5192efb851387b645117732850c6938e5042a043503375fa4ef589ba4ecfc6c24e9e02244e8641774e1ba2a8
  | 5, 7 => 0x6a7bb3a36a7188516a242e3169fdf77969e26e9269a670a3695181d46930b02569246ed0690b604d688aabbc685adb43682ff197681a219167feea3b67e2a04867783f646771cf6267518446674622a86726aea6671f678a670f66586706dd1266c0b6d266ba0f496693542b665b5e916634ac316634a373661a1ff866127ef065dc3b1565cbc22d65b72f9a656b876b65534c4465392ae6653667d8651da47064ed07c164cc80866455fb3364092b4b63eb3cad63cf6c9163993af063735ed86370bbd9629315c4626ea9136267066a6219c07961dc99f561c1332d60ab0a7b5ffc3f905fe8f84e5fc3f3735e7b1dc35e27861c5e1c6d0b5ddfbb1e5d9b48db
  | 5, 8 => 0x79194a2f7907652c78f8194e78b7b2d2788d0285782e51cd78231b3378200bf87803523e77c46a7b7754868b773e725076ed86bd76cd8ca075fa5e2175ebccc37549ea967517cdda750766767500753e74e2469474c10b9f74b91d2273700db07352da3d734952927348d61c72f16d1972ef4fa2721233d270f1e388709956d9709332d06ffa9bbd6fc61bce6fc4f4a76f9a402f6f6ef2aa6f4395556f0226546eaa85556e87d0ae6e73fa6c6e45d8576dca18b06db29a366daa03016da453506d507c866d38a14d6d0d586d6cef912e6cd4178b6cd3f2c96cbf3b836cad661f6b87f51f6b76af486b6726e06b3550aa6b20a0526b0954886ae830716adb1381
  | 5, 9 => 0x86c6a85d86c17bc786b5969d869fed3f868f271486884ef486413c8785fe566685ea6c4d85c8f85984b9b09b84a82d49848fb5f98474bef68425cea7836bc26282f9e63f82a71451824f18ba8201200281ef2ec881e78c1f81a26f4a816480008141b8e28120b35d80d9b7c7808b917f806e9a6080462bdb803577667fe77b237fda2b907fb370727fae59ea7f22468b7f04ed517ef2b1a77e6ec4e87e6e993d7e4992b27e4549697e405f107dab303e7d6e3eeb7d1db9a07ccdd8fc7c90c6577c5ea7417c3af89c7b6c5a697af501f07ad7f2027abbfe357aa66a3e7a90e6b57a7faf207a7029597a362b027a1e3a5179a55d8e798b46de7974d27c792c9626
  | 5, 10 => 0x9298172e9279d87b9278e1389275ba8b921e0923921a308091ec9d0a918c1f99914767fb9140abc39130054090ba533f90a31a3390859f249077a76490025a288ff83d8c8fd87eb58f533d068f233f8c8edf9a5a8ea82ff28ea7b8328e2e8caf8e2a43758e03d3768df6bd908df3fafb8db3e82a8dabd6c28d6455dc8d24d9058d138e568ce56d708c4eb3fb8c45d4718bf003438b84ec7a8b5bd9fd8b59eceb8b39b1518ae7ac958ab5d65f8aa47fd58aa126078a7aa74c8a69d0d18a24274d89c57695899551a48991f7ca88f60c0388e76aa188e15bab889689fb887815708841d48b88152990881524af8809a75787fbecee87b966e6872e01f086cba6c0
  | 5, 11 => 0x9f80b55f9f797a779f6a43c49f5157909f2edf9f9eaf1f009e53c3f29e1040f79de985d99dc9e8be9db7f1b39daa31139d7c38a19d4f63429d047e5f9c8611d09c4824579bd249519a67d3e29a1e2cea99fc58f0999f66df996b7d959936cf779925e343992451049877085197e650a697914abb9785f5299781928796946ff6965c4b1b9659eb689628286695fce8e795b0c3e09597febc956eda609565e2009525e64294f909f794dd0f8a94dc3b0594d9cea194d80254949c0a089498538f947b77759470b1fa94458842943d141f940aef3a93f06ec793e98dde93c5350d933711539304f49792d69d7992d2158592c95bd192ba54d892ab5a6792a643df
  | 5, 12 => 0xadf9eae8adf22b03adee8944adc00e47ad67302ead615d8fad346af5ad2415feacf57562ac8f620fac624968ac619327ac24c219abfca643abe1ec29ab98fd7fab12e4f7a99ce9f6a97ec313a892afa2a867f056a84d3db3a84ad7cba79932e3a76c07ada700c84fa6acc1dda6653c2da64371b8a6136221a608d4a9a5e57b8ea5900123a57ad0a8a5759159a5684c59a55e8d03a4ecbb25a4e2ba46a4b68ae1a4aeaeb6a4869feda47fc0a9a4353d8fa4205ca2a3e65a3da39c0815a35a46dea32f1962a312f832a2f02cc6a1b26f5aa18f187fa1603828a13067c7a113636ba1125235a0a3c0b7a08c000aa0863ed6a025e706a0206c24a00a2b5b9f9c45e3
  | 5, 13 => 0xbbc03476bb922986bb465720ba759808ba3c2a8dba16e750b9f5d625b9dd79d5b9ac98abb8be6a1cb8b527b0b8aa779bb881a772b8753ef2b863494bb8049893b7f45a4bb7dad59eb6fa5cd5b6c7111ab693f20ab62efb81b603b3d1b5da2fe7b5af1d06b587dfdcb5717e0cb5254638b4e667b5b4a6af1cb49b099eb48b9be3b47edd3bb468ece2b444dee4b41e35a8b40a3c2ab3dcd983b3b4bc20b3922249b37e28cbb37c81b3b340f24ab2857a4cb257232eb226c994b1a708f5b1546724b1504337b10e8c60b1082aecb0ce2c95b0bdfdbdb0afdba8b0895361b0410d91afe8a8a8af7648c1af589e78af112aecaeea3562ae60200fae2b2713ae09c8bd
  | 5, 14 => 0xc654172fc638c7e4c6382b7bc608acb4c5d4d09dc5ccca5ec59e49b1c534b10fc4d60057c4b770ebc4922113c47a246bc46a1881c3f73e56c3ee110cc3b5c344c3a0e257c396635bc380c838c366dff2c3572a9fc33f4355c2ff002ac2f3be63c2e185cfc2a7b14fc2a2d849c250886dc2476382c240d00fc221c5cec1e21f57c1d9cb14c1b66a06c19650edc18f0d0bc1812462c174da01c12055ddc102f9acc0e04167c0bdcadbc0b3069ac0a46536c092d7eac073c887c066c03fbfb54368bf8b2084bed9d61ebeb5a9afbe9963b5be90e774be75d928be643065be05c522bcb83ecabcaa5343bc841e61bc255142bc069785bbe94a4fbbd3da09bbc9e69e
  | 5, 15 => 0xd2cbe847d2a65f45d29cbb78d277b693d25262bdd25048a5d1ea9816d1c828d8d08e462fd089c573d074837bd05f6af8d04a61a1d000edf0cfb88ecbcfac48f8cfa6b29ecfa23d38cef6ce76ced5b2eececf96e2cece0f9dce782ddfcdd5df9ecdcde70fcdc8f9a4cda82154cd9c7223cd4912f6cd45c535cd4093fcccfcf5cacce1e344cce0355dcc9f4648cc67dbe0cc30004fcb31704bcad2bf93caa7d98cc9ea8cb7c9e77164c9cf12e6c9289dfbc9148fcbc90e41f1c8eb8336c8e72348c8b780f0c893e457c88d8b4ac88a8c19c8887c6cc87be0e5c868fa3cc845fc49c81d302dc80e2ae9c80316e3c7e23690c7c93478c78b55d8c6b780c0c67d86bf
  | 5, 16 => 0xe185cb67e111815be10f92c0e0b2d0a3e08c3c29e02eee0fe00f8e5fdff4dfbfdf71461ede66ee0eddfe7439ddacd9aedd70af31dd6e3d1adc7f38a8dc6a9fc0dc421de3dc3dbdf5dc384bc0dc2087f0dc0bef08dbda7165dbba088adbb7961edb8eeacadb64c596db60ec56db12af3bdb0e301bdb0614dedaf33259da9f1395da4062ddda398f82d9f61dbdd9bcb042d98ec628d94c0124d8c4e5c6d853a757d84350b2d7fd2fdfd7dfd7b4d7a22e33d79e352ed681c378d64a5910d62d2b04d5f6ea1fd59dfe2fd56905a4d56418a1d4e20f12d4d7bf0fd48bb2a3d483abfcd4647b0fd44f31f1d44f18b1d41bf709d3e97297d39ebb5dd38ac1dfd3749a04
  | 5, 17 => 0xee41159eede9b515eda64c3bed853a0ced35f4afecdbb786ecce28c1ecc6c57aeca9e150ec872ca9ec1fcbfdebdc1242ebc974abeb7efe52eb330b31eaf18b51eaeeed29eae81369eacd2637ea6371c6ea30959cea1d7d1bea021ea2e9cd8c8ae987511ae9760b43e906f45ee8f980e6e8cd86e3e8bab34ee89fc0ace8951580e893f830e85c0296e8354778e800dee5e7da46a9e7c922bae7839c98e780b900e6fe28b8e6da76b8e6902621e6018ae5e6016812e5c81d6ae5a8a3b6e52bb39be51ecf66e4e2820be4c01b8be4accf94e48a2c96e476dd5be3faaa20e3e339b9e3d67993e357efe0e335c3d3e2fa4938e2cbdc81e208aa12e1e00890e1de14ae
  | 5, 18 => 0xfad2f0c3fab82ab5fa556b67f8ad116cf89a3adef86866cff8066d54f74a8e9bf71871dff705609af6f77549f6f323f1f6d38105f6ce6388f6b9c127f686f678f67e160af6062cabf602492df5ccfe71f54d4123f512921ff4f9cdbef4eff3a7f4cce89bf4bf56f8f4b668a6f4b581d9f4b57bb1f496aba4f47cfb2bf3f9ba1cf3ede564f3edba78f3e500c4f3831392f306c271f2c6eff6f1d54630f1c6bfd3f1c598acf174680ef160c154f15e3fc4f148ae8df13fb657f10648dcf064c800f007b6d7efaf9f4fef704ea4ef417cd4ef18e3f6ef0e30cbeea9bd80ee8c5790ee82e9fbee78984fee739186ee72fa32ee58fa21ee58d64bee501c97ee4e9552
  | 5, 19 => 0xffebcba5ffd3a17bffa1cb45ff9bd12aff7b6ce3ff43ffacff2be5eaff1cbc2bfe641124fe3b9ca1fe337475fe1d3a7dfdf8b9c2fdba0c73fdadb5e5fce55b24fcd29092fcb67c33fc286dacfbb29d43fb8be225fb757681fb5a4180fb56e53efb4755d9
  | 6, 0 => 0x517b76b05157b96050f1fe6050e28a3050d8bc204fcb53c04e366e104d5218f04d4008404c6b1f1049cbf210491b0da048f46e10472cc6e042cf214041496a10411d7ce03fa344103ef1f7e03b7da4a03b73bf203b5e5e903b3271603b228ee03911f2c034ce49b03425ce7031b25530314362802c3bc5002b8b7ef02b48e2d02aad8e5029882820286ce5402723e83024a0fb702361b6b022ab9e1021d47f101fa9aa101d0f5b501bb25e70195e53b018ad87d018aaa500171deaa0165ceae0141b99c01373483012c27c501280c230122ea9001132df20106f64c00ec6a2800d87eee009b257f009074e8008f3d94005b5bd0003c74c7003c272b0001b54d
  | 6, 1 => 0xe4b342b0e3b84b60e2f53140defae890de2d2c40dcb5fe30d9898af0d74921e0d64d7280d14f4620cfe2d5a0c7219fb0c6f88b80c5825150b8878a80b0a0d470afefb050afec7cd0af6b0080ae199e90ac05f1b0a972e000a867dba0a7df9e80a78b9750a4278900a301ddf09dd977109c199810984fdea0970c895092ea5f50928ea7208fadac108f8b39008b7a6f208b46d5108a85a0f089c2b3c0844a0cf07fdf76107dfadf107b2323b076f160c076526b507349094072d9afa07297cf506f6912806e00d0c06c2f346066a834f06310fda0605056705e3f4b205af5d5705a67f1105933f2905768851056dd09e055b65f4055432a50535e2e60531d836
  | 6, 2 => 0x14bc695b14b9d994148ece6b147a7c801479853d1468faea145db8a3145aaf3b141ad485140a4a3213d5fedd1395f3d313856e1d1376ca0e135345c51351829f132db72a1321477512f33d6d12d5171f12c4db9712b473af126cd10d1251cebb124a7635121598db120126f811ec1f3611defc601177b3ff116633f211600bd7114b0e9c1147a3e5112b18e11123e3911117368110e8f32d10bb66021082d00110766a84105d2f62105bb5b4104cab7310148b42100909680ffe7eaa0ff49f000feef3230fe7e4e10fbe106d0fba35d60fac7ac70f85a7b30f70c5ed0f0378ec0ef87acb0eefe14a0ed4e4720ea9e4e30e9fcc080e9a356e0e7784450e62201a
  | 6, 3 => 0x1dbc35f61d9c00c21d6fa7dd1d6ca59f1cfd437f1cf1fb411ca87acc1c94652e1c751f171c6806ef1c4f4e3d1c47f0511bf2c4b61bf09d851be6ac791bc09ac41b9a05171b7ee5bc1b5e3fd31b2407d71b1d00451b19cc521b028c6d1af01f9f1acbddc71a3237dc1a1532651a0980821982d9d5195a01f61944d73e193e283a1921bd3718f9c53018d360d118aacd52189e0a8e18784f2a1847263617c75c4117b57ff61797c5f9175e0a391756a91c170c809616e1cfe616da72a61698f794168911df1675c5e816738ba5167320da16462c47163e719b163c630c162990ae15ef8e4915ef1d2f15cfa29315b1d09a1568afa615538b3d14f4da8514d4b14a
  | 6, 4 => 0x24758bc5246dcaf124393d13241d2fd82418867823f6fad723b46a662390e3a8237ab9f62378e5042329fa63231cfd91231235b122fc51ee22e54d9c22dc426022d391ad22d0d71322bc3ffd22b46f1f22a464bc229bab08228ca40f2286e2db2249cecd223d444522023a5521eb1e1521d4889f21b813a8219c46662197575a217fc2c02176a977216aae5121232dd1211ccc7b2119b732208f835e2086231f2021a2ef1ffe542a1fd668481fca8cc31fc942531fb28f181f823b021f4174111f271df01f2029b81f13c5cd1f0c50991eff1a811ee1a9111ecb16ee1e82f8591e5595b21e5417921e48fa021e21e6bd1df6e4fa1ddcec521dd0329a1dbce6a3
  | 6, 5 => 0x2c455e992c3a9b8b2c2385d22c19f4872c0724b12c00dc7b2bfff00a2be61d052bacaf8a2b93e28d2b538c662b3f102b2af890b62af292e22aeef4582aee52652ad412d02aad0c422a974b4e2a948fab2a8a92fc2a60e2bc2a5bd9fa2a25319e29ebc42329ea52e629dca44d29c397c829950c48296ca59d296222f92905839f28ff4b5d28fc5d39289ef640287337fe28698303285d9db1283512b027f8b3f827c81db427b45350277e7df2277e7d162754686627426948271fcd3a26a81d4c268b8522267220ee26496c9426460bbe25d530de25bbc8ca25ac5da425a317f425a110e2255aeae3254e209f252fb56b2514508a251240ee25052946248b1797
  | 6, 6 => 0x32ebfd3a32e8283432d706b732bf8f60327c7d04327939dc3273786b32624a78324643793241f0a7322c839b31f7e2b431d799a231a0703c31961e90316ca4eb3159427d313317703125676531123df830ead96730e6b9a730ce9ad130c6b6ad307a0564305fd654305a54b8303c0f3a2fe4d7d62fd654342f9ed8a72f8f29322f76ac392f3fda462f3e96222f349eed2eff6b282ed5ee352ed34e2f2eaad29f2e6913092e57ce512e4eda6b2e2278742dff35142de502ba2de2902e2dd851c72db911722db5b2dd2dab4eb12d9b5d922d96e7962d9141f42d8447b82d79a10f2d3836de2d299f7e2cb60edd2c9b71eb2c9799052c7ecc142c7eb30f2c575e25
  | 6, 7 => 0x39bf3959399ca66b393df5b3390efd91390346af38e83da238a4bb4c3868db9b38481177382e90ec382d598f3811613137dad3ec37d9ef163794aa803775b1f9376f2125374d8fff3737e5393732628f371519cd370e908436f9827136f308cd36d72ed136afdfcc36ac545b367fbd94367530c83658d95a364d22af36487f0136160fa3360b483c35dd7d8835d3bf1935b5602535b0deb035abe04d3599c8e6358d480d3585252f357eccd035502848352ee4753508295734edaf9d34e41ba734d6177a34cf4cd834b940093494305b3479c87e347764e4345e0d40341b17c6340f5420337ede0f33783d9c33720f1b3350e73c332976b2331e212e33019745
  | 6, 8 => 0x40da7a2340c826e740bdfdd040bda86c40a3b386408ed18b408d101340803a2b405811df4031ea7140218973401583393fc98de63f935be03f539aab3f40a2ee3f3c26343f104ba43f01658a3ee689ae3ee3e92a3ec988593eb3ecdd3eac16163e622ec63e496fb53e408a703e356db83e2b4c813e0a75e93e037e0e3deba0da3de6de4d3dcba3d53dc97fb73dc0d87b3da26c723d965a133d759f8a3d6cf31d3d6b2af63d3a2a623d009e5e3ccc34383cb983e73ca83e843ca5791a3c9d942f3c747e613c23597c3c20859d3bfb07063bd667f53bc876063bc01db03ba8b4023abb85a03aa27bf73a6afba73a63ed503a1af7bb3a0864e23a053c9839d24c98
  | 6, 9 => 0x4676e5bb466bdf45465be7e8465831f2464297e746311eac4628a30145fb4db545eeb51145e3e72f45d317b145cfd48945c9f24945b8e52545ab9a4845a8293b45a50b4d459f59df459ba3ac45816c3d457123d1453c4e7f452036164504ddae4502f49d44f43c8244985a3144837adb445c033044512c72444e756c4441741444099ede43ee50a643e2c35c43bc545e43b70e0b4392a9e7438ca306437d8b7f43420936433f0ae2433ec29143039db142f5735442e5c3df42b67b934287132742515cc8423eb04c421f0a7a420d447942016d4c41f4747241dd90fb41d05fc541c059c241bdc9fa4161f1cb4156726541550e544146c460411a626940f1f83f
  | 6, 10 => 0x4c63fd0b4c59e15c4c441bc14c06e7864bfb30a44be2fcf84bd0c8e04b9a7a3c4b3ffb6c4b3089c34b29f2c94b2483164aeb452d4ae8de084ad1d90b4abf1a164abdd9484a9118094a77e8404a751f1f4a6d9bee4a5ba75d4a501a0d4a4c61294a31c5e94a17d1034a15156049ff8d3249e1687149af7407499f19ae4988a75049682b9c495d2a02494d8c10494068f6492a59c64915696748f39a7248ecfa7148eb697848cb8ba9488e9346487fd1124869cbeb4853f6a9482b45f948219e1547ecd01347da1014479f329a479403184779459b4774051e4768f1bf4748a369473ecbde47355260471c0ff346eedbc446dcde60468e04a44680115f467afffc
  | 6, 11 => 0x53c8ccdd53c33409539b9d7b5363749c533cb97e531d45d15313372b52f294d052d884c652b486735289d0275269a725526000d1523410295204fa0351b16e5151ad095051abd6d251786869515b11a05117c4ff50f6580250ed631850daa48450b2e95b50b2909e507c98305078d1e450741f9d506b030a505ba46d5042a04350105b7e4fef30ad4fabcb244fa482f14f8a1fd64f6591ec4f1fb7c54f186f924f0d1d9e4ee877534ed6b9b24ec05ffb4ebe8c6e4eafa2294e9d74824e7beb484e40201d4e0c57614d7dbc5b4d7d741a4d79e1c44d7305674d72898d4d4b5b834d3638924d3071db4d1ec3624d0dd1664ce6abbb4c9d5bc64c9490604c65983e
  | 6, 12 => 0x5a712f905a36b5d35a36808c5a293d5a5a15c6f359f7ec1559e07bb959c0651059bc2f7e595dcf5f594ac70859414839592f979c5900d55958f4e89858e0758158cd398258add89e588d557b58684bb25842d63c582cf1e15821c53f581f1d51580a123e5805f67257c8972c57c1561857bb8f1a579ca909579256475791265b5760398b574216ff573df85157339f055730a17d56c8c1ec56b603a056aff05556adc92456ac8f8b56955d3e566d8bcb564fd5f6560bacf75608ccd056044b0855c338d155a924d555a1cd22558a230a5561144c5553781c554cbd51551a4e9b5507004654a84f8e54a275ab545cd50b5433379353fa4e3353e93c9c53dd7219
  | 6, 13 => 0x603e83856031ac03602e360b60097abb6005bb5b5ffc3f905fea92455fd838bb5faaca035fa40b1e5f8585315f4a139b5f423ef65f3e9b105f0a77245efac67f5eeff0d05eb2aa325e73c1485e6cfb575e61ee995e540abd5e3f78b55e2e70655e21dcbe5e15b4c35e1119a45df502ea5df184675de2b3a25de14edd5dcbb9cc5dc9f56a5db7040b5da6b4ba5da408b75d9b48db5d723b9b5d5391525d4804025d4652ef5d330abd5d3271ec5cd1aec05cb0fdbf5ca835075c9955605c9703a35c5dc26e5c4d967a5c4ce0575c2226565c1735ae5c0b52ae5bc3759e5bb566f35b9ff6d75b88c69a5b721f565b2a7ddb5b21a1765acfe0485a95668b5a8ae11a
  | 6, 14 => 0x66e9777466c80b7566ad7399669c95a86698af9d668a8a7b6685bbcb6634ac316621603a65ec1daf65dc6d9d65b8335c65b1a4616579abe6653667d86520041065141454650bbeb0650808fe65024caf64d4598e64cc808664a95846648c8d73646ea9426432b50c642a8718642a505d63f8690063ee41f763e0ba4f63cb9fa563cb619563973833638a24936384b827634ea3cd63404b29630d28bb62fe02b962d1ecdc62bc2c9962a98c31627d952d6244e6ba62327c106221f61b620abc3061f20e0061c1332d61b7d0a061a947136196baca6195e2bc6186961a616ab23c614d5e5f61305b966127e5626124e65261229c2e60edb66460e8edea60c6359a
  | 6, 15 => 0x6db29a366db25d066db24d986d537d9a6d281fbe6d1a6a7a6cfe42106cef912e6cdb3f316cd277066ccab9e86cb46a0c6ca6b3576c68f0a36c6881536c3399cb6c1a9ff86be3f0286b9292336b8e3c296b87bae46b76af486b4a802d6b43e6cd6b041d1e6aebf3906adfe9d76ac081216ab4ca2a6aaa787e6a9840066a8a39b26a8910506a40a4e46a3e5efd69fdb38469f2f2c169c86e6969c42678698d4733695f393b6921a5eb691012f5690fdb04690b87f868f34ca868eaae2268afc54b688b06276888f6dc6877815a68543b996806a3a867f9105867e79b9367c3cc0d67af385767abcbae679a5fa067842f11677a9049674d25b6673424326711cf2a
  | 6, 16 => 0x72ad5b8b72aac89a7298d9a37295c3687276daf2726a7575725235547243ec6c7236b8c9722f857a7222513c7205363c71e73c0e71d8081171cf1c0a71b85b1971b04354718a08d071857fb8714011067110b7c070db7dda70d538f270c14333706f9a9c70643e85703c28f2702a5be17028496d70235e0570172929701691ec7007a277700427426ff442736feb88bf6fdc81c66fc13b4e6fb1d3d96fa8e7b46f766de26f61ed5b6f2c50d96f2508a66efd8ad46ef691846ed9eccf6ed843656ebd57ef6eba991c6eaa85556e9e6d776e97e0cc6e8fbac76e8e46bf6e76d4146e66862c6e39b1526e1eba016e12fa816df797666dec2ca96de17bc76dd46a74
  | 6, 17 => 0x79ad37807994f5db797da5c0796c6bcd79685ff07952a6317942f6bc7926645978f2e4c978f2b52578b01d517894046d787ac84478756e4d7870c3ef7843c5ea782e5e53782e51cd781c2e82781722547803523e77e3282077df565877daa3a97784776877550468774de528774a7911773754fc772a9f017722710d7714965e77133624770d1d207705a68276ea747c76e0bf4076da814376cd8ca076c29cb476bd8a8c766ebc8776549d6676288789759f45f27534df8b753368ee7512ee1a74f66e2e74ed443e74d9473074b43d6274b2b4bb7491100d748740dc7486f64374819bb87445d9ac741a862373750c137349529273388c677332181f72e4caff
  | 6, 18 => 0x7fae59ea7fa9b1527f900bb37f81ee867f6599de7f652aa97f3ce5e17f346c797f22468b7ebebec37eb01cdc7ea21ee37e9531eb7e881a727e842d1a7e6c0e627e17d86b7dfc07137db40f0d7da426277da262737d973f917d5789437d524ac47d42a52b7d1812c87cf40dcd7c8fd8bb7c6d7b7d7c63dea67c5682667c41317a7c25cbec7c1644247c0ce3e57c07e8ec7bf065337bee90517beaf86f7bdf91897bce1c077ba8d0147b938ce87b92040f7b8f26867b80e0d17b3c5db67b05f0b07af0fa4d7ae93f9e7ad7f2027acb015e7abe25997aa3c0637a9a86937a6869d77a450fab7a3eedff7a1ea6227a09b91f79e3e5fc79deb99079dc567879d6ee70
  | 6, 19 => 0x857113ac856ec4e78553af06854bad30851a3b3184fcb95084f4fe4e848fb5f9848d5e67848c4465847646b7847377638472e2888469df4a8455940e8417dde0840845dd8400f28f83d2b43b83ca7e8583bbd3768392c39f83859185836dc3d6834ede7a834add2083461fd78317bde883053ddc82e47abd82ceaa87828d236f827b89de827a2e108268ca73825c59588251aeaf824155438230877c822ede12820f47538201200281d37a8a81d02d5a81cd6ec181c683ad81bd20d981b541e481a9b2eb81a27bd081a26f4a8198d8f9818333f4817645f381719c198141b8e2812b052180fce22f809b11508031d9de8012546f800ec7747ffc4c8b7fb3587c
  | 6, 20 => 0x8bb36b578ba1c52c8b86f96b8b7f2d768b14505d8b0964768afb7ec68af957958adb12158ad7404d8ad2d3728acff6fb8a6dfdb28a5697e38a1f0fe08a0c80538a047f3289eefe7289d59b3189d3a35a89a5ce7a898d24f9898a6a5f897288e3894bcce9891dcecf88f189aa88ec131288af9e6888aca28188a889f6888a989f882cc980882b52e38816ef5987e861bd87d4c14e87cc12aa87cb01a387c17e8787b09ed7879c74598787295d876e1d31876d61f2874886ac873dc3a187185b708703149d86d81e77869254df866c2264865603f2862df94e861b729a861464f085e2051f85df7cc285cd759f859a87198597005f858620278584ee99857c0669
  | 6, 21 => 0x93cf18f29366d7f79356273093512c51933e92c892fc72bf92e927fd92c1a8dd92b58a0492b29dd4928b07269286dc6f92804337925d149e9256b8a49231db5492273f4091b73e7e91b00b2f91688f3091609d82915814099150de9a914d0c0d914c92ba9132a1139130054090b5a53b908fbf90906afa54906471f0905c038f905866a3904bd94290316cb09003ac318f4b17338f09deba8effd2e18ebdf3c88ea226318e9c39338e756e3a8e4c076e8e387dd28e355f3f8e23c0778e1b79768e11170d8dc8b16d8dbcc8be8d9baa588d7ea37a8d7250948d6e77e78d2297208cff9f0a8ca41e328c98febe8c95b7b88c4f0d268c4b3f9d8c27390c8bfabce3
  | 6, 22 => 0x9a95cfa19a69739a9a4b87139a3eab4e9a272de599fc58f099f2669599e8ef8c99e6087499d7b47a99d6e19c999edab599909a03998a3ed4995f3f459925f3b6990d26749903fbb998f5940998cb39c298c15e149892e2fd988113159873f05e987169279854b03f9852f4fe9841246f983fa8e4983d0711982aa9fb9825e3e8981afb029816f00697cde5b797bc4a4a979920ad975ed02b9744333996fc4b2a96dc2c3296d5554f96639a3e96369fde9628286696035f11958f25a895753c579560b468955d9222954aabc5951b435394f34af3948c19af94886dda948294449476f3e3946f9c43946e2fe8946d75129462b80e942d68f7942578b39407a22d
  | 6, 23 => 0xa05639b7a018d079a00752eb9ff788ff9fd5389a9fbcd9fb9f9677639f7f1ebb9f777c8e9f7687e29f6d49a49f384a329f2edf9f9ed5c8239eaf1f009e96c3d29e5219739e4ff2429e1401399e08a0279e026e559df368bb9df178859df1418a9de7d92b9dc571129dc2aba69dbc80f79db7f1b39db77a2e9da529c59d94053f9d927dfa9d8f59869d65e7a79d6060569d24abdc9d0f7f629cfe46fe9cd905209cce32699ccd85269c6a71fc9c6428d69c5a3c129c54ec589c3073a59c1d68a19bff24a39bce28b39bcbc4fc9b8e83d39b8642a29b8282949b63b4a59b5e14179b219c509b17a08c9b1289c49b0739849ad404d69ac2e6fa9ab2adfc9a970c6a
  | 6, 24 => 0xa65d3eb0a65cf9aca65899d1a655fdfea6367cbda612a4b4a60c24b1a5f45cb4a5e25b97a5baf8d6a59187ada58f0eada565a962a55e8d03a5530077a54631d5a513bca6a50cae9ea506a5dca502e1eaa4e5e5c5a4bce402a48e133ea48ae11da4607925a44567b9a4447cafa4263c0ea3c0589fa3b95ecca39c0815a35aae14a357277ba3387437a328e96ca2fd9138a2cf642fa2cb6a9ea2bdc5faa2a89f32a28ffb41a20da924a205d6a3a1fef82fa1c958ada1c64a8aa1c1daf8a1b751d2a1af63c7a19b040ea1937c67a18fcd08a18b0d83a17b316da17a5b24a16aa7f5a150b30fa1446415a11c598ca1192ed8a1125235a08da9afa0863ed6a07f8743
  | 6, 25 => 0xad8e852dad889d90ad4b22e9acff292facf55686ace0048aaccb4d93acc7cbc8acbd36c2acade7ceacac4e80ac97ef53ac778967ac58ed2bac401ebaac390e98ac07d508abda5de0abd57362abc323b7abb94809abb50ed8abadcfceab8fc591ab86ccdaab7def33ab3792d9ab26e145aaf972f6aa73dc03aa72be07aa70c84eaa54cce7aa3c1d2eaa02ac0ea9f08a16a957650aa93cae5aa918a072a9188130a9160d7ba915f33ca90af014a900d718a8fb4906a8f9c62da8e94bbea8c09a02a892afa2a8746523a85c7758a849e5a0a7cadc87a7a95faca7624535a7514bcda732a51ca7305970a7158fe6a6fb61c5a6ccd3f1a6b74a89a6b46a5fa6a865e3
  | 6, 26 => 0xb4c55270b4565933b447dafcb4374fa7b4337510b42b7e98b4233395b3ea0527b3e7e95eb3a11441b36f8b01b34e23acb345b83cb3375494b31b63efb31821feb31374a8b3059859b2f9915cb2f2f20fb2ed1210b2e75dacb2c8d7c5b2b79cd3b2b76243b2b5749db2b4c3f0b28e6158b28d3fc4b26e772cb269adb2b23cc466b1f13c08b1f0f1d0b1ebd222b1de1662b1776c94b1532313b1526e41b13ce325b104a936b0eb5935b0d1644fb0b46aecb0a476edb061d295b05f40aab02bdf96b0104545af9237acaf692d46af2a4383aeea3562aeb2b0ebaea7a42dae937152ae5892aeae2bf8d8adf067ebadee3baeade6c197adda92f3adbad0efad919cc2
  | 6, 27 => 0xbaa2cfe8ba9f3db6ba895826ba3e1ea2b9fb368eb9f3bc1db9e9f94fb9e8af5fb9d5f012b9ccca77b9cc8fd3b9bca21db9b4c58ab97f7b00b96e19bfb9194de8b8f8fc61b8dc3578b8da458cb8bf4dffb8b932b2b89b007db8940c8ab88dac29b85a3281b8553a6cb841e99fb82815c5b8263568b8078ecfb80761e7b7c9650db7a6f664b79c0266b792475fb7921374b78ecee4b785fd33b76c7ca7b73d51aeb72db2e9b70e598cb702a2aab6ec4614b6b8607fb6a8623cb68f0ee4b67d9390b67a6c83b6655e70b61bbbcbb61460a7b5f0bc3cb5d94b11b5810d73b561f170b55cad32b55c7150b53aee9fb536f09db53159f6b5254638b4e69fc1b4c5eaad
  | 6, 28 => 0xc2222d78c21f7063c208fad9c20492ddc1ea0bffc17b7f64c17980f9c1713339c1572ebcc1489750c13e1e8cc122ec71c1128281c10e8a68c0f87e04c0ef6747c0ca2c5ec0c4e9cac0959156c092d7eac05b1a54c0590ca7c00e2f64c002e92dbffce247bfee8a00bfbe005bbf986603bf8fd948bf6964e8bf3ace67bf3808afbf16ad12bed3cb92becd5d57be9b85fcbe752266be5abd3ebe491ee8be3bf6e0be2129a2be0455f3bde33854bdcba780bdca76b0bdbbf879bdb93cd6bd6bc5f8bd19efbcbd09ec75bce80de3bcaba718bcaa5343bc6faeb0bc60b320bc56522ebc4cf660bc2bba50bbfa99f8bbf3855ebbdac1c7bb989a3cbb6a86f1baeccadf
  | 6, 29 => 0xc9dab419c9cbba6ac9a57ac7c98b8028c97a82c9c9725678c9629271c9140513c9008e79c8db8967c8bf69fac8be7611c85c2637c84f7608c80e2ae9c7efb169c7d0788ec7ac3e4dc79e75a9c79a64b2c795471fc788d32fc756fb03c74dfedfc74878e8c73fc4f1c6cae7a4c6c951cac6c30e07c6a7f0c5c698fe36c688b5b9c6645d4fc6382b7bc604b4f5c5ba9f02c592b068c57e2f84c541f0b6c53e27d9c53ba9b8c4bdc8fdc4a64b39c49ae229c46f8666c3f58a24c3f51877c3b86d42c3af0d03c37f0575c36b6523c3505c4bc330bf9ac32b28cbc2e0a862c2be4c71c29a51a8c29795dfc280de30c27d1ff7c24bf053c247c3b8c2456a57c22924e7
  | 6, 30 => 0xd1cbbd13d1c020a9d1a34fb3d177c44fd1737a2fd16e1ce0d16d0c5bd1205bcad1191397d0f7f249d0db2249d0bc1eadd0852eebd06a2073d03fef25d03ea890cfec73a6cfac654bcf5f250acf4b190ecf0dcee5cef24d01cee29adbced311abce755129cdfdcb94cde3a0fdcde1b2b0cdcd228ecd9d87ffcd81421bcd51d13bcd3f1bdfcd37041acd3537adcd308710cd0c7999cd0b6037ccfd49f6ccc6d1ccccb48c12cc9e836fcc349c1dcc2f5768cc2e6d83cc15e8accbcda7a0cbbe16cacbb11ca7cb885d5bcb71e588cb5e297ccb5dfc94cb4d2461cb3e4f68cb35948dcaf10798cae8ae21caa766faca9256e0ca58aaacca42e0c1c9f928a4c9e4cdb3
  | 6, 31 => 0xd8c965f1d8b98fc5d88292e8d877d9f3d86beb13d856b858d83afc8bd81c58cad815ef78d7e93eb9d7a89b7ad77ad67fd75c6db2d74b74cbd749eac2d740a434d6f5bc3ed6cf0120d6ce4596d6955241d676ef6ad6691115d665e818d61c95b5d614e71ed612a0ecd5faf238d5e5e425d5b63666d5a9b448d5892923d57141f1d56418a1d552e954d547da0bd53d5d83d52a786bd520cc98d4fec2a3d4fb8049d4f3449ed4efef5ad4d411d2d4d17acfd4ad251fd4360881d4063ec3d3dc7724d3b7d55cd38eec9ed351ed6cd34ed196d32de505d329f6d8d2fa22ffd2f84e60d2f010b6d2e2cddcd26527e7d24aaebdd2495d7ad2325d4bd21a5b9ed1df93b0
  | 6, 32 => 0xdf2a53e3df21353bdf105efddef81b2cdea7f1c0de9436f5de725288de6fc3b9de514f2ede4e3a7fde443923de00eed6dde5886bdddf9d47dda09adcdd5389e8dd3b6860dd314ec6dd3073b1dd1613e6dcf6714cdce21ad5dcdf7a17dcc8dce9dc8d030adc66a916dc5455b8dc341d12dc10759fdbd56c5adbb7961edb851d00db6c4807db53b12ddb3c6d19db3a1942db0ca675db02d8fadafec81ddafc49ffdaf91602dac86283dac4cc40da9d9947da8faa9dda8d3114da4d605ada40bd1eda2e9f5fda226944da06df54d9da829cd9c3bb9dd9aef127d9890c99d96b7b26d966eed7d94f56b4d94a9a9ad9289b96d915f03ed90634bad8e94b15d8d4ca31
  | 6, 33 => 0xe5dce5efe5b63f85e58a8875e5853aaae584970de58204dae5679a30e5537acfe54c81b1e5362e5de513e5bfe5112b25e49b39a8e48f2c29e476f677e46fae44e41845bfe3d67993e3c1d732e3b408a2e39b7673e39686c1e37907e1e34cc786e319853de317fccde311aa77e2e95e6fe2c4efd0e2c0c6f8e2abae80e2a48bbbe28be96ee2651018e25b306be24c44eee23bf65ce22cfa60e2065f60e1f2e32ae1ee9eb3e1c8496de1a0020ee18c32b2e189808ee1335efde0f1b8eee0a604e7e08f101de07bb1d6e0632a72e054aec2e047c2c7e021f33ce0087f11dfdc54d4dfbbaf68df966d64df89049bdf74421ddf6f0fb5df64398bdf56cbe4df2b4549
  | 6, 34 => 0xed1a5339ed136b2fed09f88ded04c123ecfe3b71ecfd2616ecdfa435ecd79f60eca9e150ec7c4234ec2c7becec24d236ebffa574ebfe5e9cebdda1e5ebb013d9ebae919aeba66d85eb7a7cddeb3fd966eaec6da5ead1712ceabed51deab08b6aeaae62abea84bc13ea718d4dea6371c6ea4c56ebea4abc9bea00999be9c8cc3fe97b344ee97252eae968ac96e93df339e909e6e0e8f2dc2de8bab34ee893f830e881142ee85c0f1ce85c0296e8354778e8004a91e7ecc1b4e7dc6175e7c257fce7ad1545e74c36a7e73a36cae7389a09e708ad03e7058c6ee6d780b8e6d02556e6b9721be6a9fc4be68852d7e6847fb2e671749ee650bdace6499effe5f4be78
  | 6, 35 => 0xf3e866bef3cdea7ef3cb0951f3ab496ff3a5dbb5f385af17f34c98b7f34c419cf326fe5ff30b6077f2f15acbf2ed90e4f2d14906f2c99a06f2ae6abaf274d3f8f256cf10f2500e80f24fe464f24535a7f1ff73b9f1ebd38af1a4d52cf1a0c301f18ea2a4f1462474f1066bb3f1024a4cf0f73589f0f2a8acf0bb3d21f09884d1f08883b3f0770e31f06d8542f0467c5cf0337da2effc7054efb699f9ef8adb71ef6d05a5ef621d42ef3302a4ef1aafdeef18e3f6ef0e54edeedfaabfeed7ed17eeb7e9d9eeaecd5fee9adc24ee8e549aee42533eee3f4a8eee343dd0ee1b43fdee0ddd46edf39e6eedb92b30edb4d580ed7903f1ed616333ed448ad2ed1c2ad2
  | 6, 36 => 0xf9e65ef9f9c8091af9c5e7f4f978394bf967373cf93bb9b1f902ff5cf8eca86df8d89f87f8ca5d59f8c43ac4f8b18d5af8a85c57f8a31c5ef84a3846f83b5188f81c0f2ef8189a15f7f132c2f7ec70c8f7b3680bf7a85b4df769c46ef74cdf80f74a8e9bf71871dff6ed216ef6d05267f6bbe55ef6b9c127f6b8a84ff69e6152f68e70b6f686fcc4f67cfa75f678dea0f66e977af65f7894f64ecb4bf5e325b3f5e2841bf5d45181f5cbfda5f5c52bcbf59d1b6af5929109f588eab5f575a71cf55e7540f55cfa0df551bf62f53953dff52a39fdf5175ac9f4f9e1faf4f2111ef4eff3a7f4bf56f8f4ad4080f4a1524df490d7d5f4680e2af41b4a31f4166038
  | 6, 37 => 0xffc0ee5cffadfce3ff82c712ff598dd9ff34dafdff343c92ff18b6cdff0d5be7fedde841feb5954ffeaa8c4bfea3d7b3fe6b3c8cfe6482abfe62c6aafe4a8b5afe1ac642fe16bc07fe0415f2fdebdaa2fdd47e34fda15748fd6022fcfd3c3506fcf9e8fdfcd1cefbfcc1f08dfc918abafc731e43fc649460fc5fffccfc2f1863fbf9cff3fbf13dc3fbdcfa7dfbc401e1fbb203d7fbacde3ffba38222fb99469dfb8d8194fb8b536efb7e49c5fb78e8c4fb420126fb3fd64cfb292f8ffb27085efb19ee34fb141365fadc3843fad2f0c3fabcf2cefaa2d154fa9f241afa6b5306fa598b61fa352f60fa2f5a9efa0ca24efa0096f8f9fadaa9f9ea6636f9ea6467
  | 6, 38 => 0xfffcab18ffdf1c51ffc8487c
  | 7, 0 => 0x241d2fd823b7f5d722ec1f372286e2db226f235f21232dd1202c3c241f4d06a41e68f14e1e4218c01dceccb81be1f9781bde04401acbddc71aaf9f311a81b71a1a404ce91a0469c9195f74301944d73e18d4033b172a91d01717584a16efb45616da217914c1a58d145db8a31450d9ba1444a9b51427e3451351829f124c7d47120450361201c27a0f58b4be0d9783eb0d269c4a0d0dde120bf45c850b8b0e640afefb050a8bed6d0a2114ba0900182608f8b390081de5f407b25e6a05cb228a0599a84b044e667703b5e5e90383d7f9036b99820367beeb03425ce702ee9daa0205d3ff01fcf0900182928b0165ceae0122ea900112603d00abb66f00a1405b
  | 7, 1 => 0x401671513fbc9c7e3de862883dc29e753d6b66b03d0c9a153b801f053b287f753b1a2ded3ab958783a33bd143a26d96d399ca66b399b0e05393df5b3390efd91390346af37da229e37d9ef16367fbd9436487f013627e8cb3537f899343d686b33f9da02337cde2a33054d3b32ebfd3a32e1b83632d20854327939dc3226d5213159427d3139f6ef30ead9672f9824cb2f8f29322f563d172ec86fcd2de2902e2dc3c7bc2d3836de2d299f7e2ce64b1b2c3cc1332bb164252b0b94192ae9efc32a7509282a3149d12a0c732229aa03b129989ac22962e93a28938e01285a208628384c9b27f405f927d7af5b270d52a326460bbe2581a054253422e6251a2e00
  | 7, 2 => 0x648c8d736455fb3363a4a6ba638a249361bc536d61ad965a60d834c35fe3e2c85f5fa4595f542ded5ee01e1c5d490d725d14cb615b9ff6d75b4d5b5459f0cafd58bee1c658b947c5582358b857bfc064575860645755de3e5732413c569534755636ac8655835f9454a275ab5499cd675285d2f051b16e515105c3a050d3b5b04fee7b674ed059404e2ffb6d4dff09a44dce4ba54d4c88cf4b98d5004afc36454abf1a164a501a0d499f19ae494068f648d06f7b48ce277c48cb8ba948512ba4473ecbde472a00a446915195460e44694508b67344d0662e44460e5c44099ede433ec291429514f941cac51741b06599410e0e7040a3b386409c766e4090f4b5
  | 7, 3 => 0x8947884588bbe2338852739a87c081bc869254df868dd36a862dcc4c861f6ee98610d79284c4605583cdf057831faa8c8233f95e817645f381357f02812c2c8f80acf2d57ed29f3b7e60a3d17d41b43c7bbaadb37b13a5737acc46037ac4dec97aa3c0637a881495798c9eea794d83857839cd7a77e3282076fc678f76b2c6f176ade485761bee36747577fd7445d9ac71fd145971b915306ff442736f52180c6ed843656eaa85556dcb11836d7c93306c7434ef6b3e973e6b3863c96b07f9c36ab349886a1a9a796a0f53d06a00ee9669393e0e6888f6dc68884d476877cb86674d25b66711cf2a6685bbcb659c1a78653667d8651a294264c593d5649c40aa
  | 7, 4 => 0xa7f95c36a78aa80fa7305970a70f0fe9a67660daa6762fcaa5b49906a4d17b18a4b57573a44567b9a3d4c07da3868a3da323d1d6a2e90667a16452a8a0ffbe86a0acb244a05639b79ff788ff9fbd8aa89fbcd9fb9f9677639e1bd5bf9e0ad3b09db09a989d51c5ee9c94cf3699574d219956c53d98e273eb98be557697d0469897c4fcd6969046ad967ced4496134ad595ea24b194631e2893d0639a9360afdc933610cb92bc0a079282389a9204ffa791ef972891af0a429130054090eadd1d9062c41f90522e0e8fd6f0de8f6a6b898e9142a78e72be008e58c91a8dae27558d170dcb8cff9f0a8cfd18e58c7e9ded8c5054668afb7ec68af957958aceb946
  | 7, 5 => 0xcd9b1e41cc47a547cc3269eecc187508cc003137cafecd51caed9e76c9dab419c99fd69fc8dd8265c7d0788ec7ac3e4dc7a5af52c771c7d6c68f959ec68eba89c610db75c5f6e68fc57e2f84c45200cdc435fb28c2be4c71c2a4578bc2328e76c1ca31ebc0e48d2fbe752266be5d097bbe2129a2bcaa5343bc5ef589bc569538bba8f595bb5360b3b9d991f0b9990584b94d193eb8d7d2d6b8651bf4b7cc6ce5b79a6cebb750cc4db67a6c83b61bbbcbb60b817eb479dde1b447dafcb42d447bb3ce3ca8b3a11441b2df212ab1f37632b1ba6d0fb1793095b166c5ebb0587256af2a4383ae1a988cae00940fac97ef53aaad701caaa6de28aa73dc03a9550c6b
  | 7, 6 => 0xed448ad2ed1d6cf7ed04c123ecca6adeec719de3ebddf4f0ebd8eed4eb0c2bfdeaf3f0adea8783a3ea56ee67ea18036de97b344ee8865fd0e822043fe714b859e708ad03e702f0b4e6a9fc4be66f4d47e5249f21e3c1d732e39d9898e39686c1e2cd9f8ae2325008e2065f60e18bd8efe185d94fe14ab7a0e0f329e0e054aec2e02f146adff5a6efdf323e79dea8d90cde4e3a7fdda09adcdd7e052cdc166af8dbdb81addbb40ce1da547b24da226944d8b6a7a5d79d5069d71af2a0d704a15ad5faf238d59c4180d56418a1d543b5f3d53d5d83d410a580d3b21256d3798aa9d2bea29ed210ff83d1df93b0d177937fd1205bcad1191397cf0e756bceda4d2d
  | 7, 7 => 0xfffcab18fe0448a3fdf10938fd0694b5fbdcfa7dfb7e49c5fb534a36fb439ac1fa1ea177f8d43880f7aa0c1bf74d31f7f467baa1f21735f1f204cb47f0f81934f0f73589f0bdfbf4f0bb3d21f09ecd18f09884d1f054d800efd0ee2befc8dff8ef75757feea47380ee5ebb01ee3f4a8eee343dd0ee1b43fded4766b6
  | 8, 0 => 0xe8865fd0dda09adcd3b21256c2a4578bb479dde1a323d1d68cff9f0a36487f0126460bbe
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1920110100000018404006498040000000c01000010805101000c5310800006218040000344022020019220101000000000080064990400000180e200001a020900000000000000000080202003000a2020019205100000020188000003014401401440a302001080710100104300800006298040000048c0200001800310000000008404000000000200000000030000024080800c002880000000142020000084101
  | 1 => 0x18a6490100100314800006498a404000080a20200080409010000203880800000082020020480202001800710000090018808006000c40400100c9202001a205101001043048080064004400001400a2000019003100000060288080028814404003240a2020000407100000c9018800000881440400204c0202000200310100084204808002001c4040010002202000a201101001043248080009192404000280e202
  | 2 => 0x1806490000104028800004080c400002100e2000008060901000843008080060908404000000a10000190601000008521080000680044000000084102001a00510100091300808000100c404000280e200001920710000084008808006480440000204802000018a05101000c0210800002881440000344842020000c07101000c9018808004081440000400c92020010007100000c0100808000881c400001000a202
  | 3 => 0x18203101000900188000020814400001040e200001000310000091018800004800440400314402020002007101000000184000000004204003140e200002006490000104204808000101440000104c02020018a0510000085028800004281c400002040e2000000005081000c1028808000019220400304022020018a01101000c9210808004219240400314842020018001101000c501880800280044040010440202
  | 4 => 0x1020510100000324400000001c20000000c4100001020710100000300408000000c20400000c8100001920710100081008800000010820000104062000010860901000d00188000064192400001400a202001a00510000085210808006808240400214c0200001a040901000c1100808006280440000314062000010860100000c021480000428044000021406200001a24010100084008800004200c4000020440202
  | 5 => 0x100051010008003880800649804040020040202000820510100041038808006281c404003200a202000002088000000314400006200c40000320402020000060880000c1028800000018220400000041000010003101000003144080060980404000008110200000208810000000840000001002000000085100001926410100000204400000001c2040000085102000002008100050200808006081c4040000080102
  | 6 => 0x3204080042814404002140e202000200510100084028800006400c404002400e202001a20510000011028800004000440400204062020010840101000c402880000208044040004406200001a203100000c8008808002801c400003200a200001a001101000c1018800006410840400204022020010a01101000910088080040908404002400e200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x50c0c050b010a090008060000040706040104050403020100
  | 5, 0 => 0x418110500041704050007070501160905110d151413111205110410050f0e0d
  | 5, 1 => 0x50112240d040414230404012221201f0400021e1d0512041b1c1b010b1a1905
  | 5, 2 => 0x333231302f2e042d151e12212c2b040522142a2905040e28042704260425111e
  | 5, 3 => 0x4025050406153f053e200123273d203c3b2136393a390238370d360614353411
  | 5, 4 => 0x46061925454401430111071a000406051e0e1221042316120142230141051c22
  | 5, 5 => 0x518184b000401180005124b05193539054a490524002e481a04470516070e04
  | 5, 6 => 0x333852103c512504192725220b500105044f4e04244e4d1502162a442d05004c
  | 5, 7 => 0x23585735163e0406370422560704160522550512040054121111115301193942
  | 5, 8 => 0x61603823040541042d045f1a0512220001015e5d125c5b041004385a1f592004
  | 5, 9 => 0x163681605673c1621663a040765644d052a633912621a22075604043e000653
  | 5, 10 => 0x510641454d18046c122a6b4e38046a10244e1d500650690218044e00501a1612
  | 5, 11 => 0x42112004042d0600055d53511b170b120111046f272e6e50006d041106000411
  | 5, 12 => 0x1632043601010b2d71140d525a71071605040d42040656013605564070000052
  | 5, 13 => 0x741d005a731710231311050641500101722013414e044601504025061332501c
  | 5, 14 => 0x52c05321e36160000121601272e015347550106051e3a631212424011256f75
  | 5, 15 => 0x190451121a1004002915123923002000000455712d71243e2b0d0d1476141d32
  | 5, 16 => 0x3a7718231e150473121838061912220e1d1204120016660410584d0e2d63392a
  | 5, 17 => 0x1404120420206f231274160401121206063c235f78323a0b0402004e06023c00
  | 5, 18 => 0x41410e76190122503f041d051a563601047a014112111d1f1d0055192b0d7914
  | 5, 19 => 0x2041202044237041216360b05131a2736040550010650183a0251062d45076c
  | 5, 20 => 0x67047d7e7c500558381d07012d544b7d7c112324012d7b1f06411e0573047640
  | 5, 21 => 0x413a0d571d141e125a221273051537000b044407357f0504061a046711061d07
  | 5, 22 => 0x422054156551771045004800d053e3c212363322312552d557101000000412b
  | 5, 23 => 0x41053d2c07160573733a7621051805060453381a5301447737722201365f0075
  | 5, 24 => 0x41271d2353835804500472381e71160d04110505403e255082060681045a7711
  | 5, 25 => 0x41550071042b04560101120604421f4120040112010539051e120f1d04124205
  | 5, 26 => 0x713e852b0d518414045402013705045d0d0073221400040447061214357207
  | 5, 27 => 0x60104401b25040b0f3501415a003c3a221204040544124e1b73127502135516
  | 5, 28 => 0x2724567116721d0d0004041e871e046676068324412004131512161606047386
  | 5, 29 => 0x410405391177061b0b1e152b835614381e6b3c0205041e16044466060c0d0014
  | 5, 30 => 0x372d428a73456c0401157305891616123d392c18883c16463a12392d1d13045a
  | 5, 31 => 0x320f0456048b050e2d551f04460405113e6d47011e055134564e1565733e0241
  | 5, 32 => 0xb76401b01410115238d06120b106a461e0c0112044b325739632004028c3712
  | 5, 33 => 0x9145026c13474f41041204565412042e908f7205478e5f05190f4101634f801b
  | 5, 34 => 0x5850503e02043938500483114c00271106050e0e7342370116893a5688771104
  | 5, 35 => 0x1e12831b2512350414184213074773045d76781216067116060d040504500409
  | 5, 36 => 0x4393904230405182324045607346541534e550476013e1605771904721e1e05
  | 5, 37 => 0x12560476059612162005940406052095425610150667010594055b04441a9392
  | 5, 38 => 0x2d4f14642e5539471112110477040e04054166505016123c13
  | 6, 0 => 0x16026976831c0500a09816049f9e6f9d9c059b9a12740599122c549801975405
  | 6, 1 => 0x2395a558a3a56ba4a0a30107a20404506a052076019da10476041605a0750495
  | 6, 2 => 0xa9067504055805a8541a3858a31e6ba6a7a605189c01121304a4776b6b2d5416
  | 6, 3 => 0x9d9dac7554ac051a9976aa76ac51abaa769ea3046b12a3766905a40404001112
  | 6, 4 => 0xa06b041c12a50605ae589876ad1c9d1606161ea605a0a6049a6b505806581275
  | 6, 5 => 0x11c05a5586b9d129da59e9516b001549805af05059d248c047504aa12732376
  | 6, 6 => 0xb204752d9a9a0505051200065075586b7676999d9a0479045802759ab12e4723
  | 6, 7 => 0x76a395767504059ea8123c05063a05b495b36975056ba81505121216a76b1622
  | 6, 8 => 0x12971275049a0454587a75a55804051c8f125504b571952b0d05aa0514047676
  | 6, 9 => 0x4eb1059c95ae2575050416755804b604a30e76040505051204a3051ea39e05b3
  | 6, 10 => 0xaa04a0760412950454016b545116a51b23580ba305059db804581206b7049e12
  | 6, 11 => 0x416b67505057512121e05056ba79d3d121224991c69b104049eae9e04129c00
  | 6, 12 => 0x76051e58539db3041275000112041658050e9c0420ab9e9da5766b6b19041ca5
  | 6, 13 => 0x1213a30495761295061d05007606751c1601585412231e9d1e169c2d05751216
  | 6, 14 => 0x6b16580499119d759c9d9d75a8a89905580556053c16423a050558ab1204112e
  | 6, 15 => 0xac589d16a3164904691604045412044104051116054b1c1e06b92512162d1616
  | 6, 16 => 0x9d401c0505051525767601b66b9eb6044e0506169505041e36a3046b9566a512
  | 6, 17 => 0x5a6aa767520120d76761492060116a4009e9c99757605a3029a100504163705
  | 6, 18 => 0xa5b19da4a32dac06a0160558586b05a50700bb0004236935baa39e05a3000104
  | 6, 19 => 0x505712e58aa1b129d9d040d0b047672761a6b6b14059505a411069a9a051658
  | 6, 20 => 0x5ae16a504369d7605126b1c9d9aaa69a81f76589804aa54169d275876550405
  | 6, 21 => 0x995854a59d2305750558b1a304049d16aa169a054112120476249975692d6b05
  | 6, 22 => 0x605aa05b616760612050105a804a60004761158a656059e07a69d0604ac506b
  | 6, 23 => 0xaa053a76767540ab1625aa985400aa750505000569059876bc05b0999d05b705
  | 6, 24 => 0x1aaa5045476761e510101049a046905169eadbd757611756ba50512a33c0421
  | 6, 25 => 0x5be05a3759d05051d6b051605adae0498821205a01281b39e046904126b0505
  | 6, 26 => 0x9aa5581e7566c09d27040004057505201206050f99584f16751204055404bf04
  | 6, 27 => 0x1c751204061205041154b6060476ab1641051c04c1750494056b165d12055804
  | 6, 28 => 0xa838a599a8b7ac16046b16045454aa1605759cae0476589dac169d1b05a8590b
  | 6, 29 => 0x1c04aa27549e767676c202ae1c7516a3241e3c75aa123a1275050558ae05049d
  | 6, 30 => 0x5041ca6a0050401b6040416c375b1b7b61216a3aa010458521c050476160599
  | 6, 31 => 0x120404a4aea511120569056b891316c48858a0b79958061f06b66b0505b11204
  | 6, 32 => 0x167505050516160512581c05b03c0499146812043a051158951154a3156b0404
  | 6, 33 => 0xa358045805ae04166b2d05b105a5a89e54ae1c5405a00440699e950004ac0475
  | 6, 34 => 0x169eb30501ae121cab043304050516585456059d1155752d691205a31c12991e
  | 6, 35 => 0x40414b61176764e016b05a504ae01b787050153125841955004051204050505
  | 6, 36 => 0x9d049912750404586ba869aa059d237601a01275546b55712075042b98aa0d95
  | 6, 37 => 0xaa12427516060404760558b7010504b6a306057505046bbd7675b36b9a0695b7
  | 6, 38 => 0x99c569b1a82b042eaa58ac4758050414151c9d27760505750416b701a5125104
  | 6, 39 => 0x9e05580505129d05b31e9e051218544054b605c6950458049901b63899049d9a
  | 6, 40 => 0x577a416a32e049c046e1c1247046d2312ac9904a01c129c1205046b692dc712
  | 6, 41 => 0xa65805047612051650419c120b01160558b61e169d540e10b31212996b050405
  | 6, 42 => 0x5ca04760598c96b05a0b176a3050458a01d9d201e1205b712c89912ac050969
  | 6, 43 => 0x52312199d410504049904691c069505756b2d05ab9d4e05059d12a8aa9d6ba0
  | 6, 44 => 0x6ba8a7a5697575b758161269059c46ad05a805040458761254110524069d3812
  | 6, 45 => 0x56aa7554160505020600a30554371c05aa041206b112769d9e75b69a3a160405
  | 6, 46 => 0x5990b0475057604041e0005aa05b3160476a905b7051105045a1c04161e049e
  | 6, 47 => 0x5869049d585498cb9c9d76ab1c041612013c38050505003ab61e0505769cb71e
  | 6, 48 => 0x416390599112d05959a0412580437672ea0a61ca8ac049d47a37505aa057605
  | 6, 49 => 0x4cc9d129d010441b19c16125405050105752d0598760523057605ae996b16a5
  | 6, 50 => 0x5061e16055476b112a60716055663051224040499067519050505690558766b
  | 6, 51 => 0x7505541e050516cda3012da3161a056b05a56906050e0004996b3a6b121205ae
  | 6, 52 => 0xb6046b54aaa404040e764e05110416061ca06b12760438129e41980499771ea0
  | 6, 53 => 0xb3ce7500a61658a6a405055098759a75589995120423aab6999d9d05a6120576
  | 6, 54 => 0x980db3586905cf149d7576129c9929996baaa52d367612a305045469b375ab76
  | 6, 55 => 0x405123e12041cd0041ba30516060b9c460505041e05051c551254717612952b
  | 6, 56 => 0xab05050412b70504050416995824999da09a052e127f050547b6a6691cb17654
  | 6, 57 => 0x14a906323095a36b6b050605a5a3a50412a3041c991a052d12409a1325121205
  | 6, 58 => 0x50516040505d105045458a31623046b0504a59e9a161216760dad11a47505
  | 6, 59 => 0x69ac99041220169905aa1c75a776121358123c0511ab4d05543a2a0504a60504
  | 6, 60 => 0x9e999ca37e6b04990505b67601044e051e1d0658049d11076b586ba5a3d25404
  | 6, 61 => 0x1b9a05019c9a0b12051cd44107691c01b306aa9e549d9e76a805239a05129dd3
  | 6, 62 => 0x120500129d0105a600121669510658a50004ac1705000405050404a71c051605
  | 6, 63 => 0x76751116059e059cb66b021ba64437759595a0b30504050558b66b1c9da55836
  | 6, 64 => 0x1105049d58ab5801509c9da8111627541276950554ae165458695805120401
  | 6, 65 => 0x9d9825a59d9505a6690558d59daa1676042c15b35804750505547558189d0511
  | 6, 66 => 0xd019cab98b6a504a7a4a098066b6b12a39a1216aa00a4997605581640a66b98
  | 6, 67 => 0xa69ea305051601a03c01990e05ac58019d1616417512756906710505069c9a04
  | 6, 68 => 0x1204690695205858051c9d9d75169e116b05ae756b051d5856a576019d045a47
  | 6, 69 => 0x5ca09a05120512517605b199a00458989da3116b121b110405166b12046b04a3
  | 6, 70 => 0xaaa336050476a6a86b04800576a51c1912ac0454950516121d061205d6051604
  | 6, 71 => 0x49d056b127da5457cad056c85a0055116a004846bb701a5120506056b0416a5
  | 6, 72 => 0x9d04051171a6a0b70d22121605046b051e0158aaa59998540505760105a363b7
  | 6, 73 => 0x98016b1ea5230547d77576019a3c161612041e0504806b2f166b588a38a51735
  | 6, 74 => 0x51258041604756b06a39da37676004e9d049e12050158406b9a8a2520a50504
  | 6, 75 => 0xaa0516a876587504041604001605d96baa95d8a5046b1c16ad58a5699d047516
  | 6, 76 => 0x5a91c
  | 7, 0 => 0x12120505050575aa76b1169e75b70512ae989d12a51616ac759916051216ab16
  | 7, 1 => 0x516a512ac75ab05051612b6120505121605161605690512769d05daa8165416
  | 7, 2 => 0x16ab12b71605161605a57605059a1c9aa358b1051216121269059516120512ae
  | 7, 3 => 0xaea3a516ac9e05abb1056b1258a49d1612a0121216ae1612a5acaa1212547669
  | 7, 4 => 0xb61612ac5405051216126ba5a09d12a816040412b1041605059c6916b3750505
  | 7, 5 => 0x1216b7051205a605051216040575b705169ab1041298169c05b605761c759d12
  | 7, 6 => 0x12169912120405059912051604056b9804049c161612b35816aa761616050575
  | 7, 7 => 0x9a12a6161c9dae05a8161204050512da0512160505059e126ba505129a581616
  | 7, 8 => 0x5a516ac0516ab129a0598120516125816120504951299b612121612ab051669
  | 7, 9 => 0x1616056ba45405aaa07605051604b712da589d1212059c16b19eb3050516ae16
  | 7, 10 => 0xda76b3047505581216166ba595127516a6051204da161616121616a316051299
  | 7, 11 => 0x160512a31612126912125812129d6b9812a4051ca0121612051654050512a605
  | 7, 12 => 0x1212a016051676169c95b312126b16a46ba512a012a816120505057512050505
  | 7, 13 => 0x161605a8589a121616121695121212a36b16a516051616127616056b9e05a416
  | 7, 14 => 0x5051612589d1212a6056905b61616756b121612a5da04041205a40516129d
  | 8, 0 => 0x121616161216121612
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_53 roots_53 7 s ws hint
  | 1 => checkCutEntry dom_28 roots_28 5 s ws hint
  | 2 => checkCutEntry dom_60 roots_60 7 s ws hint
  | 3 => checkCutEntry dom_37 roots_37 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_37 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 77 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 64 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 77 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 (range_split z4_48 z4_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_160 : ∀ i, 160 ≤ i → i < 176 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_176 : ∀ i, 176 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 208 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_208 : ∀ i, 208 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_224 : ∀ i, 224 ≤ i → i < 240 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_240 : ∀ i, 240 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_256 : ∀ i, 256 ≤ i → i < 272 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_272 : ∀ i, 272 ≤ i → i < 288 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_288 : ∀ i, 288 ≤ i → i < 304 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_304 : ∀ i, 304 ≤ i → i < 320 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_320 : ∀ i, 320 ≤ i → i < 336 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_336 : ∀ i, 336 ≤ i → i < 352 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_352 : ∀ i, 352 ≤ i → i < 368 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_368 : ∀ i, 368 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_384 : ∀ i, 384 ≤ i → i < 400 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_400 : ∀ i, 400 ≤ i → i < 416 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_416 : ∀ i, 416 ≤ i → i < 432 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_432 : ∀ i, 432 ≤ i → i < 448 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_448 : ∀ i, 448 ≤ i → i < 464 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_464 : ∀ i, 464 ≤ i → i < 480 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_480 : ∀ i, 480 ≤ i → i < 496 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_496 : ∀ i, 496 ≤ i → i < 512 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_512 : ∀ i, 512 ≤ i → i < 528 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_528 : ∀ i, 528 ≤ i → i < 544 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_544 : ∀ i, 544 ≤ i → i < 560 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_560 : ∀ i, 560 ≤ i → i < 576 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_576 : ∀ i, 576 ≤ i → i < 592 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_592 : ∀ i, 592 ≤ i → i < 608 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_608 : ∀ i, 608 ≤ i → i < 624 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_624 : ∀ i, 624 ≤ i → i < 640 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_640 : ∀ i, 640 ≤ i → i < 656 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_656 : ∀ i, 656 ≤ i → i < 672 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_672 : ∀ i, 672 ≤ i → i < 688 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_688 : ∀ i, 688 ≤ i → i < 704 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_704 : ∀ i, 704 ≤ i → i < 720 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_720 : ∀ i, 720 ≤ i → i < 736 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_736 : ∀ i, 736 ≤ i → i < 752 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_752 : ∀ i, 752 ≤ i → i < 768 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_768 : ∀ i, 768 ≤ i → i < 784 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_784 : ∀ i, 784 ≤ i → i < 800 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_800 : ∀ i, 800 ≤ i → i < 816 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_816 : ∀ i, 816 ≤ i → i < 832 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_832 : ∀ i, 832 ≤ i → i < 848 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_848 : ∀ i, 848 ≤ i → i < 864 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_864 : ∀ i, 864 ≤ i → i < 880 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_880 : ∀ i, 880 ≤ i → i < 896 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_896 : ∀ i, 896 ≤ i → i < 912 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_912 : ∀ i, 912 ≤ i → i < 928 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_928 : ∀ i, 928 ≤ i → i < 944 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_944 : ∀ i, 944 ≤ i → i < 960 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_960 : ∀ i, 960 ≤ i → i < 976 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_976 : ∀ i, 976 ≤ i → i < 992 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_992 : ∀ i, 992 ≤ i → i < 1008 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1024 : ∀ i, 1024 ≤ i → i < 1035 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 1024 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1035 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112))) (range_split (range_split (range_split z5_128 z5_144) (range_split z5_160 z5_176)) (range_split (range_split z5_192 z5_208) (range_split z5_224 z5_240)))) (range_split (range_split (range_split (range_split z5_256 z5_272) (range_split z5_288 z5_304)) (range_split (range_split z5_320 z5_336) (range_split z5_352 z5_368))) (range_split (range_split (range_split z5_384 z5_400) (range_split z5_416 z5_432)) (range_split (range_split z5_448 z5_464) (range_split z5_480 z5_496))))) (range_split (range_split (range_split (range_split (range_split z5_512 z5_528) (range_split z5_544 z5_560)) (range_split (range_split z5_576 z5_592) (range_split z5_608 z5_624))) (range_split (range_split (range_split z5_640 z5_656) (range_split z5_672 z5_688)) (range_split (range_split z5_704 z5_720) (range_split z5_736 z5_752)))) (range_split (range_split (range_split (range_split z5_768 z5_784) (range_split z5_800 z5_816)) (range_split (range_split z5_832 z5_848) (range_split z5_864 z5_880))) (range_split (range_split (range_split z5_896 z5_912) (range_split z5_928 z5_944)) (range_split (range_split z5_960 z5_976) (range_split z5_992 (range_split z5_1008 z5_1024)))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_160 : ∀ i, 160 ≤ i → i < 176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_176 : ∀ i, 176 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 208 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_208 : ∀ i, 208 ≤ i → i < 224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_224 : ∀ i, 224 ≤ i → i < 240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_240 : ∀ i, 240 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_256 : ∀ i, 256 ≤ i → i < 272 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_272 : ∀ i, 272 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_288 : ∀ i, 288 ≤ i → i < 304 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_304 : ∀ i, 304 ≤ i → i < 320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_320 : ∀ i, 320 ≤ i → i < 336 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_336 : ∀ i, 336 ≤ i → i < 352 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_352 : ∀ i, 352 ≤ i → i < 368 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_368 : ∀ i, 368 ≤ i → i < 384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_384 : ∀ i, 384 ≤ i → i < 400 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_400 : ∀ i, 400 ≤ i → i < 416 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_416 : ∀ i, 416 ≤ i → i < 432 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_432 : ∀ i, 432 ≤ i → i < 448 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_448 : ∀ i, 448 ≤ i → i < 464 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_464 : ∀ i, 464 ≤ i → i < 480 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_480 : ∀ i, 480 ≤ i → i < 496 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_496 : ∀ i, 496 ≤ i → i < 512 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_512 : ∀ i, 512 ≤ i → i < 528 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_528 : ∀ i, 528 ≤ i → i < 544 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_544 : ∀ i, 544 ≤ i → i < 560 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_560 : ∀ i, 560 ≤ i → i < 576 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_576 : ∀ i, 576 ≤ i → i < 592 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_592 : ∀ i, 592 ≤ i → i < 608 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_608 : ∀ i, 608 ≤ i → i < 624 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_624 : ∀ i, 624 ≤ i → i < 640 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_640 : ∀ i, 640 ≤ i → i < 656 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_656 : ∀ i, 656 ≤ i → i < 672 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_672 : ∀ i, 672 ≤ i → i < 688 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_688 : ∀ i, 688 ≤ i → i < 704 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_704 : ∀ i, 704 ≤ i → i < 720 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_720 : ∀ i, 720 ≤ i → i < 736 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_736 : ∀ i, 736 ≤ i → i < 752 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_752 : ∀ i, 752 ≤ i → i < 768 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_768 : ∀ i, 768 ≤ i → i < 784 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_784 : ∀ i, 784 ≤ i → i < 800 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_800 : ∀ i, 800 ≤ i → i < 816 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_816 : ∀ i, 816 ≤ i → i < 832 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_832 : ∀ i, 832 ≤ i → i < 848 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_848 : ∀ i, 848 ≤ i → i < 864 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_864 : ∀ i, 864 ≤ i → i < 880 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_880 : ∀ i, 880 ≤ i → i < 896 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_896 : ∀ i, 896 ≤ i → i < 912 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_912 : ∀ i, 912 ≤ i → i < 928 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_928 : ∀ i, 928 ≤ i → i < 944 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_944 : ∀ i, 944 ≤ i → i < 960 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_960 : ∀ i, 960 ≤ i → i < 976 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_976 : ∀ i, 976 ≤ i → i < 992 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_992 : ∀ i, 992 ≤ i → i < 1008 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1472 : ∀ i, 1472 ≤ i → i < 1486 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 1472 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1486 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160)))) (range_split (range_split (range_split z6_176 (range_split z6_192 z6_208)) (range_split z6_224 (range_split z6_240 z6_256))) (range_split (range_split z6_272 (range_split z6_288 z6_304)) (range_split z6_320 (range_split z6_336 z6_352))))) (range_split (range_split (range_split (range_split z6_368 z6_384) (range_split z6_400 (range_split z6_416 z6_432))) (range_split (range_split z6_448 (range_split z6_464 z6_480)) (range_split z6_496 (range_split z6_512 z6_528)))) (range_split (range_split (range_split z6_544 (range_split z6_560 z6_576)) (range_split z6_592 (range_split z6_608 z6_624))) (range_split (range_split z6_640 (range_split z6_656 z6_672)) (range_split z6_688 (range_split z6_704 z6_720)))))) (range_split (range_split (range_split (range_split (range_split z6_736 z6_752) (range_split z6_768 (range_split z6_784 z6_800))) (range_split (range_split z6_816 (range_split z6_832 z6_848)) (range_split z6_864 (range_split z6_880 z6_896)))) (range_split (range_split (range_split z6_912 (range_split z6_928 z6_944)) (range_split z6_960 (range_split z6_976 z6_992))) (range_split (range_split z6_1008 (range_split z6_1024 z6_1040)) (range_split z6_1056 (range_split z6_1072 z6_1088))))) (range_split (range_split (range_split (range_split z6_1104 (range_split z6_1120 z6_1136)) (range_split z6_1152 (range_split z6_1168 z6_1184))) (range_split (range_split z6_1200 (range_split z6_1216 z6_1232)) (range_split z6_1248 (range_split z6_1264 z6_1280)))) (range_split (range_split (range_split z6_1296 (range_split z6_1312 z6_1328)) (range_split z6_1344 (range_split z6_1360 z6_1376))) (range_split (range_split z6_1392 (range_split z6_1408 z6_1424)) (range_split z6_1440 (range_split z6_1456 z6_1472)))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 80 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_80 : ∀ i, 80 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_112 : ∀ i, 112 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_160 : ∀ i, 160 ≤ i → i < 176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_176 : ∀ i, 176 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_208 : ∀ i, 208 ≤ i → i < 224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_224 : ∀ i, 224 ≤ i → i < 240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_240 : ∀ i, 240 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_256 : ∀ i, 256 ≤ i → i < 272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_272 : ∀ i, 272 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : ∀ i, 288 ≤ i → i < 304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_304 : ∀ i, 304 ≤ i → i < 320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_320 : ∀ i, 320 ≤ i → i < 336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_336 : ∀ i, 336 ≤ i → i < 352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_352 : ∀ i, 352 ≤ i → i < 359 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 352 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 359 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 (range_split z7_192 z7_208)) (range_split z7_224 (range_split z7_240 z7_256))) (range_split (range_split z7_272 (range_split z7_288 z7_304)) (range_split z7_320 (range_split z7_336 z7_352)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 25 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 9 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 25 → Z 8 i = true := (range_split z8_0 z8_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
  · exact fun i hi => z9 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_61 goal_61 := by
    have h0 : isConstB dom_61 goal_61 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_61

theorem low_61 : Lower dom_61 roots_61 goal_61 10 := S_61.noCircuit

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccccccccccc, 0, 2)] (by decide +kernel) (by decide +kernel) low_61

def target (x : Fin 6 → Bool) : Bool := (1107866739594493180 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [7, 3]⟩, ⟨.not, [5]⟩, ⟨.and, [8, 6]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [11, 4]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [12, 13]⟩, ⟨.not, [10]⟩, ⟨.and, [15, 14]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_63.testBit r.val = true →
    roots_63.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_63.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = goal_63 &&& dom_63 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_63.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_63 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = goal_63 &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hncT : ¬ IsConst dom_63 goal_63 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hwsD
  have hL := low_63 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_128132__k11_aux

theorem PEqualNP.Outside.V_meta_128132__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1107866739594493180 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1107866739594493180 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128132__k11_aux.upper, PEqualNP.Outside.V_meta_128132__k11_aux.lower⟩
