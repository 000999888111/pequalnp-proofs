import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_96049__k11_aux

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

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x1f3f5f7f1f3f5f7f1f3f5f7f1f3f5f7f1f3f5f7f1f3f5f7f1f3f5f7f1f3f5f7f
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x373777773f3f7f7f373777773f3f7f7f373777773f3f7f7f373777773f3f7f7f
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_79 : Nat := 0xffff000000000000ffff
def goal_79 : Nat := 0x57775777577757775f7f5f7f5f7f5f7f57775777577757775f7f5f7f5f7f5f7f
def roots_79 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def dom_87 : Nat := 0xff00ff0000000000ff00ff
def goal_87 : Nat := 0x37377777373777773f3f7f7f3f3f7f7f37377777373777773f3f7f7f3f3f7f7f
def roots_87 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_107 : Nat := 0xf0f00000f0f00000f0f00000f0f
def goal_107 : Nat := 0x557755777777777755775577ffffffff557755777777777755775577ffffffff
def roots_107 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x153755771f3f5f7f153755771f3f5f7f153755771f3f5f7f153755771f3f5f7f
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0x15375777153757771f3f5f7f1f3f5f7f15375777153757771f3f5f7f1f3f5f7f
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0x5577557757775777557755775f7f5f7f5577557757775777557755775f7f5f7f
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0x3737777737377777373777773f3f7f7f3737777737377777373777773f3f7f7f
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0x557755775577777755775577ffffffff557755775577777755775577ffffffff
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x1537557715375777153755771f3f5f7f1537557715375777153755771f3f5f7f
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_31
def pairsG : List (Nat × Nat) := [(7, 3), (7, 5), (13, 5), (7, 6), (22, 6), (13, 9), (15, 11), (13, 12), (15, 14), (30, 14), (22, 18), (23, 19), (22, 20), (23, 21), (29, 21), (29, 25), (30, 26), (31, 27), (29, 28), (30, 28)]
def r1sG : List Nat := [7, 7, 13, 7, 22, 13, 15, 13, 15, 30, 22, 23, 22, 23, 29, 29, 30, 31, 29, 30]
def r2sG : List Nat := [3, 5, 5, 6, 6, 9, 11, 12, 14, 14, 18, 19, 20, 21, 21, 25, 26, 27, 28, 28]
def mpG : Nat := 0xfffff
def pool6G : List Nat := [34218524738307]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ff00ff00f0f0f0f0ccccccccaaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffe10fc3e4fffffb3f5b6e9ef
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc00f83e0c739e30f592e867
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 20 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 20 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_31 == dom_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_31 goal_31 := by
    have h0 : isConstB dom_31 goal_31 = false := by decide +kernel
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

end S_31

theorem low_31 : Lower dom_31 roots_31 goal_31 6 := S_31.noCircuit

def isoMv_55 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_55 : Lower dom_55 roots_55 goal_55 6 :=
  lower_iso isoMv_55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31

def isoMv_79 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_79 : Lower dom_79 roots_79 goal_79 6 :=
  lower_iso isoMv_79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31

def isoMv_87 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_87 : Lower dom_87 roots_87 goal_87 6 :=
  lower_iso isoMv_87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31

def isoMv_107 : List (Nat × Nat) := [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_107 : Lower dom_107 roots_107 goal_107 6 :=
  lower_iso isoMv_107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31

namespace S_63
def pairsG : List (Nat × Nat) := [(7, 3), (35, 3), (7, 5), (13, 5), (7, 6), (22, 6), (13, 9), (41, 9), (15, 11), (43, 11), (13, 12), (15, 14), (30, 14), (22, 18), (23, 19), (51, 19), (22, 20), (23, 21), (29, 21), (29, 25), (57, 25), (30, 26), (31, 27), (59, 27), (29, 28), (30, 28), (35, 33), (41, 33), (35, 34), (39, 37), (45, 37), (39, 38), (54, 38), (41, 40), (43, 42), (45, 44), (47, 46), (62, 46), (51, 49), (57, 49), (51, 50), (54, 50), (54, 52), (55, 53), (61, 53), (57, 56), (59, 58), (62, 58), (61, 60), (62, 60)]
def r1sG : List Nat := [7, 35, 7, 13, 7, 22, 13, 41, 15, 43, 13, 15, 30, 22, 23, 51, 22, 23, 29, 29, 57, 30, 31, 59, 29, 30, 35, 41, 35, 39, 45, 39, 54, 41, 43, 45, 47, 62, 51, 57, 51, 54, 54, 55, 61, 57, 59, 62, 61, 62]
def r2sG : List Nat := [3, 3, 5, 5, 6, 6, 9, 9, 11, 11, 12, 14, 14, 18, 19, 19, 20, 21, 21, 25, 25, 26, 27, 27, 28, 28, 33, 33, 34, 37, 37, 38, 38, 40, 42, 44, 46, 46, 49, 49, 50, 50, 52, 53, 53, 56, 58, 58, 60, 60]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [34218524738307]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 1
  | 5 => 3
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x1ad59c2c
  | 5, 0 => 0xc37de605ad946b0386978ad2
  | 6, 0 => 0xbde6d522b749d50ab03b1c5f3e51fe3b2f71dd0629b5cb38
  | 7, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00000000f0f0f0f0f0f0f0f0cccc8888cccc8888aaaaaaaaaaaaaaaaff00ff00ff00ff00f0f00000f0f00000ccccccccccccccccaaaaaaaaa0a0a0a0
  | 0, 1 => 0xffffaaaaffffaaaa33333333333333330000ffff0000ffff5555555555555555ffff0000ffff0000ffccffccffccffcccccc0000cccc0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0xa36105796845736545
  | 6, 0, 0 => 0x7e361467a364d673614c67a361b67a961467362146
  | 7, 0, 0 => 0x7a36146
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffffff2420a0b9e39e36f7d7db3dd6db8fecdd79defddecfdffc2f92ff07f239e21036f7020b3dd6db8fecdd79defddecfdf
  | 0, 1 => 0x3ffffffffffff4c22924701320001efc000fdfa18840884c083ffe103fff020ffffffffffffecf6102e3f020
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffff00000031c39e3071c3c30c0003838c0c18c06cdec3cff80f80fe07f031c000307000030cd64383eccc18c06c06000c
  | 0, 1 => 0x3ffc06fffe3cfcf329bc7c1330003ffc001ffff9cfe4c84f0c3ffc003ffe000f8cfe4fe3ffccc30000e0e000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 15 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 15 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 15 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 15 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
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
  | 6 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xee12c54dc7c050a869904ec9
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x3
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_31 roots_31 6 s ws hint
  | 1 => checkCutEntry dom_55 roots_55 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 6 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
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

end S_63

theorem low_63 : Lower dom_63 roots_63 goal_63 8 := S_63.noCircuit

namespace S_95
def pairsG : List (Nat × Nat) := [(7, 3), (67, 3), (7, 5), (13, 5), (7, 6), (22, 6), (13, 9), (15, 11), (75, 11), (13, 12), (15, 14), (30, 14), (22, 18), (23, 19), (83, 19), (22, 20), (23, 21), (29, 21), (29, 25), (89, 25), (30, 26), (31, 27), (91, 27), (29, 28), (30, 28), (67, 65), (67, 66), (71, 69), (77, 69), (71, 70), (86, 70), (75, 73), (77, 73), (89, 73), (75, 74), (77, 76), (79, 78), (94, 78), (83, 81), (89, 81), (83, 82), (86, 82), (86, 84), (87, 85), (93, 85), (89, 88), (91, 90), (94, 90), (93, 92), (94, 92)]
def r1sG : List Nat := [7, 67, 7, 13, 7, 22, 13, 15, 75, 13, 15, 30, 22, 23, 83, 22, 23, 29, 29, 89, 30, 31, 91, 29, 30, 67, 67, 71, 77, 71, 86, 75, 77, 89, 75, 77, 79, 94, 83, 89, 83, 86, 86, 87, 93, 89, 91, 94, 93, 94]
def r2sG : List Nat := [3, 3, 5, 5, 6, 6, 9, 11, 11, 12, 14, 14, 18, 19, 19, 20, 21, 21, 25, 25, 26, 27, 27, 28, 28, 65, 66, 69, 69, 70, 70, 73, 73, 73, 74, 76, 78, 78, 81, 81, 82, 82, 84, 85, 85, 88, 90, 90, 92, 92]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [34218524738307]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 4 => 1
  | 5 => 16
  | 6 => 47
  | 7 => 20
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x336108e1
  | 5, 0 => 0xd6e2ebedd5866c80ca966dddc7b0e497b1ad7cd4ae245655ac69b74aa2845c1c86aba65e6c5bf4326504eb9f3ef530061d3ff6b41cea894d0dca6fee0d4d490b
  | 6, 0 => 0xdb704a1bd9667cead829fba3cb90f501baaba8f4b5f8d655a901b347a7c2754fa6646c86981c673a97ed192a8c5eb5b18a071bc785e137fe85ceb75c83d76acd7ed96d5772f21ec070c477316656f7a7651c96d75c01bfb556ad97d7525fead350338ef6490d936842d54070425e070d41e99aec3dc4a6ce3d5fa69236bbc0f235eac25c331a052a3178bb00209858412045feb61f601a701d317e921cea894d169cc22d144cd8a713f27ec212c2d058113f1eed1081a2b401dd844b
  | 7, 0 => 0xdc0183aadbe94161b6d73b30a901b34798d50eed981c673a91cea01a8d056f3f7fb0708f755dd770681b177264d78d5f635a9ce34bba737545c2a0bb39b48ded305b944b263adc022045feb61a9ed4b0
  | 8, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff0000000000000000f0c0f0c000000000f0c0f0c0aaaaaaaa00000000aaaaaaaaffccffcc0000000000000000ffff000000000000ffff0000f0f0f0f000000000f0f0f0f0cccccccc00000000ccccccccaa88aa8800000000a080a080
  | 0, 1 => 0xaa88aa880000000000000000ffff000000000000f0f000000f0f0f0f000000000f0f0f0faa88aa8800000000aa88aa88333333330000000033333333ff00ff0000000000ff00ff00aaaaaaaa00000000a0a0a0a0ffcc000000000000ffcc0000
  | 0, 2 => 0xff00ff0000000000f000f000ffffffff00000000f0f0f0f0cccccccc00000000c0c0c0c0557755770000000055775577eecceecc00000000eecceecc8888888800000000888888880000000000000000ffffffffaa00aa0000000000aa00aa00
  | 0, 3 => 0xff00ff0000000000ff00ff330033000000000033003300eeeeeeee00000000eeeeeeeeaaaaaaaa0000000000000000cccc888800000000cccc8888555555550000000055555555ffccffcc00000000f0c0f0c00000ffff000000000000ffff
  | 0, 4 => 0xffccffcc00000000ffccffccffffffff00000000a0a0a0a0ffff888800000000ffff88880000000000000000aaaaaaaaffffffff0000000055555555fafafafa00000000f0f0f0f0e0e0e0e000000000e0e0e0e0003300330000000000330033
  | 0, 5 => 0xffffffff00000000aaaaaaaaffffffff00000000ffff0000ffffffff00000000ccccccccfffff0f000000000fffff0f0ffffaaaa00000000ffffaaaaffc0ffc000000000ffc0ffc0fcfcfcfc00000000fcfcfcfcc0c0c0c000000000c0c0c0c0
  | 0, 6 => 0xffffffff00000000ff00ff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc20404
  | 5, 0, 0 => 0xc2641154204c60750c25c1254358204c50ca095254308150750c24d21d510c204c50c2050254308130f5282381254304c34750c230b1d4328204952060451d431811445
  | 6, 0, 0 => 0xc204541c60ca84114760c204580760c205a7c7608115060760ca04534760ca582049644308115f600328204950ca08114960c214b78760ca09d48760d608115060ca04535c60ca09b14760c20506876
  | 6, 0, 1 => 0x29608115860ca081166628205a60760ca09514760c20457dc60ca58205a694a08114760d609704560ca081247608115f60760ca08116460ca14b34760d608115f60ca0818da60ca58254560ca8820456
  | 6, 0, 2 => 0xe70852c7628214b60760c205048760ca58214b60ca09a2c760ea08114760ca58204560caa68147644328214b60ca08168760c214b7c769c808114760c115034760e758204560ca0811636
  | 7, 0, 0 => 0xca081bc51dc00ca08168760ca08115a1dc32820453477b832820451dc00c20457c760ca0811521dc32a908114770ca0ad0451dc39ca08114770030811501dac0ca08114770ca081a051dc3282741147700328114d1dab0ca0811477
  | 7, 0, 1 => 0x32820451d83c0a081147700a0811581d800ca5820456
  | 8, 0, 0 => 0xca0811476
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffffff921040b9e3979b7befd5e77efbbd9f7ffffffe484102fff8907ffe0839e3979b7befdb3dd3bdc7f6dd79dfbeef67df
  | 0, 1 => 0x5e77ef921040bffe241fff8201871a1921040979dfbeef67df4c22c42380923f0bf91fe0fc85e77efbbd9f7fffe241fff820
  | 0, 2 => 0xfc2fe47f83f23ffffffffffffb3dd3bdc7f6de862041109820ffffffffffffc4954ae6165970000006defbf5709f90ee07c8
  | 0, 3 => 0x3d01b807c0dd308b108e0248ffffffffffffd79dfbe484102b3dd3bdc7f6de862041109820ffffffffffffc001dbe0007df
  | 0, 4 => 0xffffffffffffffffffeef67dffffdbbffff6dc000000a726ddffffffd63648bffffffffffffe78e5e6defbf4000000000000
  | 0, 5 => 0xffffffbbd9f7ffffffffff922ffffffde7f6dffffb79fffefdffffffffffffffebff9ffbffdf7df7ffdffffe8e306931bcb5
  | 0, 6 => 0x3fffffffe4fca
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffff8000003003861800e300630e69bd873fe33fe4000000fff0007ffc0031c3879838e3c30cd191c1f6cc000380000000
  | 0, 1 => 0xe00000003ffc00183800038f1e19f1c70c0003806c61c3cf32e6e3e0933e03f81fc0fc00630e680c0033e30001fc7000
  | 0, 2 => 0xf80fe06003803ffffff838e3c30cd1900030c3fffc7f939e3c30cdf91f1f7cc0000006061830000007fffffc0003806c01c0
  | 0, 3 => 0x7f01f80fc0ff200b818c024036fdff9fdf7fc18c39a00000030c0001c1c60fe73c65909e30f8cff960038c0003ffe000fff
  | 0, 4 => 0xf8cff97f1ffcffffffe03000cfff0007ffc60c0000006f61cfffffffe4278c31cfbfb838e3c060c1e00c30f01cc01a03800c
  | 0, 5 => 0xffffff9bd873ffffffffff000ffffff9c1f6cffff879fffe3cfff0e6fffc73fe03fe1fc0ff0f7cf1f7cffefc003060000c30
  | 0, 6 => 0x3fffffffc0fc0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 49 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 49 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 49 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 49 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 6 0) :: stateWiresD n (ids >>> 6)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 6 0) :: stateWiresS n (ids >>> 6)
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
  | 6 => 23
  | 7 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xe59d1defdc0183aac1099fbcb6d73b3089ad683a83ffe237755dd77071c2f0086db588ec5fd5ebf55683237b555414c351b368b9518e9687511aa87345c2a0bb41e9521b3d43f70536d20b0d307215ee241be5fc1dd6fe4403898a7e
  | 7, 0 => 0xe63e0d27d6cbe2acbf6890afb146d47659870de0315bc6450ab1a8840837428402700567
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x1a6258989018
  | 7, 0 => 0x21968
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_31 roots_31 6 s ws hint
  | 1 => checkCutEntry dom_79 roots_79 6 s ws hint
  | 2 => checkCutEntry dom_87 roots_87 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_79 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_87 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_95 == dom_95) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 47 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 47 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 20 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 20 → Z 7 i = true := (range_split z7_0 z7_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_95 goal_95 := by
    have h0 : isConstB dom_95 goal_95 = false := by decide +kernel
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

end S_95

theorem low_95 : Lower dom_95 roots_95 goal_95 9 := S_95.noCircuit

theorem low_111 : Lower dom_111 roots_111 goal_111 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000f0f00000f0f00000f0f0, 3, 7)] (by decide +kernel) (by decide +kernel) low_107

theorem low_119 : Lower dom_119 roots_119 goal_119 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff0000000000ff00ff00000000, 3, 35)] (by decide +kernel) (by decide +kernel) low_87

theorem low_123 : Lower dom_123 roots_123 goal_123 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000f0f00000f0f00000f0f0000, 73, 89)] (by decide +kernel) (by decide +kernel) low_107

namespace S_127
def pairsG : List (Nat × Nat) := [(7, 3), (35, 3), (67, 3), (7, 5), (13, 5), (7, 6), (22, 6), (13, 9), (41, 9), (15, 11), (43, 11), (75, 11), (13, 12), (15, 14), (30, 14), (22, 18), (23, 19), (51, 19), (83, 19), (22, 20), (23, 21), (29, 21), (29, 25), (57, 25), (89, 25), (30, 26), (31, 27), (59, 27), (91, 27), (29, 28), (30, 28), (35, 33), (41, 33), (35, 34), (39, 37), (45, 37), (39, 38), (54, 38), (41, 40), (43, 42), (45, 44), (47, 46), (62, 46), (51, 49), (57, 49), (51, 50), (54, 50), (54, 52), (55, 53), (61, 53), (57, 56), (59, 58), (62, 58), (61, 60), (62, 60), (67, 65), (67, 66), (71, 69), (77, 69), (71, 70), (86, 70), (75, 73), (77, 73), (89, 73), (105, 73), (75, 74), (77, 76), (79, 78), (94, 78), (83, 81), (89, 81), (83, 82), (86, 82), (86, 84), (87, 85), (93, 85), (89, 88), (91, 90), (94, 90), (93, 92), (94, 92), (99, 97), (105, 97), (99, 98), (103, 101), (109, 101), (103, 102), (118, 102), (105, 104), (107, 106), (109, 108), (111, 110), (126, 110), (115, 113), (121, 113), (115, 114), (118, 114), (118, 116), (119, 117), (125, 117), (121, 120), (123, 122), (126, 122), (125, 124), (126, 124)]
def r1sG : List Nat := [7, 35, 67, 7, 13, 7, 22, 13, 41, 15, 43, 75, 13, 15, 30, 22, 23, 51, 83, 22, 23, 29, 29, 57, 89, 30, 31, 59, 91, 29, 30, 35, 41, 35, 39, 45, 39, 54, 41, 43, 45, 47, 62, 51, 57, 51, 54, 54, 55, 61, 57, 59, 62, 61, 62, 67, 67, 71, 77, 71, 86, 75, 77, 89, 105, 75, 77, 79, 94, 83, 89, 83, 86, 86, 87, 93, 89, 91, 94, 93, 94, 99, 105, 99, 103, 109, 103, 118, 105, 107, 109, 111, 126, 115, 121, 115, 118, 118, 119, 125, 121, 123, 126, 125, 126]
def r2sG : List Nat := [3, 3, 3, 5, 5, 6, 6, 9, 9, 11, 11, 11, 12, 14, 14, 18, 19, 19, 19, 20, 21, 21, 25, 25, 25, 26, 27, 27, 27, 28, 28, 33, 33, 34, 37, 37, 38, 38, 40, 42, 44, 46, 46, 49, 49, 50, 50, 52, 53, 53, 56, 58, 58, 60, 60, 65, 66, 69, 69, 70, 70, 73, 73, 73, 73, 74, 76, 78, 78, 81, 81, 82, 82, 84, 85, 85, 88, 90, 90, 92, 92, 97, 97, 98, 101, 101, 102, 102, 104, 106, 108, 110, 110, 113, 113, 114, 114, 116, 117, 117, 120, 122, 122, 124, 124]
def mpG : Nat := 0x1ffffffffffffffffffffffffff
def pool6G : List Nat := [122524394521347]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 4
  | 5 => 49
  | 6 => 360
  | 7 => 1116
  | 8 => 567
  | 9 => 41
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xbd05660d9691853682e4baff5b8e74c3
  | 5, 0 => 0xfa1cfca6f1641446eb4c0b56eb3042eeea321d67e7d3c234e124428de0cf3b30d795cdf0cc482564b8a9db05b84f61b5b531e875b1c6f693ad39df90a5126e13a2a6f901a123ba639e2e6a979de2de199cf30bd0915be7a28f507728864518238188810e7cf8c7337bbda8e36de1420f692fd2e16921e43e587ea80e4ca7df46449a4f8e3aa1f97634bb2cb930dbfd583078d48920118fc41c53173d19c2cb8916df99de131510050eee14ee0d4ea1960c9855ab0a534f020a14814d073698a6007af562
  | 6, 0 => 0x304d0e9c30195c342f2efde22ece26442ebfea3b2dfabd0a2d08a78f2d073ba32cad0f402c5c2eec2c0753bf2bb19d412b6bc2e32b0621eb2a6f31d92a2fd36e288c97d32813f04d27f70ab524a8be3c2434c0ec23bfb232238691a62027d2071d5780da1c09d3101b193e881a2198e818adc9761770b41d175d2d6d14effca114353b0c142d73d214098d9d139184bc12c6fcb911a20f1811a1d71f1125f339105945be0ee7cd580e021ae40d8db8be0d73d1330c356aed0bddac560b2e03e80b15df790a011d5308d60c0607d524e2074d527506f3c5e905935334057490ae0464019a0411924703eb20ac01b56f2900b5a09d00a7652a006c01280008d49e
  | 6, 1 => 0x5db9d5af5db689875d0afd395b6c0f0e5b28c82359255ca3591270ca57c89d6155f5b948558b55a353a72263532ee4175189849351479c63503a9af35012cdce5000b2be4fea113b4e9837994e4266e24e0bf3aa4d0f09f74ceebea74b0f04af4b0ec4cb4abc60b347f535e84781f1954757c117473e0f6d46f0af3b46986af94687b475453bb07d45108d5e4505dc3344ec471d44a6342d430699ad42c3e260425896a3411be60c4099386f3ff8f6c33f8092283dfcbe813cb86c4b3c25cbae3b009e1a3afa4bbe3a0257e83899a4b5380758e937d1e0ff378053da36f27e90357c0d0933ff83eb33efed5133e5026d32755e74313317ed30d6b87e30c5888e
  | 6, 2 => 0x86be70dc85f1785f84251e5e839cbd3882c1f5a882a93abc8250958f8162abd9810a7ec7803b15547f6e8d7f7ee6b8ad7ea6e41e7da944b57d3d691b7cee1c677c94ffa67c3b08807be55f417b9cc6367b7c1cf77a520af579d9207b789afcba775ea02a77569c5e76d61dc575b4063375036b4c7503155373776cfd7314442e7205fe8c7162011f7131aa286f75b21d6f3933c36ef731196e95811f6e73de7a6d20f6f66c7f574f6c4ae0376c4a2cf36b90accf6b0e12ea696559e469103196686af26b6844bb52677a0f146634b6df66322403654ed74864d4713d64384fda61c52e106152dbcb6137aba760f069835f93c5ed5f67c7c75eee86e25ee07af8
  | 6, 3 => 0xb1fcf22bb1f751f5b1b17f2bb129dd6fb0f4f6eab0b4465db07cb1b4b04dbc40afb35defae350939adfde563adf4fb33ad09b0afac9dc3c1abbd53e3ab5eed36ab3614b5aaf828d7aa45ed91a9cad8b5a97c5330a96ae5a6a950e2c2a8ea2cf6a88aac09a879eae4a661b023a5525631a25e61e5a1a120cca1373b57a092a3249e9937ee9df50bf899d70c9599b64f78999d84d3987f8cf697c01eab9785756a970f7be2961883d794ce04f493b6b81692bbb363925db14492596dea91e3713490bab655901cc38d8fd788b58e21020a8d11e70a8c38815d8b79b0108b1a2dca8a3c4a6c89f70a9b89e03cb3883aadde882b3dfe879de48f8784b1778747e33c
  | 6, 4 => 0xe233ddf9e2113708e185f455e124428de1057936e0caa825e07e4dbedf815b0fdeaad3dadd5b327ddc5618b3dbb40818d9f88319d9ed9245d96c06c3d92c999ad82076dfd7a01428d739673dd6d7de73d5c22248d51a9d32d4cdfd18d3f75747d221d9e8d1ebe6cdd0fc1334d04b706bce703374ce696241cd97e45acd76ea9acc8dd6dacc8a869fcc0e3e71ca960495ca5ff62ac9d706c0c841496ec6b32e6bc4fe1063c4e01ad5c475a335c3d9c9f1c38b44e3c2aeafbbc0c2243dc001035dbea7c444be74452dbe591888bda827a8bc2e4f7fbb6b0241ba3bb0a7b8e8b39db8dd83afb713f650b673312ab601597db52153cab46c7a37b296e063b23c23f8
  | 6, 5 => 0xff004f2ffed3f6a6fe370b98fdf324c6fd1518e8fce93208fce41761fc60c9defa8f5c3af9f2dc62f8b30644f7813f78f6a3c190f5d957aff583f5b2f52e61f4f4626638f460be41f2d71a29f00428faefc8d75defac61adee4c0285ee3592c7ecfab707ecf61876eca91f84ec9615f4eb5a7196e9f03ae6e8207639e7e01169e70ac6fae705e0dbe704dad0e46b2472e465f22fe43bec82e3035f8ce2610f96
  | 7, 0 => 0xe8866b00e770e400e150fb00e09b2580e021ae40de1f5230dc6ef200dba4b770d93936a0d7a5c7c0d4b12e00d1cb5990d164c570c50b1400ada0c450aa9374f0a35e04f097f320209744d75095cf0da08c283d808c240fe08b20ca808a7947a087765cb07ec300307d524e20790d9d607557b2e07531a4906c3818c067954720676d91e06702c4b065e0f150657949e060a6a3f05f03e6b05af99e505adbcb604efe59204e1c8140427d27f0410624904034158038efa67034602490304e10f02f6ee5302a3fdd3023c0b140220a7520202699801a7ccb701a4701e01a196cd0197fbf401255ebf0120fe3f00f43dfe00ef0bbb007b5c680043974d0008d49e
  | 7, 1 => 0x1ef0fd6b1ed7b4ba1eacc42f1e99ebb21e3926c81e2dbf171dd055221d8638801d622dc91cf3abc81cd9d5571cc2cd331cbdc7791cbc460c1c5b8e121b56186d1b5428471a48036e1a35a33b19b4028a1978bc7b196d30ed194a8506190a30ae18de981818c6294d17d3959d17b4472e17a7f14117a70f741776e90c17696cbd173e0bcc16d9da46164c7bca15e8205c1581cdf21551c199153adc39152b014d14f4073814a008631495e8cf146f336d144f6df014445eca142b739813fbdc6d13ee706013a9910b138e4896135c295e132d12cb1271289b1225f8b411c1248410ffcc9c10d752fd10cdc72d102d02070f9969650f386bd50eb93ba60ea9ae16
  | 7, 2 => 0x2c625c792c4e53372becf9ce2bb7946e2b4d2cc72b28243f2b1d94122ac4af9d2a32dfd32a1d15ee29fc97fd29d3eeee29cea10f297e20ba2945291728e7c898289db0d8286f23d62803c2a027a4ccad2786bf9e278550b22733fa08272e39c326fbc75f26eefae1269334e22682ce26264d6d512631db79260eab1225de164a25de118e254d36b0250991482461f799243200b42431c40d23daaaca23bfb232238a0ac2236125062354caa72310812422b4058122a49436227deb88227d3eb22277646121fdaa3a21fb3c1521fa416d21e9ae5821450cbf213ce52a213031da20d21eec20b904b820538cbd203d3dec2022f7f51fd13f7b1f84e77c1f57b337
  | 7, 3 => 0x3c58cffc3c1464d73be3c2d13bcb07e53b8824803b6aee903b3fc5323afc10ba3af589933ae6eb4a3a8479023a4972cf3a0bff5239e83284393f3135390fc926390cb3d138829661386c0391381163b338095fd837ef00093715035a36b9042e36987643367e9fd23639bd94360fe99035e052fb35936e44357289ce35001e8d347febe2341521d833e5026d33cb3d6632fe15b232a63d723283629332351ff43159e505311bb3873102725030e7722a3086a76c2fedfe282fb959702f89bf642f6365902f333c692f2efde22f2ce4cc2f2bce852ee454242ee22eff2ecfcbc82e93880f2e6248822df7d7e62ddb2bc12dd03e132d93de222d1ac6c52c7a019f
  | 7, 4 => 0x4cdeaee84cafc42b4ca853ad4c761c6b4c1cf48f4ba1a81c4b96cca04b8ffbaf4b12ac744b0cd06c4ac5b9a74a68e7be4a4703a8499c06d44991c11b491f79bd4896ed0a486c235a4828aa5d4807e49647c017e047bc257a477ff63c4764b0df4757c117471319634702e3a946c0099e465240e0454d69c94524bc4e44a22269449cab7f4479d76e446b1f00446036eb44046dfa43e0e87f436973a04342d4cf42ae8abc429b3b20425d14d84213ee514211d02241c34e494141199a4131d7c840fe227940c821be40bfb1b8409688944066c69f4022f1df401fcdea3fc633823ed636573e8cd0443e5c3b7c3e06d4c33dac13b93d9fb38e3cf995223ca96c02
  | 7, 5 => 0x5a71f4e75a6cc2a45a6aa0d55a25d20559ff99ab59d96bce59718cb45948580758d6503158344fd15818077d57bec23a57acf5a35795859a578cc4ca577b17375725e493570d35f956d1789a56c1455d568b7174562564d95551505d54d8a89254b1a44f549fde8e549124eb5489019354492d175425533753e17c7d53c9580e538cfcff5376a6c5536d2ffa536202f25346b532531b31dc525ce92852313ac050eaabdd50984c77505dcea95042894c502928634fff538e4f93288c4f56601e4f4815b24f336a0f4ef1dbd54eb6b8364e6ac64b4e6690584e520b5f4e46cbc94e1cfbd54dc6c8ac4da6e49d4d7b36354d7743cf4d4037b24d177a2f4d0b7c7c
  | 7, 6 => 0x6a927a5a6a33f91d6a1c891469990658699313ca6960a122691db11f68f3786a68e44eaa68d53e0868a799566884e64b680f90c667a635d26769073666d03091669b509e668e77e766726a6365f95b6765ebb6d065cc90dc65977d3364e7d4c564e1c1c764cfb05664bd717b64b776ef64b2fce363ebce2363e67dd563db6dba636292ca6301877c62fce8eb62f03147624ff4ad621a2c0661ba7c19617e618d61535a3d614fd4dd604edc365ff70b5b5fdbc5fe5fbd65735f4d24115f24cf165f22052f5ece9c195e1dd2775e0501665da43b845d514b225d0cb1505caef5b45c226c915bff5dc45bc33a845bb43a725b73dee65b6f40065aa9b1995a85d80d
  | 7, 7 => 0x7a078e9c79e690827959983a795538f8791d24457911f3f0781e80ad7802883377bc3f9e779110357779e7657756b3d07718e9d576ac95257672d19d76578c40763c333675b356ec75ad07437599cde47595b231759330d27510ce19750fa78174e82d5474e708f1748405527451b6ed73f9f53b7358b51c734c64ea72edbd6672eae7d672e34c0372dd1b1872ab8de571d5ac2471d572e171d4278b719c77ad7197f39371547563714b266f70a4d5f170962caf708c04e070303bef7014f6927001187e6fc74e8e6f6cd7e26f528c796f487ee56e6214736e4f0ae36df643806dbcc31a6c566ef36c1645816be028246b60ac376b47c2456abb534b6aaf5ff2
  | 7, 8 => 0x8a5ac1bb8a49a06c8a10c13389f4256989e1cbbf89da4aa789c1a69789aa10828973e9a488340abd87ec1fa787e6404787a8a7948741a3d287224bff8711950b86f8adcf86e0ebc586b037168694873c8691a0b4868e9052867edc2c8615ffc985d32e1385516362846045eb84601dc68406884283e9a44b83b5fb248323c83582c7631382af60f181e47ccb81c1c98d81aa8ebf81a487f2819bd6518134d45d811cafee80b5fa648093b5a07fa5f7257f1e38707dc0c5337d6d98b07d6a39f57d5422ea7d4c2e8a7cfa965e7c1e760d7bfdb00e7bd729d77b9a23a97b7b61237b6825987b4e4f277b4e07a07b35e3317b35145a7b18f47c7a6ad20f7a38a14b
  | 7, 9 => 0x99cd4b27998d621b993a630598b731ef989d0343985cac5497ed280797b68f5e970f7be296dc47849670a7c59669fe6e9658fa6496579cff95d83e2b95ca53bc95c2828c953208b3952d7dfe94b41c9b943088ac942d891b93e64aca93cc7459930f528192a18dff91c34b2891560a88911eb1e09113a2ba90f0952e90bdb45090ac4f6d90356a2a900740a98ffc56bb8ff38e718ff1716e8fd1371a8fc166988f9568fc8f725fa98f3b2d0a8edc8e0a8e40b9f28def29128dbaa8ff8da15e9c8d8e7ded8d082f448d003f0a8c9fa0c28c755d0f8c4fa5918c20472d8bfecba98bd8508a8bba12428b78f2068b5765328b0c0f388aece8ca8ad0161b8a93abcb
  | 7, 10 => 0xa80442f3a7fd71c0a7c984ada793f38da73b2015a739e862a72421c6a7128248a70b66daa6c8dad4a66d4e44a658f42ca621e659a61f83cea6017723a5ec3a98a5c4d7f7a5b70c88a4e76e44a4cdcac3a4c6bab0a450281ba40dcb03a3cc07efa3bf2f38a33352e7a30f7804a3005f23a2d4b0bba27a91eba262ff61a23fcbc9a1d8d538a1a5e786a1a089eca18a62a5a1531ba5a13bc272a12ecd69a0d8e4b1a08139bea07c15f6a0418552a036a3e39f9f55a89f3a78fd9ef5815a9eba6de59e36c5729e1a62689dede79d9d8224e39d73ec449d1992669cee68d59cc42ee09cc06a8a9c7c32a49c542b6c9c1267809b6584499aaf8eb19a4fd72699e4c5ee
  | 7, 11 => 0xb3269d65b2df2d80b2c888ccb2789a5bb241cdbeb20087d8b1fd8d1cb1bb2f02b1826e3eb17be717b108c248b1011c33b100fa23b100766eb0fe1a18b0dad186b0b4465db07fffe4b07f63bfb0616476b0121dedb009285daff01394afdf39f1afd14f71afa095e0af5c0aa0af476e04af398a15aee59c98ae996afaae893182ae1cc239ae0e295eadc0bf04adaba330ad87244fad466f34acf94f05acdf401bacab0d94ac9d4b7eac66b07fac564c50ac0010adabc0c7b1ababa13bab82dd7eab7ff64cab3cec68aaed7a6baab77baeaa61763caa0b4670aa09ed8ba9eb243ca9d06575a999d69aa9872644a8e39f53a8dea079a8bb7d78a81b405ca8138e2e
  | 7, 12 => 0xc047c27ec02a5132c01218bfbfebf4e0bfcea4f9bfce8249bfcbdab7bfc77b96bf898c0cbf30128dbef280debe8e421abe642babbdfc065dbda5233cbd88c20abd5e918cbd44dfe2bd2f0dafbc8e84eabc041709bb52d5edbb4280f2bb4021c0bb2066aabafc1876baf17c84bae5cfe9ba1b0b31ba125d3db9c93253b9af5be2b99cdd83b94fde4eb92198a4b90d6a22b8c43766b89a4bd5b85f6718b849abcdb7a1f54db79e84f8b773a68cb7641f07b7599c14b718b6bfb6e288a1b6a94f63b6a7b82db6a008e4b69d1d95b609e102b5b41ea3b587629db55bb435b549a218b53ce134b532cfe4b5132dc8b4f95757b4e29900b44c6f97b40f1e9bb4038ef6
  | 7, 13 => 0xcd679067cd3bf0fdcd27cc26cd221a8ccd076eafccc7b9baccb22fdbcc5035cdcc439624cbd630d8cba89c1ecb756e3dcb214f4fcad0af47cab0b24cca41c0b5ca395434c9fc47bfc9adf2d8c992ad7bc9472e35c945605bc940712cc93052ddc926dd4dc8ec387fc89102e4c87f1780c83b72e0c7ef54a9c7e8a119c79a3142c7699c7ac74e6cd8c74c66ccc6d4cfb4c639282cc5faadc1c5d9fc4ec56630fac55d654dc544aa61c51cd6f8c513fa78c4ee8115c4817af6c45af3f8c4524688c412c41fc40971b8c3fe1b7ec3e25d53c3d9c9f1c36caec7c315da6cc2dfd697c2d5e48fc2896ba2c1f928aac1ef4465c1b1ebb2c1445df8c139a2aac07bc497
  | 7, 14 => 0xdb9041d3db0b6f7cdadb41b2da4d867dda208f12da1970d4d97d4c3fd8c02ba6d8be3c61d8bcdf0bd8a0898ad8927e74d86124bbd80a24e8d7444a92d73e7c1cd6d07c34d6bdb90fd6a92867d65227bbd63ff00fd5f4d95dd5ee6135d5e345e0d58d63a5d56e983cd4e74b6dd4cc0610d47d0621d4276c00d3cda65fd3c0a624d38e8ab9d2f4a8c9d2aa8330d272f85ad207b484d1798458d157af5fd12f9898d1187107d1154594d0ab224cd0563805d03342e0cffb5bd1cfddd77ecfd24550cf87cb7fcf2c2d18cf10e7bbcf007eb0ced8862ececab364cec27173ceb9b6ddce0d0bd6cdf675b7cdf4cdc0cdf2bc76cdd9d967cdcf6dd6cdaa72fecd787ffe
  | 7, 15 => 0xea549961ea4a9d1dea3077b9e97b99cce971455ae94a1f89e87bdcd7e7e832ffe7dad2e7e7b277ffe77ea3e2e768d194e74cb083e7474c9de71c8a33e71bdb8de7014963e6e90fb6e6a8848de68a484be6289830e5f53b92e57c8292e53bde67e4d3fea7e4cb9d88e4c9e5cee4c98a1ce47579c2e4191063e3b64ea0e3b0db78e39f7481e36d6b55e3322e74e327c76be31d95b3e28627c4e26a1b85e26685a8e23e7e91e1693461e14cbadce135bd76e10f2816e05e3736dff4b650df8152ffdf2762b3de71c2e0de3a05c4de2370f6ddddfcd4dd8c6fafdd80df89dd61d515dd568e15dcd42ee6dc9f5b07dc7fb8ebdc7bc685dc3b8754dc38f478dbb40818
  | 7, 16 => 0xf90ad869f8c8c61df85308cbf7aedcd5f77b1853f75b0221f736c5fdf707e9dcf641e5c9f637def2f619c097f5fc8564f5edb246f5b5b326f583f5b2f57a3268f569e318f5513c56f4ff4e6df4ed8922f3f94533f3e98d4af3e928d1f3bcc0f0f360f7fff33ec79ef2ec0243f2e1f960f2840f3ff264f621f241d8f5f2361fb6f2028518f1ec2fb6f19da58bf19545e5f1910b3ef182ed6cf0fc75ebf0ddd89cf0befecff0b3b958f0af8180efd3f059efc8d75def06bc65ef02c9ffeef3e85cee6c8667ee0b88d7edfa5cdbedf0b573edb4ffc6ed9507fded65709fed4a2b42ecd489f7ec5b0c38ec4ec86aec17c2d5eb404cd6eb1e4ed3eb030976ea86bbdd
  | 7, 17 => 0xfffddb10fff47b90ffcfb59fffc76ee5ff7ee44bff26a9bffeb30b80fe98da58fe8fcff3fe417e53fd8b81ecfd4531bdfcb67ba4fc63b755fc50926afbf848d4fbecae62fbe86614fb3a3182fb33ed66fb127e70fa63eaaefa61d661fa2fd98bfa170e53f9a38dadf972b67df94c7995
  | 8, 0 => 0x1c149d851b7a5e6c1b0398801afe2ed51a7c3e521a64ce4918d249fc18391aa41791331a17200d3a171875c616d17ef21682b9f015ecdf7b13b9b29913741cbf13172ba712d340b4127e0843126a08af1262713b12034bf411f56dd811aa665d10cf47f70fc3b1df0f0eb80d0f06994d0dcb36fc0d3268a60d164c570c773f860c70cee30c5d09e50a7b81a90a6e173a0a39349c09f7d68d09de22d109d344ce09c00ece08f35af20833f081078c23020765cd41074f616d072f7f9a06d3b6a9069910f8068a0226060e111e053879fc04dcbd2404c0635403ec781103954e62038efa67030b9f2e02c61e3b02aad2c500e34df100ddf2a300cfb35b00274461
  | 8, 1 => 0x3415ef4933b6820b32f7a626321af598320ae77e31cd2cc231a90883316461b03152d1b931506f2e2fb62c572fa0f73f2ecb07db2e5ad0f42e4d59812de6aff22dbc729b2d85324f2d35ae4d2d1dfdc02cfa12642c10b1772c07c3d52b7606152b0027cc2adb030f2a4383fa29bd37e2298a64c92866c5e2281f543527dadb4827c22c9a27b71d74279ef9052770017727612f0a26bb16d2269fd175268634342629e4ba2617efd525405a8a25195b0f25050bbd2337f35b22f9a6db224ab55922406769221c6cc021149d5020ed1b2620d44a15209f67771f7e3e631f598dcd1f30158c1f17362a1e3e88b51d29cf891cf51ab41cb620801c4f9d401c429a3b
  | 8, 2 => 0x57071c3856bd2aed56b5937955ca6f1f55b56957552e3328547a381d537b981c53064a72527d522c4fb656414f47666b4f3dc68f4f23b3f54ea4dd984ea3b7004e67f5304dbc31794c94147b4c197ce34beff0934b68370a4a3e12424999d4f84982a83a48e5487848dc8e644881287347aa86504757c1174729fcca4719203d46b8ecfa46710d20460f732744fa1db344bce07c44a1f912442689d9432e9c9b4127055141063c8740c7e707404bf199404419283e376e473e1d5bad3dadee153d4653de3cecc7523c5a87423ae9984b3ac240543a18cd3238e13390387c4ff23758d8c1374b2e6d36a42e083665029135c8138a35758c3a353ad8eb351f28e7
  | 8, 3 => 0x724cc6ed723112c2722d9dc0716e180b70c409cc709007b36ffad12e6f534a0a6f35f92e6dc0f7796ccba2d86c6fb5386c3fb0cc6c2af9786c0355d96bdfc9916b8ac6276b8102dd6b70b38d6aad1ab569a020e969982383683cf02b67c3833567bbebc166a00faf66849277661ad9ab65dac0ce65cfa7d265a3f96a658d4dec6589e6d0650d0185640b0b2163f785e863edca6b63c0dad36310ce0162d211796256236e623d59bb61c4ca0961aab76f611f4c9560e2837260516d925fe8db155faa0f485f8fb3395ee1b02f5e76f40d5e48a0085e46c38d5e10b92b5df314645cf92bd15c09abb45b642e405b24a1305a85d80d5a3189ca5926e5ae573356b7
  | 8, 4 => 0x88a5e10b8879ac178877f910882cc929878bfb7786ca8c49869920c3863e8dca84bdd5fe84973b66847d64f5841082cd8408eb598404f51383f51b858379858d82bb3d8f82912c5381c1c98d80f8674380bf2f298059a2527eb1fcf27eb028c67e66cd0b7e439ce07e29b6107e29734e7e221e9c7df89e587dc0c5337dbe67387d7af2fe7c987b027c64df8a7bf70ee07bf0e1537be06ce07b6994847b560a617b4f81ea7b34b1e67b18f47c7b0410d47a72d5957a4a86af7a42ef3b79eed83c79b5eae5799d71c77978981277e27677769239d87610422375ae762f75a3384475799391748f851c7451b6ed744b2fc67433b9e773f5bfea72f0848b7276fc04
  | 8, 5 => 0xac0707d9ac040c56ac03c689ab623f55aaa0bd87a9ebd2e2a8249728a7d6ccb2a7a34756a70942c5a6802427a5eab8fca535ce57a477d151a4050625a390573ea2dc573ea29f25d4a1227608a0cdf1f5a025d6c49fcaa3459f8059509f4f019a9f4b0f349ea809f79def3eb19d4346a79d1ccf2c9c2db8489bf7aabf9b6fd2399aca54c599f353819980045f993d545b991d9b8b98c4220c978a38e596d8ef6196d0746a96bfd52d96a4d8cf943ff73d93ef512a93e7b9b693b2d71892e0a5cc926cfd6e9132947790bdf7528fa7fb968f7e85b78dbb17a38d9ed34a8cf9d90f8c564a1f8bf9ac1f8bd5dd3d8b44b64e8abc432d891d8b73890870db88e8cebf
  | 8, 6 => 0xca5ab8dac992ca3bc926dd4dc7bf2e41c78e6c5ac6961c3bc64959c1c5abd254c5a4b44fc5734682c473b8cdc423cc4ac401c7bcc3cac511c35c2706c31a71ffc267a10bc23db30dc1c961a3c01f313fbe4d4679be46a967be3cff8dbe33af47be2a3a58bdadf2e6bd248dbdbceb6dddbc61b383bb22517abaf17c84ba7e2584ba6a3759ba6412eaba5dd02cb9c254c7b995bea1b988c5cfb982696eb8a6039ab87c35b6b84fe4f7b7f3667ab7304f88b6e81122b6b87180b5cd03f7b4dfba16b399e06cb38e477eb2eae545b2b63c12b27fe60fb21419b7b1ea9346b1c03c6dafe6373aafb0ccd5ae6d5906ad8c860fad2b887fac857047ac6a2aeaac408e09
  | 8, 7 => 0xea3ddb3aea3077b9e9c11186e98519f3e955a311e93f53c7e83dbd95e7484ecae7014963e61bc707e5b9d19ce5b3348ae48b24f7e2699555e1daa23be1777f9de1693461e145aa89e04b7191dfc2f477dfb9ecf3df752a01df677197df1d7703debc7973de404264de2370f6ddfb1bdedd2676c2dcae7700dc7feceedb9571fcdb8f2005db22e5a3db1f1e4fda3e4308d9d7a6ccd980a4dad8bf007fd8bab93ed8b7690bd8a058a1d89d5671d76b586dd6d9413cd641f682d5a17579d569930fd4029aa7d39d0fdcd3803890d303e22ad2fc4ab6d2ef6187d2cc32a8d29025d1d12428ccd0cad57ccf539ec1cf451949cd3bf0fdcd221a8ccbf8a2e1caa8a944
  | 8, 8 => 0xfebd5997feb30b80fe9a5094fe803dfafdcbb131fdae81a5fdaccfecfd53c1b1fcf53485fc987129fc481500fbdf11d5fb7f6cb6fb5af1a9fb443382fae7ba87fad91c3efa8f48ddf9e44c09f9cf5244f9ca396ff967bef2f932dc54f8df323ff886cad6f7ed02aaf6b1a46cf69a8615f5d284e5f5a49bf4f50052a3f4a87c20f4292db4f4062968f3b5d1abf3710a6af3481209f2d2750bf2b86089f2721ab8f2510bcaf19e7e90f1551f9cf13d25b1f11ca230f0fd7c3cf0c94cbff08bbb4af023cf4bef463ff4ee9ef714eba09e59eb9a0147eb6e52dfea52f08f
  | 9, 0 => 0xfbb07c3ff4ea3e47ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1be137c31bd5e918cb777c4cfb398956eb2f317faac905a35aa179779a31aba40a11191f49222e770900b39ac85e9baae6aa615615c4f4d0e586cdc5d506e1bf94d8b8bdc4bb8176e4328eb013d421e44343d60ba2efa42272eaf12402a92cbe42a8b3470227957f715d5932112859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa88aa88aa88aa88aa88aa88aa88aa88ffff0000ffff0000ffff0000ffff0000faf8faf8faf8faf8f0f0f0f0f0f0f0f0aa88aa88a080a080aa88aa88a080a080ff00ff00ff00f000ff00ff00ff00f000f0f00000f0f00000f0f00000f0f00000ccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a0
  | 0, 1 => 0xfffffffff0f0f0f0fffffffff0f0f0f0fafafafafafafafaf0f0f0f0f0f0f0f0fffffffffffff0f0fffffffffffff0f0ff00ff00ff00ff00ff00ff00ff00ff00aaaaaaaaaaaaa8a8aaaaaaaaa0a0a0a0ffffffffffffccccffffffff00000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cccc0000cccc0000cccc0000cccc0000
  | 0, 2 => 0xffffffffffffffff0000000000000000eaeaeaeaeaeaeaeac0c0c0c0c0c0c0c0aa00aa00aa00aa00aa00aa00aa00aa00ffccffccffccffccffccffccffccffccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafafaaaaafafaaaaaf0f00000f0f00000aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ffffaaaaffffa0a0ffffaaaaffffa0a0
  | 0, 3 => 0x33333333333333333333333333333333c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8fafafafafafafafa000000000000000005050505050505050f0f0f0f0f0f0f0faa88aa88aa88aa880000000000000000faf8faf8faf8faf8faf8faf8faf8faf8eac0eac0eac0eac0eac0eac0eac0eac088888888888888888888888888888888
  | 0, 4 => 0xfa00fa00fa00fa00fa00fa00fa00fa00fafa0000fafa0000f0f00000f0f00000c8c88888c8c88888c8c88888c8c88888aaaaaaaaaaaaaaaa0000000000000000fafa0000fafa0000fafa0000fafa0000ffffffffffff8888ffffffff00000000cccc8888cccc8888cccc8888cccc888800ff00ff00ff00ff00ff00ff00ff00ff
  | 0, 5 => 0xffffffff00000000ffffffff00000000ffff0000ffff0000f0f00000f0f00000ccccccccccccccccc0c0c0c0c0c0c0c0fac8fac8fac8fac8fac8fac8fac8fac8aa88aa88aa88aa88aa88aa88a080a080fafafafafafafafafafafafaf0f0f0f00000ffff0000ffff0000ffff0000fffffafa0000fafa0000fafa0000f0f00000
  | 0, 6 => 0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0fffffffffffffcfcfffffffff0f0f0f0eeccaa00eeccaa00eeccaa00eeccaa00aaaa8888aaaa8888aaaa8888aaaa8888c8c8c8c8c8c8c8c8c8c8c8c8c0c0c0c0faf80000faf80000faf80000faf80000555555555f5f5f5f555555555f5f5f5fffffccccffffcccc0000000000000000
  | 0, 7 => 0xffcc0000ffcc0000ffcc0000ffcc0000cc33cc33cc33cc33cc33cc33cc33cc33ffffffffffffffffa0a0a0a0a0a0a0a0ffccaa88ffccaa88ffccaa88ffccaa88aaaa0000aaaa0000aaaa0000aaaa00000000000000000000ffffffffffffffffeecceecceecceecceecceecceecceeccfffffffffffffffffffffffff0f0f0f0
  | 0, 8 => 0xeeee0000eeee0000eeee0000eeee0000ffc8ffc8ffc8ffc8ffc8ffc8ffc8ffc8cccccccccccccccccccc0000cccc0000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c00000000000000000ffccffccffccffccffffffffa0a0a0a0ffffffffa0a0a0a0ffccffccf0c0f0c0ffccffccf0c0f0c0
  | 0, 9 => 0xe0c0e0c0e0c0e0c0e0c0e0c0e0c0e0c0aa88aa88aa88aa88a080a080a080a080eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaffff8888ffff8888f0f08080f0f08080fafafafafafafafafafafafafafafafaffffffffc0c0c0c0ffffffffc0c0c0c0ffffccccffffccccffffccccffffccccffff0000ffff0000cccc0000cccc0000
  | 0, 10 => 0xffffffffffffffff0033003300330033ffff0000ffff0000ffff0000f0f00000ccccccccccccccccccccccccc0c0c0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c055775577557755775577557755775577e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f
  | 0, 11 => 0x5050505050505050505050505050505aa55aa55aa55aa55aa55aa55aa55aa55ffffffff55775577ffffffff55775577aa00aa00aa00aa00aa00aa00a000a000f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5000000000f0f0f0f000000000f0f0f0ffffffffffffffffff0f0f0f0f0f0f0f0
  | 0, 12 => 0xcccccc00cccccc00cccccc00cccccc00eecc0000eecc0000eecc0000eecc0000ffccffccffccffccffccffccf0c0f0c0ffaaffaaffaaffaa0000000000000000fffc0000fffc0000fffc0000fffc0000aaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8cc00cc00cc00cc00cc00cc00cc00cc00ffee0000ffee0000ffee0000ffee0000
  | 0, 13 => 0xeecceecceecceecc0000000000000000f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffffffffffffff5577557755775577ffffffffffffffffc0c0c0c0c0c0c0c055555555555555555555555555555555fffffffffafafafafffffffff0f0f0f077777777777777777777777777777777
  | 0, 14 => 0xfafaaaaaf0f0a0a0fafaaaaaf0f0a0a0ffff8888ffff88880000000000000000f00ff00ff00ff00ff00ff00ff00ff00f00000000000000000f0f0f0f0f0f0f0fee00ee00ee00ee00ee00ee00ee00ee00fffcfffcfffcfffcf0f0f0f0f0f0f0f0ffccffccffccffcc0000000000000000ff00ff00ff00ff00ff00ff00f000f000
  | 0, 15 => 0xffffffccffffffcc0000000000000000ffff8888ffff8888ffff8888ffff8888ffffaaaaffffaaaa0000000000000000ffffffff55555555ffffffff55555555aaaaaaaaaaaaaaaaaaaaaaaa00000000aaaaaa88aaaaaa88aaaaaa88aaaaaa88ffffffffffffffff55555555555555550000000000000000aaaaaaaaaaaaaaaa
  | 1, 0 => 0xaa880000aa880000aa880000aa880000a080a080a080a080a080a080a080a080f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0ffffffffffffffffa080a080a080a080a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0fffff0f0fffff0f0fffff0f0fffff0f0aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0eccceccceccceccceccceccceccceccc
  | 1, 1 => 0xffffa080ffffa080ffffa080ffffa080ff00ff00f000f000ff00ff00f000f000fffffffff0c0f0c0fffffffff0c0f0c0faf8faf8faf8faf80000000000000000ffeeffeeffeeffee0000000000000000ffffffffffffffffaaaaaaaaa0a0a0a0cccc3333cccc3333cccc3333cccc3333ffffaa88ffffaa88ffffaa88ffffaa88
  | 1, 2 => 0x5555555555555555555555555f5f5f5f0f0f0f0f0f0f0f0f0000000000000000ececececececececececececececececffff0033ffff0033ffff0033ffff003311331133113311331133113311331133a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a80000000000000000aa88aa88aa88aa880f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
  | 1, 3 => 0xffffa0a0ffffa0a0ffffa0a0ffffa0a0fffffffffffffffff0f00000f0f00000f0f0a080f0f0a080f0f0a080f0f0a080fffffffffffffffff0c0f0c0f0c0f0c0ff00aa00ff00aa00ff00aa00ff00aa00eeeeeeeeeeeeeeee0000000000000000fafaaaaafafaaaaafafaaaaafafaaaaafff00000fff00000fff00000fff00000
  | 1, 4 => 0xffffaa88ffffaa88000000000000000037373737373737373737373737373737c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3fffffffff000f000fffffffff000f000f0f0f0f0fffffffff0f0f0f0f0f0f0f0ff88ff88ff88ff880000000000000000fffffffffcfcfcfcfffffffffcfcfcfc0000ffcc0000ffcc0000ffcc0000ffcc
  | 1, 5 => 0xf0f0f0f0f0f0f0f0fafafafafafafafa9999999999999999999999999999999966666666666666666666666666666666fffcfffcfffcfffc0000000000000000fffffffff0f00000fffffffff0f00000fffffffffafafafa0000000000000000ffff0000ffff0000ffcc0000ffcc0000eaeaeaeae0e0e0e0eaeaeaeae0e0e0e0
  | 1, 6 => 0x33ffff0033ffff0033ffff0033ffffffffffff00330033ffffffff00330033ff0000ffff0000ffff0000ffff0000ffffccffccffccffccf0c0f0c0f0c0f0c0fffffcfcfffffcfcf0f0f0f0f0f0f0f0ffffffffa080a080ffffffffa080a080f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0eeeecccceeeecccceeeecccceeeecccc
  | 1, 7 => 0xffffffffffffccccfffffffff0f0c0c0aaaa5555aaaa5555aaaa5555aaaa5555fffffffffffffffff000f000f000f000faf00000faf00000faf00000faf00000eecccccceecccccceecccccceeccccccffffffffccccccccffffffffc0c0c0c0f3f30000f3f30000f3f30000f3f30000ffffaaaaffffaaaaffffaaaaffffaaaa
  | 1, 8 => 0xff55ff55ff55ff55ff55ff55ff55ff55ff00ff00ff00ff00aa00aa00aa00aa00eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee000000000a0a0a0a000000000a0a0a0affc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffffffffffffffff550055005500550055ff55ff55ff55ff55ff55ff55ff55fffffffffffffffffff5f5f5f5f5f5f5f5
  | 1, 9 => 0xffccff00ffccff00ffccff00ffccff0033003300330033003300330033003300cceecceecceecceecceecceecceecceefff0fff0fff0fff0fff0fff0fff0fff0f000f000f000f000f000f000f000f000dddddddddddddddddddddddddddddddd44444444444444444444444444444444ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8
  | 1, 10 => 0xffffffffffffffffccccccccccccccccaaaaaaaaaaaaaaaaaa88aa88aa88aa88ffffff00ffffff00ffffff00ffffff00ffffffffffffffff00f000f000f000f0f0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5ff44ff44ff44ff44ff44ff44ff44ff4455445544554455445544554455445544ffccffccffccffccaa88aa88aa88aa88
  | 1, 11 => 0xffffffff00000000ffffffff55555555f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3bbbbbbbbbbbbbbbb0000000000000000cccccccccccccccccccc8888cccc8888ffccff88ffccff88ffccff88ffccff88bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb2222222222222222222222222222222200ff00ff00ff00ff00aa00aa00aa00aa
  | 1, 12 => 0xffffffff44444444ffffffff44444444ccffccffccffccffccffccffccffccff00330033003300330033003300330033ffeeffeeffeeffeeffeeffeeffeeffeeffcceeccffcceeccffcceeccffcceeccffffffffffffffff3030303030303030ff88ff88ff88ff88ff88ff88ff88ff88ffff0505ffff0505ffff0505ffff0505
  | 1, 13 => 0x5f5f5f5f000000005f5f5f5faabbaabbaabbaabbaabbaabbaabbaabb00007777000077770000777700007777ff000000ff000000ff000000ff000000ccccccccccccccccc8c8c8c8c8c8c8c800aa00aa00aa00aa00aa00aa00aa00aafaf0faf0faf0faf0faf0faf0faf0faf0bb00bb00bb00bb00bb00bb00bb00bb00
  | 1, 14 => 0xffffffccffffffccffffffccffffffccff00ffccff00ffccff00ffccff00ffccffffffff11111111ffffffff11111111fffffffffffffffffafafafafafafafa11111111111111111111111111111111ffffffffffffffffffffffff55555555ffff5555ffff5555ffff5555ffff555555550000555500005555000055550000
  | 1, 15 => 0xeeeeeeeeeeeeeeeee0e0e0e0e0e0e0e00000555500005555000055550000555530303030303030303030303030303030ffffffffffffffff1111111111111111aa88aa00aa88aa00aa88aa00aa88aa00ffffa8a8ffffa8a8ffffa8a8ffffa8a8ff550000ff550000ff550000ff550000ffaaffaaffaaffaaffaaffaaffaaffaa
  | 2, 0 => 0xffff1111ffff1111ffff1111ffff1111f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1ff0cff0cff0cff0cff0cff0cff0cff0caaaaaaaa80808080aaaaaaaa8080808003030303030303030303030303030303fffffffffff0fff0fffffffffff0fff0ff55ff00ff55ff00ff55ff00ff55ff00
  | 2, 1 => 0xffffffff00f000f0ffffffff00f000f0ffccffccffccffccff88ff88ff88ff8855555555555555555f5f5f5f5f5f5f5fffffffffffffffff4444444444444444ff00ff00ff00ff00ff55ff55ff55ff55ffffaaaaf0f0a0a0ffffaaaaf0f0a0a00000fafa0000fafa0000fafa0000fafa00003333000033330000333300003333
  | 2, 2 => 0x55005500550055005500550055005500ffff3333ffff3333ffff3333ffff333333330000333300003333000033330000ffffffffffffffffccccccccc0c0c0c0cdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcd0000000000000000ffffaaaaffffaaaaff33ff33ff33ff33ff33ff33ff33ff33ffff0c0cffff0c0cffff0c0cffff0c0c
  | 2, 3 => 0xfa00fa00fa00fa00fa00fa00fa00fa00ff00aa00ff00aa00ff00aa00ff00aafffffffff5f5f5f5fffffffff5f5f5f5ff00ff55ff00ff55ff00ff55ff00ff55ff11ff11ff11ff11ff11ff11ff11ff11ffff3030ffff3030ffff3030ffff3030ffddffddffddffddffddffddffddffddffffffffffffffffffffffffc0c0c0c0
  | 2, 4 => 0xffffccccffffccccffff00aaffff00aaffff00aaffff00aaffffffff55005500ffffffff550055000000000000000000ffaaffaaffaaffaa88aa88aa88aa88aa88aa88aa88aa88aaccccccccc8c8c8c8ccccccccc8c8c8c8ffffffff50505050ffffffff50505050ffff0000ffff0000ffff0f0fffff0f0f
  | 2, 5 => 0xffffffffffffffffffffffffa0a0a0a0ffccffccffccffccffc0ffc0ffc0ffc0ffffffffffffffffffccffccffccffccaa80aa80aa80aa80aa80aa80aa80aa80aaaaaaaaaaaaaaaa8888888888888888ffffffffffffffff0505050505050505333322223333222233332222333322220000fff00000fff00000fff00000fff0
  | 2, 6 => 0x3f003f003f003f003f003f003f003f00000000000000000a0a0a0a0a0a0a0a003300ff003300ff003300ff003300ffffccffccffccffcceecceecceecceeccffff0000ffff00005555000055550000fffffffff0f0f0f0aaaaaaaaa0a0a0a0cc88cc88cc88cc88cc88cc88cc88cc88ccccc8c8ccccc8c8ccccc8c8ccccc8c8
  | 2, 7 => 0xffaaffaaffaaffaaf0a0f0a0f0a0f0a0002200220022002200220022002200220000000000000000000000000f0f0f0f33337777333377773333777733337777eeeeeeeee0e0e0e0eeeeeeeee0e0e0e00000ffff0000ffff0000f0f00000f0f0ffff0000ffff0000ffff3333ffff3333ffffffff30303030ffffffff30303030
  | 2, 8 => 0x770077007700770077007700770077000000ff000000ff000000ff000000ffffffffffffffffffff00ff00f000f000ccccccccc0c0c0c0ccccccccc0c0c0c0ffff000fffff000fffff000fffff000f0000eeee0000eeee0000eeee0000eeee32323232323232323232323232323232cccccc88cccccc88cccccc88cccccc88
  | 2, 9 => 0xffffffffffffffffff00ff00ff00ff00ffffffffffffffffaaaaaaaaaaaaaaaaf300f300f300f300f300f300f300f300ffffaaaaffffaaaaf0f0a0a0f0f0a0a0ffffffff00005555ffffffff00005555eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaccccddddccccddddccccddddccccddddff00ff00fa00fa00ff00ff00fa00fa00
  | 2, 10 => 0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e000f000f000f000f000f000f000f000ffffcfffcfffcfffcfffcfffcfffcfffcff00ff00ff00ff003300330033003300ffffffffffffffff0055005500550055000000003f3f3f3f000000003f3f3f3fffffffffffffffffaa88aa88aa88aa88ffffffff05050505ffffffff05050505
  | 2, 11 => 0xffffffffffffffff5050505050505050f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f550505050505050505050505050505050ffffffffffffffff0000555500005555ff00ff00ff00ff00fa00fa00fa00fa000000000000000000fafafafafafafafa0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c000000000f0f0f0f0000000000000000
  | 2, 12 => 0xffffffff55550000ffffffff55550000ff50ff50ff50ff50ff50ff50ff50ff50feccfeccfeccfeccfeccfeccfeccfeccfffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffffff0fff0fff0fff0ff00ff00ff00ff00f000f000f000f000ffffffffffffffff5555000055550000aaaaaaaaaaaaaaaa8080808080808080
  | 2, 13 => 0xffffffffffffffffffff0000ffff00000000ffff0000ffff0000cccc0000ccccffffccccffffccccf0f0c0c0f0f0c0c0ffff0000ffff0000ffffaaaaffffaaaaffffffff00550055ffffffff00550055ffaaffaaf0a0f0a0ffaaffaaf0a0f0a000ee00ee00ee00ee00ee00ee00ee00ee00000000000000003f3f3f3f3f3f3f3f
  | 2, 14 => 0xff003300ff003300ff003300ff003300ffccffccffccffccffccff00ffccff00aaaaaaaaaaaaaaaaa0a00000a0a000000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0affffffffffffffff00003333000033330000000000000000eeeeeeeeeeeeeeee0055005500550055005500550055005500000000000000000f0fffff0f0fffff
  | 2, 15 => 0xfcccfcccfcccfcccfcccfcccfcccfcccffaaaaaaffaaaaaaffaaaaaaffaaaaaaffffaa00ffffaa00ffffaa00ffffaa00ff05ff05ff05ff05ff05ff05ff05ff0500000000000000005f5f5f5f5f5f5f5fffccffccffc0ffc0ffccffccffc0ffc0fffffffffafafafafffffffffafafafa22002200220022002200220022002200
  | 3, 0 => 0xffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeeeaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0faaafaaafaaafaaafaaafaaafaaafaaa00000000000000005555555555555555ffffffffffffffff333333333333333300000000000000000000ffff0000ffff0000aaaa0000aaaa0000aaaa0000aaaa
  | 3, 1 => 0xff000000ff000000ff000000ff0000000000000000003333333333333333fefefefefefefefefefefefefefefefeaaaaaaaaaaaaaaaaaaaa0000aaaa0000aaaaaa00aaaaaa00aaaaaa00aaaaaa000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0affccccccffccccccffccccccffccccccffffffaaffffffaaffffffaaffffffaa
  | 3, 2 => 0xcc00cc00cc00cc00cc00cc00cc00ccffffffffffffffffffffccccffffcccc0000cccc0000cccc0000cccc0000ccccfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ffffffffffffffffffaaffaaffaaffaaffffffffffffffffcccc0000cccc0000fcfcccccfcfcccccfcfcccccfcfcccccfffffcfcfffffcfcfffffcfcfffffcfc
  | 3, 3 => 0xffffeeeeffffeeeeffffeeeeffffeeeeffffcc00ffffcc00ffffcc00ffffcc0000ff000000ff000000ff000000ff0000ffffffffffffffff8888888888888888fffffff0fffffff0fffffff0fffffff0fffffffffffffffffffff0f0fffff0f0eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaafffffafafffffafafffffafafffffafa
  | 3, 4 => 0xffffffffffffffffffffff00ffffff00fff0ff00fff0ff00fff0ff00fff0ff00ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0fffafffafffafffafffafffafffafffa0f000f000f000f000f000f000f000f00ffaaff00ffaaff00ffaaff00ffaaff0000f000f000f000f000f000f000f000f0cccccccccccccccc8888888888888888
  | 3, 5 => 0xffffffffffffffffaaaa0000aaaa0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6008020b4050241007403014020440180802004
  | 5, 0, 0 => 0x30501c0108a8181c010888140c0c070443ea0606078221d50300c120100281818010887140c090081036a060d004081750781832180ba81818010b04540c0e008442aa0a0a0241013503030240108a84018090080141e06070040ea0d0600802005
  | 5, 0, 1 => 0x7818181e0028bc122e1681d40c2c008442ea0f03024022b503030540108a8301c01088a541e0c1400400a0606024020b505030122109a8184e1e0885d4180e1300422a0f030942a1750608c021112283c18230080141406048040ea220602442135
  | 5, 0, 2 => 0x307822150ba83c0c1e0385d470030100426a0a060dc021350608c02110ea818180e0084546c0c0100426a0f0301402075178246a340ba83c0c0c1980141e320081c2ea100603802115030303c11122818180e008c545e090401c60a0f118040e175
  | 5, 0, 3 => 0xc1187822175
  | 6, 0, 0 => 0x1782402480385d85e092385430176078188c1e0985d81e0606078261761781812450385d85e06049100e1760781802430385d85e0621024020762081812010385d8803f048042617617818123e0985d85e06048040e3d6178f012011d85d80c09008442a2461d0bc0c090387d85e06048e430176
  | 6, 0, 1 => 0x17850122e1684d8200c258042217617818a4150c05d81e0606024001f60788c02131005d8140606004265161781802072805d85e06278040e1761781812010393981e0c1184c3e1760781812010385d80c0c268042217617830124c0084d80c0c25804621762501812010385d85e49048200e176
  | 6, 0, 2 => 0x1d03c18230084d80c0900844402460303096580084585e06048040e5760303012110f89181e060603802136178fca8010385d81e5606024aa1360781828090080181e060612c02006178501208098c18820606038021360785046010985d81e060480400206050301201098a585e062a004a6176
  | 6, 0, 3 => 0x7818182a008018ba06048040e17617818b0090081d81e0604804005c61795002071485d80c14048042224617818b6010385d8144906024101360303096010889181e06010040e1761781818012d05d85e09108ec2a1761781812530f85d80c0c0f04cb21760783046010987585e58048b802076
  | 6, 0, 4 => 0x7818ca090084d85e06048040e646178fc12070f85d80c0c04804001161798c12010385d85e062a004c417617818a8610385d8700f03024020761798012010385d81e060f04c2a1760608c02130885d85e06048040e2460303002112f85d80c090081cb21761781812012f05d8700f030303c136
  | 6, 0, 5 => 0x1781812013581d85e090387c521761d0bc0c090094d81e0606078d41760503012020084d8d2060602402116178248e010385d85e06048942a176178245c010385d85e06048e4d01761781812670385d85e091c99830176178180e1f2885d85e06048840e17607830461e0985d85e0604804a61b6
  | 6, 0, 6 => 0x31001201099c581e06070042615607818e0090080185e09330543017617818b0091681d85e06290040e1760781818120084d85e09040d02a1761781812390c1bd85e3f048040e1b617818dc010385d85e063690c0e1761781812010385d81e062a0040e176030301c010996585e0604804d8536
  | 6, 0, 7 => 0x781812070f85d80c0c3b80426176178301221099d981e060f04c40176178181201038c18742f030040e51617818ea010985d85e06048040e7461782402071486d85e09239cc301761d0bc7e090081d80c0c04804221d60781818010b04d85e0639024020761781802072886d81e030100426176
  | 6, 0, 8 => 0x17818b0540081d85e0604a000e176178181201039fd85e06048b40e1760781896010385d85e7e048e430176178181201039f58f80606024027b6178fc12013d05d81e060a07826176178181201039e581e0606038026a617818e6520c05d85e0604804f0076078181801098718742f048040e296
  | 6, 0, 9 => 0x78301201000a585e06428040e1761d03c0c0c0f04d85e062a0040e71617818120103a1181e060603802116178184e1e4185d81e06048040e1b617818a8010389185e82010040e1760781818010014580c4b008442a1760781834010385d81e060612c028161d0bc0c091c861870060612c02116
  | 6, 0, 10 => 0x30303c130885d85e23048040e1764681812010385d85e06048040e8c617818120103a2d80c0c2580514116078300401098c185e0c04a24261761d03c0c090081d81e06070042620617a2012014385d81e2313804261761781834014305d8184b118042217607818180e0987d81e0606078261d6
  | 6, 0, 11 => 0x1781812184985d85e060481c3e7161781802532885d85e060481c3e2460302402110385d8180900844522461781812394905d80c0c070240211617818120103a4585e060081d2017617a3c12010385d85e062c0240e1f6178fc12012985d80c0c470240200607818280e0084d80c0c00844a2246
  | 6, 0, 12 => 0x1781858014185d81a3806008021360303096110f85d85e06048040e9a617a0818120084d81e064c8042a176178301221098c185e98048040e17607818180900a5d85e060081ca29661782402531485d85e0604a540e1761781886154905d80c0c048042281617a5012010385d85e09330040e176
  | 6, 0, 13 => 0x17818129e0081d85e010394452176178193a010385d8701006024021360305096010885d80c0c070042611617818129c0081d85e9b04884761761781812070f85d8447e06024021360781832010985d80c4b0084440176178fc02072885d85e06048040e6f60781818092a80185e32048040e176
  | 6, 0, 14 => 0x178186e010385d8200c04804268a60781818a30084d85e06048040ea261d018184b008459420606024020061782402075005d85e9f048040e1760803012010889185e061c860a2176050181809009a986c0606024021360781812012985d8f806048040e176178fc12610385d80c0c0480462246
  | 6, 0, 15 => 0x17aa412010385d80c0c540042617617818120103a9d85e060282402076078fc12010385d8742f0302402076078301c260084d81e060604d4c1761c01806090084d85e091c860521760795818090080185e0606294261765201812010385d85e7e048040e1760783046010989180c0c25804221d6
  | 6, 1, 0 => 0x17a7c180e0084d85e06060255a176078184e1e0985d80c0c25878221760782402071485d81e060600486006208181809008018140606024261f617818120103ab195606048040e1760781802072885d81e0c0f04c5217646818a8010385d80c0c0480422aa61781812010387585e06048040e6c6
  | 6, 1, 1 => 0x781886150c05d8140c04804101360303002430889185e0604804a67160310012010385d85e061c93c301761781812012989181e06048e4301760681818090080185e06048780e1762e81812012985d81e06060240200617818b0090094d814060a0240213607818e0092a84d85e06060255c176
  | 6, 1, 2 => 0x178189e150c05d85e062c0040e5161781812b00385d85e3f048040e2461781812350c05d85e49048d4261760303132010885d81e06060a802136178fcb0090081d81e0c07004262961781938540081d85e062a01c3e17607818184d0c05d81e06062bc02136179f812390985d80c0c5180426596
  | 6, 1, 3 => 0x781818020080185e090081c5224617818120103a5980006060380211517818a8010386d85e0607024020760781858010985d96406048040e176178180207289c585e58048040e2961781802072889185e0604804a61761781962010385d80c090081c081761781812391a05d85e3f048040e716
  | 6, 1, 4 => 0x1782402075b85d96c06048040e1761781812190c05d85e06048e4302460788c02130a85d8742f03150020761c03c18230084d85e062c024721860303012010016585e06048040e81617ad412010985d85e0604ad002076178240207149c585e060f055061761783166020084d818230084cb2176
  | 6, 1, 5 => 0x78181201038919740c048b802136178306e01098c185e060481c3e1b60312c4e010885d81e062c024020761782402071485d81e0c5c84c3e17607818181e0989181e0606094261760303004010889181e0604804001561781802072885d81e06061603c1360612c02111485d814b80602402136
  | 6, 1, 6 => 0x5f81818090084d85e0c048057c17620818181e0985d85e0604af40207607af002130a85d85e0604aec0e176078181201039c581e0c11804d4176
  | 7, 0, 0 => 0x178181821099442ee2f4f83012013505dc5e0613960120109b8e85e0c118240213703030120109b102ee38078301201098a5c5e0661824026a0bb8bc0c0c04804d4c27178180213609442ee2f0302402340a85dc5e980a02402130bb8bc0c0c04ad002137178301201098a4e2e2f0303180090084dc1e060612c3c130bb8005e06048e430176
  | 7, 0, 1 => 0x1781812cd0084c2ee2f0333196130f85dc5e060615002070bb8bcfc0c04804d4177178181809653242ee2f0302404010385dc5e0c0480426293238bc0c0c04b2026177178181837009a82ee0f0480426151485dc5e060a02402134d38bc0cc704804267971783046090084c3ae2f03030120109a05c5e060484d8c1f0bb83c0c0c04b1430177
  | 7, 0, 2 => 0x17830261f288a42eeb60303012010985dc5e0669024026a0bb8bc0c1404805a2177178507e01099442ee2f5c26c12011d85dc5e0c0488426290bb8e80c0c048042611717818120109a4c2ee2f0302402136805dc000f030303c130bb0bc0ccf048042624717818b0090084d9ce2f0480426c11485dd480606024026a0bb8e85e060615002137
  | 7, 0, 3 => 0x1781812013c9a840e2f03050b0090081dc5e010994440290bb8bdaa06048040e1770003c0c090081c2ec7c0303012130f85dc5e060a025380109b8bc0c090084c40d4717818121e098542ee4103030120109891c700606238120109b8bc0c0c69804261771781828090987c2ee2f03030120135075c5e06060253c130fb8bc0c0c049e4d41f7
  | 7, 0, 4 => 0x178198e09009a848e2f0303012da6c85dc5e060480426d80bb8bc0c0c2184d241771781828090081c48e2f03025ae010385dc5e0604b2c02070bb9f00c090084c401771d0bd300c0480426e2f0305012016b05dd560606024026a0bb83c0c0c009a8a217717818b0090085430e2f0331cb009009a9c5e0604a78021310383c0c0c0090c26247
  | 7, 0, 5 => 0x178507e093084c2ee2f0303012dc0985dc5e0c118243c130bb83c1809009a8521771781828090081ce2e2f0336c12210985dcf8060602402793538bd3e0c0484c3e1772501818090084c48e2f03050129e0084dc1e060182402130bb8bc0c1404804f26a71781812010a86048e2f24830120809891c5e0661824261f0bb8bc28010994452177
  | 7, 0, 6 => 0x17819c209009a82ee2f7003012010985ddbe060602402130bb83c0c0c6f04c3e177178181239008602ee0f030301201099c5d480606024261f0bb8bd3e090084c40177179f818090987c2ee2f03024e6013505dc5e0606024261f6eb8bc0c09009840e1773e01828090084c2ee2f0304c3ece2885dc5e06060dc261f0bb83c0c0c4c80426177
  | 7, 0, 7 => 0x17a7c28090084c2ee2f0303012130f875c5e066d82402130bb8bc0c0c04878d417717819c8090081c2ee0f03030120109991c5e060a02402130db8bc0ce3048042617717824261f670a42ee2f030242a6a0f85dc5e06060240e1f0bb8bc0c0c0084ca2747179f81201098802ee2f03050c2132885dc5e0606024261f7138bc0c370084c40177
  | 7, 0, 8 => 0x178501261098a42ee2f0310818090084dc700f03030125509bb9c0c0c04804d417717819cc01099442ee0f03030021e0985dc5e060a0dc02130bb83c0c0c04884261771781812540081c2ee2f0302402071005dc5e062c004261528b8bc0c540084dca1771781818010994460e0f0302402136085dc5e060612c02831238bc28090084d40177
  | 7, 0, 9 => 0x17818185804bac26e2f0303002832f85dc5e060084c2a511238bc0c0c0084cf0517178181201353942ee2f03030b00962861c742f06004265114b8001e06060380213617818021328ba82ee0f033a402130a85dd560606024261f0bba900c1404804261770781818130f9442ee2f3f05012010985dc5e0c04804267414b8bc0c097404c3e177
  | 7, 0, 10 => 0x1781828090084c3ae0f06024261f1485dc5e145482402130bb8bc12e60084c521771d1f00c0c0480426e7c0302402153505dd56060480426200bb8bd28090084dca177078507e090084c2ee2f0602402137685dc1e060084ca2200bb8bc0c0c048480213717831d8091084c2ee2f0303002133c945c5e5804804261514b8bc18090084c52307
  | 7, 0, 11 => 0x791f00c0c0480426e0f0480426201485dc5e0c04804267914b8bde20c04805e01771781812730987c2ee8d03050a8010985dc5e0606024021609b8bc12010985452247178187201099442ee2f0602402133c0a5c0c0c0480426ef0bb8bc0c1404805dc17717818180109944fae2f03038120109855c5e090084dd4290bb8bc0c0c04b1430247
  | 7, 0, 12 => 0x17be818090084c2ee2f63be412013505dc002f03160120103b0bc0cf8048543e17717bdc7e090084c2ee2f03050120109ab1c5ef60480426290bb8e85e9f06024021377a81818090084c2ee2f03031e80900a05c5e060602430f30bb8bc0ce10484c3e1771d0bc0cc30480426e2f0303012010386dd56060a02402130bb83c0c140084ca2177
  | 7, 0, 13 => 0x1783012011dbf82ee2f03031bc137e85dc002f0302402071230bc0c142a004d4177178fc1201098542ee2f03030120109bf1c742f3f030120109b83c28090084c52177178181858009a8a2e3a1781818370084dc5e820302402070bb83c184b0084c5217717818120109bec2ee2f048e402131485dc5e0604804261540b8bc18090084c527d7
  | 7, 0, 14 => 0x508e00c0c0480426e2f03030120109871c5e0606025fe0109b8bc0c090081d0c1771783012c5238602ee2f0315002130385dc5e0c2c024026a14b8bc0c090987dca1771d0bc0c0900854d4e3a1781818090081dc002f03024020738b0bc0c0c009a8a22470781812130fb382ee0606160120109965c1e060600802131238bc0c090f04c40177
  | 7, 0, 15 => 0x1d03c0c0c0084ca2e2f0303086138105dc5e06048040e6a0bb8bc1809009a8522471792418090404c60f010323812010985dc5e0606024026a4b383c0c0c04804267470781828093084c2ee2f03050121e0985dc5e0606038120135381818090084cb22471781a0009009a82ee2f0331c12130f85dc1e062589c02130bb8bc0c9b04804d4177
  | 7, 1, 0 => 0x17818b0090084d82e2f030320a010985dc5e060602402813538bc0ce10480426a270305080090084c2ee0f03025cc010985dc00060612c02110bb0bc0c4b048040e1771781a08090084c2ee0f03160120109855c1e060602402131838bc0c0c04bac261771781818c004804d4e380795818090084dc74ab03030120109b81818090084e06177
  | 7, 1, 1 => 0x178181809009e82ee7c0331c12010985dc1e060602402133cb8bc0c093507c40177178fc1809009a82ee2f03030b0130f945c5e7e7082402130bb83c0c090084c2a2470781819060084c2ee0f030301201099e1c5e0606160122109b8e81e0c04804262971781818c5290602ee0f0302402137505dc5e066382402793538bc0c0c0480426577
  | 7, 1, 2 => 0x1781818130f94448e0f0302472010985dc5e141f960120109b83c0c0c04804267d717818b0010994440e060600426112885dc742f03384120109b8bc0ce1048040e177000bc0c090081c2ec2f03030122109891c5e060a270a80109b8bd040606038021371781828540987c2ee060600486132c85dc5e060d02402070bb8bc0c0c2582402817
  | 7, 1, 3 => 0x178507e090084c48e2f0602410138405dc5e06060243c130eb8bc0c0109944402471783012470084c48e2f8383012010985dc5e064d824261f0bb8bc0c3927804261773e01818093507c2ee380781818012184dc742f03030121e09b8bc0c090084c2a3d71781828093507c2ee2f0616012130f8a5c5e060616c02130bb8e85e060484c2a1f7
  | 7, 1, 4 => 0x1788c4e090084c2ee2f0a0fc1201099c5cf80604804d4200bbc280c0c04804261771781812130387c2ee2f0602402138485dc5e0c0484c3e2912383c0c012184c2a17717819f0090081c2ee2f0303012130fa59c5e060a160021328b8bcb0090084c40297060240213088a42ee2f0305012b00985dc82060480426150bb8bc0c0c07024261f7
  | 7, 1, 5 => 0x1d0bc0cc70480426e2f0302402ee7285dc5e0c0480802131838bc2858048042629717818180909a043ee2f03030021328a69c5e060a00426511238bc12010988052247178181c090084c40e2f03030da4309891c742f03024021372b8bc0c090081dca17707818184d0084c2ee2f0305162010985dc1e060616012013538bc0d0b0480426177
  | 7, 1, 6 => 0x17818120109a0440e2f0316012130fb39c5e060a038120109b8bc0d0e0480426177178fc18090987c2ee2f03030a40109891c5e0606024021386b9f00c1404804d417717818280109944e2e0d1c01818090084dc94060480426150bb8bc0c090405430177078181809009a848e2f03030120109c31c5e490482026150bb8bc12012404c2a177
  | 7, 1, 7 => 0x1781828095a00426e2f0a0240213149c5c5e3f0480426200bb8e85e0606024d41f717ae01809008d02ee2f0313c02130a85dc5f100600426510bbc3c0c090084c40177178301201098a534e2f0333c12013505dc5e1404804262912383c0c0c2184c301771781818095e804d4e2f0309c12013505dc5e060a02402134b38bc0c091a80426177
  | 7, 1, 8 => 0x1781896010aa0c2ee2f248306e010985dc820606024026a0bb8e85e0604804d42071781818098984c2ee2f5c03012011d891c5e060a024021340b8bc0c09009a99c1771781828580498426e2f0300426c62885dc5e060484c3ece1238bc0c3c048042617717c480c0c0480426e2f0303012011e9a9c5e068882426ce0bb8bc0c0c0488426177
  | 7, 1, 9 => 0x1781818013c9a8a2e2f0a02402135b85dd6c060a02402130bb8bc0c580480426ea70781818090084448e0f03030b0090987dc5e090084d8c290bb8bc0c0c04804a617717a0818091084c2ee2f0316012e60084dc1e0606024031409b8e85e060a150021371781828540081c2ee2f0326c6e010985dc1e0606004866a0bb8bc0c090084c0e1b7
  | 7, 1, 10 => 0x3e0181801099442ee2f0346412010985de304a03030120109b83c0c5804804262071781812010ab242ee2f0326412010a85dc940606024026a0bb8bc920c04820d4177178188c090084c2ee2f0602402483505dc1e060602402134538e8f80606024026a7178198e0900c5c2ee3a178182809009a9c5f160602427150bb8bc0c0c8316002137
  | 7, 1, 11 => 0x7818184b2c00426e2f0303012bd0987dc5e0613824261f0bb8bc0c58048e402137791f00c0c04804d4e2f031b412010385dc5e0c04804f26a14b8bc0c097304dca1771781a36090084c2ee2f0302402153405dc5f1a06024261f0bb8bc0c0962854301771d0bc0c090084c0ee2f03024021375091c5eb806024423b0bb83c0c0c0484c3e247
  | 7, 1, 12 => 0x17818120109c7c2ee2f0302402138f05dc5e060607826830bb8bc1809170042674707818184b0084c48e2f0302432010985dc5e06048e402131238bc0c0c0484c7a1f78e81818090084c2ee7c0602402131485dc0c0c0100426590bb83c0c142c02402137030301201098c42ee2f0347012010985dc5e0667824261f0bb83c0c090084c40247
  | 7, 1, 13 => 0x781828090084ce2e2f2c0245c0109855c5e060480427230bb83c0c0c04c88261771c03c0c0c0100426e2f0302402131e881c1e060610c261f0bbc840c0c04804d4177179f81801099442ee0f03030120109a69c5f2006160120109b9040c0c0484c3e1770781828090084c48e3a1781812130f881c742f1f830120109b8bc7e0c048040e177
  | 7, 1, 14 => 0x17c9c0c0c0480426e0f0300486131005dc5e0600854d4510bb8bc0c090081d0617717a0818020084c48e2f0303002072885dc1e0606004265f0bb83c0c020084c2a17717c9818090084c2ef250303012013505dc82060480426200bb8bc0c0c04804267471781828095e80426e100602402130885dc5e06049cc02180bb8bc0d240602402137
  | 7, 1, 15 => 0x1781812010acac2ee060480426152c85dc5e060602402139538bc0c0c0484e5217720818184b0084c2ee2f0602402139405dc940606024261f0bb8bc0c0c04884267d71781828090084c7ae2f03030021328875c5e0604854301f0bb8bc18092404c3e177178198e093507c2ee3803030120109965c742f0305012130fb8bc0c140481c3e177
  | 7, 2, 0 => 0x1781828092284c2ee2f06024021314875c5e060a02488130bb8bc0c0900b682a177250181201098802ee2f0302402139605dc1e060a00486130bb8bc0c142102402137178240215350a42ee2f0602402071485dc5e490482026200bb8bc12012404c401770781818090084c00e2f0302402137505dc82060a02402130bb83c0c090084d8c177
  | 7, 2, 1 => 0x979040c0c0480426e2f0303096830f85dc94060a02402130bb8bc0c091c804261773e0198e09009a82ee2f034b8b0090084dc1e060602402793538bc921404820261771785012012404c2ee2f033d812010985dc002f0315002070bb0e01e06048042615717818186d0700426e2f030301201099e5c5e06060258a680bb8bc0d2d048040e177
  | 7, 2, 2 => 0x3030120109cc82ee0f0303012010005dc5e060488426150bb8bc0ce10084ca21771781812011d81c2ee2f0312c02831005dc5e060a02662130bb83c0c0c01004d41771781818091c8602ee2f0608c120109891c5e060602402620bb8e85e06678240213717818e601099442ee2f06160122e009a9c5e060602660130bb8bc0c0c04b14309a7
  | 7, 2, 3 => 0x17818da091c84c2ee3a2081818090084dc5e0c070244c0109b8bc7e090084dca17717818180909a982ee2f030303c132885dc5e093980426290bb8bc0c0c2a0042624717c8018090084c2ee2f0304c2a1f2885dc5e0c04804267999b8bc0cf800854a2177178182801099402ee690781818090084dc0c0c2c024021308b8bc0c14048040e1b7
  | 7, 2, 4 => 0x1781812010401c2ee2f3f02402150c05dc5e060480427350bbad80c090084dca17717818284b00a0c2ee2f7082402131485dc5f260480426ea0bb8bc0c0c2a004267170303012010984448e2f0491c02130a85dc740f03030024309b8bc0c0c0700426837178245c01098542ee0606024026a2c85dc5e0606025ae2d09b8bc0c099a00426177
  | 7, 2, 5 => 0x1c03c0c0c04804d4e2f031b486130a85dc5e06048040e510bb8e85e060a02402077178181809009a8e2e2f030258a181005dc1e7e0602402130bbce00c0c0484c3e17717830121e098a42ee2f0300426517285dc5e0604804d6130ab8bc0c090084e6e17717ae01809008ecfae2f0484c2a1f1485dc5e060602402139b38bdf0090085452177
  | 7, 2, 6 => 0x17818a401098542ee2f060248e130c05dc5e090084dca290bb8bc0c0c04804d464717a6018090084c48e2f06160120109ce9c1e06048042a6a0bb83c0c0c048040e1771781812010994c2ee2f0331c02132885dc744a03030120109b8bc0c0c04804d50c71d0bc0c090085430e3a1792418090404dc5f390602402130bb8e85e0663824026a7
  | 7, 2, 7 => 0x1781a5c090084c2ee2f0a0fca8010985dc5e06061a83e510bb8bc0c0c0484e781770781818020987c2ee2f6382402131485dc5e06138243c130bb8bc0c0c04884d4177000bc0c090387c2ec060600486130885dc5e0c2c0245c130fb8bc0c090081c3017703030133b0084c2ee2f0302402c13505dc5e060a0258a180bb83c0c0c04804261d7
  | 7, 2, 8 => 0x17818184b00a0c3ae2f0305012013d05dc5e060498426e50bb8bc283f04804d41770303012130f9642ee2f03004d4511005dc5eb80480476150bb8bc0c0c0084d20177178301247009a82ee0f0300802131005dc742f03030960141b8bc180917004d417717818b0090084d8ce2f0305012010995dc5e58048b802131038be400c0480426747
  | 7, 2, 9 => 0x1d0bc0c0109854a2e2f1f82402130385dc5e7e060258a180bb8bc0c09628040e177030240213101642ee2f03030da433505dc5e060602427410bb8bc0c0c04d00261771781818099f80426e2f0302402130a9d1c5e0606024026b3538bc2858048b80213717818120109cf82ee2f03030a4130c05dc5e0c049a83e290bb83c0c0c04804273d7
  | 7, 2, 10 => 0x17818180e0084ca2e3a17818180962861c5e0c0480427420bb83c0ce1048042617717850a801098a42ee2f0326c02132885dc5e940602402130bb9f00c0c009a8a21771781a3209009a82ee380781818090987dc5e060a16c02130bb8bc0c14009a8a217717824026a100a42ee2f0303012130f9c5c1e060a00802130bb83c0c093980426177
  | 7, 2, 11 => 0x178181809268602ee2f030315e090084dc002f0302402070db0e85e090084c2a2971781818090987cc8e060a02402132c85dc5e060084c0e510bb8e01e060480426207178300213288a448e2f03030a4013505dc1e060484c2a1f0bb8bc180923804269a71781812430a8602ee0f033e012010a85dcf80606160120109b818184b0084cb2177
  | 7, 2, 12 => 0x178301c090084c52e2f06024026a9985de3a0606024026a0bb9f00c0c0480426247508181809a204c2ee2f4d82402131485dc5e06048042a920bb8bc0c090084c2a7975d01818580480426e2fa183012010985dcf80c04804d4290bb8bdf20c04804d41771781812136087c2ee2f0a024026a1485dc5e060480426780ab83c0c0c0487826177
  | 7, 2, 13 => 0x178181221098802ee2f3185012010985dc5ed576024026a0bb83c0c090084dca1771781828543084c2ee0f0352012010985dc700f03050120109b8bc12010981c5217717818120109d1c2ee2f760240213a305dc5e06049a83ece0bb8bc18090084e7417717818180109a04a2e0f030328a090084dc700f03030960109b8bcc0140480426177
  | 7, 2, 14 => 0xe85e06048040ec2f03030961e4185dc5e06048040e1f0bb8bc0c0c29004269a7a581818090084c2ee2f0a0fc12130f85dc5e060602694180bb8bc0c0c04805a21771c03c0c0c0480400e2f0304c3e511005dc5e060602692130bb8bc18092384c3e17717ae00c090081c2ee0f0312c02130a85dc5e0c048b8261f0bb8bcfc0c0480426767
  | 7, 2, 15 => 0x178248e01098802ee3a17818180135145c5e0606024d6130fb8bc122e0084c401771d03c0c0c0100426e2f4f830120109891c5e06048e42a180bb8bc18090084d02297178181809009a8e8e2f0305012613505dc5e0606026980109b8bc0c1404804266471781986090084c48e2f8803012010985dc5e7e06160120109b83c0cc70480426177
  | 7, 3, 0 => 0x1781812013584c40e2f0305012670985dc5e06708258a180bb8bc0c0900d380e177179f818090084c48e2f03050261f2885dc5e090987c40290bb83c0c7004804261771781a9a090987c2ee2f4100802130a85dc5e062c02402153538bc0c0c2c02402077178181809009a860e2f030306e0109891c5e0604b14e6180bb8bc0c140488426177
  | 7, 3, 1 => 0xa801818090084c2ee2f03030a4130f85dc5e060602402783538bc280923804261771781a9e090081c2ee3a178301201350a5c5e14048b802130bb8bc0c09009a9d417717818da43098802ee0f0612c46010985dc1e0606024d41f0bb8bc0c091c84c3017717818180900b582ee3a03030120109965c5e0c04884263b0bb8bc0c0973004d4177
  | 7, 3, 2 => 0x1781828090084c2ee0f03050a8010985dc5e062900426200bb8bc0c1404804d61371781818090081ce2e0f03024026a1005dc5e140484c3e290bb8bc0c0900cc42a17703030120109d482ee2f0305012012985dc5e060602402793538bc0c0c048069c817178181201a881c2ee2f030b012010985dc5e06048042a6a1238bc0c0c048040e247
  | 7, 3, 3 => 0x17b55d8090987c2eeab03030120109891c740f0302402130ab83c0c0c25804d41771781aaa540084c2ee2f03024261faa05dc5e7e0602442130bb8bc0c0c04804275370781818010994448e000783046010985d85e06048e4026a0bb8bc0c0c04804d47d71781818371084c2ee2f03050dc010985dc0c0c0100426110bb8bc0c143690c26177
  | 7, 3, 4 => 0x178182858048b426e2f0303012130f9d1c1e0606038120109b8e85e0606024421370003c0c0c0480400c2f0316012730084dc5e060a14802130bb8bc0c0c0084eae177178184e01099442ee0f0326c12010985dd74060602402130bb8bc0ccb0084eac1771782472660084c2ee2f2481812010385dc1e060a024026a0bb8bd700c048ec3e177
  | 7, 3, 5 => 0x1781818090987c60e2f03050e4090084dc5e067c16012010ab8bc0c0cad0240213717a081802009a82ee2f03384b0090084dc5e0c0480426a00bb8e85e060604c3e5170781812010981c2ee0f06024021314891c5e0c04804f26a99b83c0c0c0084eb21771788c1201098542ee0f03030120109d61c5eb80480476200bb8bc0c090084caee57
  | 7, 3, 6 => 0x781818090084d02e0f03031bc010985dc742f0a0fc120109b8bc283f048040e17717818a801098542ee3a17818021328881c5e0606160121e09b8bc0c097304c3e177179f818090084c2ee3a1783012470084dc5e270480426290bb8be4c090084c401771c01818090084c22e2f0300426ce2885dc5e060480426741038bc0c580484c2a1f7
  | 7, 3, 7 => 0x1d0bc0c0c3690c26e2f0302402153505dc5e061f82402070bb8bc0c0c048040e1771781ab6580480426e2f030247201099bdc5e062d80426e50bb8bc0c09098543e24717819a4090084c2ee2f03025b4150f85dc5e060602426780fb8181201098442a1771d0bc18090987c52e2f03024261f7505dc5e067082402131238bd70140480476177
  | 7, 3, 8 => 0x178181201099e040e3a17818280109945c5e060a0040e510bb8e85e090084c4029717818b0090084dcae2f0303012013557dc5e0c5c824261f0bb8bc0c0caf006ba1771781818090084eb8e2f03030121e09891c5e06060244a130bb83c0c0c25804221770781812130f8802ee2f030501201099d1c5e090084d9c290bb8bc0c0c0484cf21f7
  | 7, 3, 9 => 0x17818120109b9448e3a1781818520084dc5e060084c2a514b383c0c0c2584c3e177178198e580480426e2f0302472130f85dc5e060480426791038bc0c1404804263071d03c0c0c04804d4e2f0303012130f9f5c5e880302402070bb8bc0c0c04805dc1771781802150c1442ee2f0499802130a85dc5e06060240213b038bc0cc7009a8a2177
  | 7, 3, 10 => 0x178181809009aac2e2f0331c120109891c5ebc0480426150bb83c0c4b0084c40177178301208098d02ee2f0608c12013505dc5e090085430290bb8bc0c090084dca71717b1c1201350a42ee2f030501201099e1c742f0a024021314b8bc28090081c521770001818090084448c2f060245c011684dc5e980480426150bb83c0c140484c3e177
  | 7, 3, 11 => 0x1781aca090084c2ee2f060240208098c1c5e060a02402133eb8bc0c0c2a004d41771d0bd700c0480476e2f03032c8091684dc0c0c04804268a08b8bd040c0104c3e1771781ac609b100426e2f0338412010a85dc5e0606160126a0fb8e85e060484c3ece7178181201038a42ee7c030301201099e5c5e09239cc02130bb8bc0c140480426797
  | 7, 3, 12 => 0x1781812012181c2ee2f03050b0540084dc700f031c0120109b8bc0ce10480426177178182809009882ee2f0305012610385dc5e060a02402133fbd9c0c0c04804d41771781818093507c48e2f0359812013505dc5e820100426200bb8bc0c5804804d4207030301201089a82ee2f03050122d0985dc1e060a12c02130bb8005e0604804a6176
  | 7, 3, 13 => 0x1d03c0c0c0484c3ee2f030240213b485dcf8060616012013538bc0c142a00426247051240c0c0480426e2f4105004010985dc5e06230243c130bb8bc0c142c024026a7179240c091c84c2ee2f03030121e0985dc5e063994802130bb8bc0c09009a840247078184e090084c2ee060612c12010885dc1e490600802130bb8bc0c0c0480427687
  | 7, 3, 14 => 0x17818120109b942ee062003012010985dc5e0109854a2290bb8bc0c58048042607707818120109b382ef6b0303012010985dc5e060a150021338b8bc0c0c1b804267d717a601809009a82ee2f030318a182885dc5e066382402150bbb9c0c0c04804261771d0bc0c090084dd4e06b503012010985dc5e064d960120109b8bc0c0c009a8a2967
  | 7, 3, 15 => 0x3e0181201098542ee00178fc12010385d85e066382402130bb8bc0c4b1380506177178182809009a8e2e2fb60301201099e1c5e0c11824261f0bb9f00c0c04804d4247178181809009a934e060602402132cd61c740f0302402131038bc0c14428042617717818129e0084c2ae2f0341002132885dc5e060a024026a1238bc0c0900854f26a7
  | 7, 4, 0 => 0x781812010a8602ee0f0331c12013505dc1e060612c02130eb8bede06048040e17717830120109db82ee2f030240213039c5c740f03050120109b83c0c14048040e1771781818540987c2ee2f1182402131005dc5e0606026da0109b8e81e060612c021371781812010981c48e3a1781812390084dc5e06048e402070bb8bc18096286052177
  | 7, 4, 1 => 0x17b1df2090084c2ee8d0305012010985dc5e9f0480426150bb8bc920c0488426177178181809b900426e2f03050120109a2dc5e06048040e870bb8bc0c090086182177178181201631a82ee2f0315002131005dc5e06048042b710bb8bc0d55048040e177000bc0c01039442ec2f0316012130f881c0c0c0484c221f0bb8bc0c0c0480427707
  | 7, 4, 2 => 0x1781998090081c2ee2f3f02402130a85dc1a0f0600802130bb8bc0c142c024261f71781818090084eeae2f030dc02130a85dc5e066632c026a0bb8bc0c090987c40247178fc18090084c48e2f030300213ba05dc5e06060240213b9b818120109844401771781936091084c2ee3a17a0818020084dc5e141182402130bb8bc0c58048040e177
  | 7, 4, 3 => 0x781818092a84c2ee060a02402130885dc5e06060253c013538bc18013514452177030309601098442ee2f4c03012130f85dc1e06063a402130bb83c0c0c0480426aa717818280109a402ee2f03030261f28a59c5e06bb02402130bb8bc0cec048040e177179f818090404c2ee2f1f8301201099c5c002f048040e290bb0bdee06048040e177
  | 7, 4, 4 => 0x17ae018090084c60e0f035e812010985dc5e06048040e530bb8bc0c140484c3e7171c03c0c0c0084ca2e0c0480426292c85dc5e980480426200bb8bc0c0c0084ca2717bc8181809008442ee2f030320c430985dc5e0606024261f4d38bc0c090987ef0177178180213288812ce2f0305012130f891c5e06bb824261f0bb8bc0c090081c2a177
  | 7, 4, 5 => 0x178182801099452ce2f03030021328991c5e06be02402130bbaac0c090084c2a1771781818090084ef6e0f0300426152885dc5e060480426070bb83c200c048042617717830122e0084d02e2f0305012950985dc5e940a02402130bb83c0c0c009aaba177
  | 8, 0, 0 => 0x178301201099a85217817818120109860401781781828090084ca21781781818090084e5617817818180962804269a817818184b0084ca21780781818090084c401781781828090082026178000bc0c0c04804268171781afc0c04804261781781818090084e10178178181809098603e1781781818090084dd4178178181801099a8a217817df40c0c04804261781781812010994440178
  | 8, 0, 1 => 0x1781828090084c301781781aaa0c04804261781783096090084c52178000e85e0606024026a7178181809009a83e178179240c090084c2a17817818197f048042617807818280c048042617817830b009170042617817ae00c0c04804d41781781a220c0484c3e1781781818091c804261788083c0c0c048042617817818180900b6826178000bc0c090987c40177000bc7e0c0480426177
  | 8, 0, 2 => 0x17819f00c0084ca217817818962704804261781781a9e0c04804d417817b540c0c2c024021380003c0c0c2c0240213717bdc0c0c048042617817818180909e083e1781781812c50084c401781781818090084f0217817818180900d38d4178178301201098a70017817818180901004262481781818096284c3e1781781818095800426178000bc0c140484c3e1771d0bc0c0c04804263b8
  | 8, 0, 3 => 0x17818185804804c213817ae00c0c0484c3e178000bc0ccf0480426177179240c0c04804d4178000bc0c0c04af402137000bc0c27048042617717be018090084c52178179f818090084c30178178182809628042617817b540c0c04804262480003c0c0c048042624717818185804b5c021381c03c0c0c04804261781d0bc0c0c04804265181781818090084f061781d0bc0c0c0480410138
  | 8, 0, 4 => 0x178181201a704d8c1780003c0c0c0090c261771781812010985452178001040c0c0480426177000e85e0604804262071781812010987c40178000bc0c090084d9c17717ae00c090084c4017817818185804804267480781818090084cd4178000bc0c0c04804263d71781818090084eac178000e85e0606024261f717818198404804261781d0bc0c0c04804261881781819060480426178
  | 8, 0, 5 => 0xbc0c090085430177000bc920c0482026177000bc180900920261771d0bc0c0c04b1402138000bc0cc704804d4177000e85e060a02402137000bc0c14048040e1771781828090084c3e178178181201a704c40178178181809009ac2617817ae00c14048042617817818185804804262081781a9e0c0484c3e17817c580c0c0484c3e17807818184b0480426178178181809a704c3e178
  | 8, 0, 6 => 0x17818195e04804d4178179240c0c0484c3e17817819c2090084c301780781818090084c2217817df40c090084c2a17817818280900d38261781781b120c048042617817e200c0c048042617817818280c2c0240213817e1c0c0c0480426178178181809c30042617817818180926804261781781818090084f0a178001280c0c048042617717ae018090084c761781781812012184c2a178
  | 8, 0, 7 => 0x17830da090084c521781781812390084c2a178000bc0c0c2580506177178181809009a85217817818280c04804267181781818090084f14178178181809a500426178179240c090084c401781781818092184c3017807819f00c048042617817818280c048042624817ae00c0c1b8042617817818294f048042617817818186d0084ca2178178181809009a9921781781818f42c02402138
  | 8, 0, 8 => 0x17818180900914261781781818090091026178000bc0c0c04b143017717818b0090084c2a17817819c80c048042617817a080c0c04804262481781818090090cd4178000bc0c0109854a21771781818090084ce8178179240c14048042617817dbc0c090084c2a1781d0bc0c0c04804261f81781812c539804261781781818090084f161781781818090084d241781d0bd70060602402138
  | 8, 0, 9 => 0xbc1858048b80213717818180900cc4261781781818f404804261781781818090084cd42481781818090084f181781781818090987c5217817818184b2c0240213817818283f048042617817924180900820261781781818090084db21781781818090084cf21781781818090987e2a17817818185804804266a8000bc120109854521771781998090084c2a178bc83c0c0c0480426178
  | 8, 0, 10 => 0x1781828090084c521780001818090084cb217707818186d048042617817818198d048042617817818185804804d41781781818092184c3e17817819860c04804261781781818096500426178000bc0c0c009a8a21770003c0c0c010042617717818184b0480426248178181201098805217817dbc0c0c04804d4178000005e06048040e1761d0bc9206060240213817818180109946b2178
  | 8, 0, 11 => 0x1781818096d04c3e17817b540c090084c2a1780003c0c090084c2a177178181809628043017817b31300c04804261781781828090090c2617817818120109881d4178000e01e06060240213717818180900854d417817819f00c2c024021381781818ec04804d41781781812012184c40178000bc1809009a85217717819980c04804d41781781818090084cbe1781781812020084c2a178
  | 8, 0, 12 => 0x17818180901004d4178000bc18092380426177000bc180917004261771781818580484c3e17817819f00c04804266481d0bc0c0c048042629817dbc0c090084c401781781818090084e041781781818090084f1c178000bc0c0c0987ca217717818180109860a21781781812d70084c2a178000bc0c0c048842617717dbc0c0c0484c3e178000bc0c090084d8217717819f00c0480426248
  | 8, 0, 13 => 0x1781998090084c401781d0bc0c0c0480486138000bc0c0c3690c2617717dbc0c14048042617817819c20c048042617817ae00c9b0480426178000bc0c0c04804d613717925700c048042617817818b0090084c401781781818ec0484c3e178000bc18090987c5217717819980c0484c3e17817830120109860521781781818090084f00178000bc283f0480426177000bc0c010994440177
  | 8, 0, 14 => 0xbc28090084c5217717bdc0c140480426178178199814048042617817e400c0c0480426178178301201098a71e178000bc0c0c2900426177178182858048042617817b540c0c04804d41780003c0c0c04804d41771781818090084e8c1781781818c50084ca21781781819642c024021381781aaa140480426178000bc0c140084ca2177000bc12010988052177178181809098543e178
  | 8, 0, 15 => 0x1781818090084cf26a81781818090104c3e17807818188e048042617817818180900984d4178000bd700c0480476177000bdaaec0480426177178198e0c04804261781781828090084c2a178000bc0c090987d9c17717818186d2c024021381781818090084dca17817818199104804261781783012c50084c521781781818096b804d41781781828ec048042617817818180965804d4178
  | 8, 1, 0 => 0x17a080c090084c2a1780781818090084c30178000bc0c097300426177000bc0c5804804261571781818090099c261781781812020084c40178000e85e0606004265171781b260c04804261781781818010987ca217817bc40c0c0480426178000bc0c0c0480426747000bc0c14049842617717ae00c0c0084ca2178178181809008842617817818180900e482617817818186d0480426248
  | 8, 1, 1 => 0x17818186d0090c26178000bc0c090084c2a24717818280c2a004261781781828090100426178000bc0c0c04804267871781818090084ee2178000e85e0c048042629717818199404804261781d0bc0ccc06024021381783012010987c52178000bc0c090084dd4177178181801a704ca2178178181809009a84017817b540c0c0484c3e1780003c0c0c0484c3e17717ae018090084c52178
  | 8, 1, 2 => 0x3c0c0c25804261771781812d70084c40178000bc0c091c80426177178301201098a72a178178301201a704c5217817818280c04804d41781781818096b84c3e1781781818090084d062481781818096584c3e178178181964048042617817b540c090084c401781781818094f004261780003c0c090084c40177178181809009e4d4178000bc0c0c04804267971781a9e0c0084ca2178
  | 8, 1, 3 => 0x1781812010987d9c1781781896090084c2a1781781828096b8042617817818280965804261781781818090084f2e17817818180965004d417817e580c0c0480426178179240c0c0084ca2178078181809628042617817818120109854d41781781818090084c0e17817b540c1404804261780003c0c140480426177178181858048045a1381781818093084c3e17817d3c18090084c52178
  | 8, 1, 4 => 0x7ae00c0c048042617817830962304804261781781818090987db21781781818090084c762481781818090084dfc1781781828090098426178000bc0c0c04804d42471781818090987c401781781818090084c681781792418090084c521781d0bc0c0c0480802138178181809cc8042617817a080c0c04804d417817e600c0c0480426178000bd040c0100426177000bc0c0c2c024026a7
  | 8, 1, 5 => 0x17818185804804261881781a5a0c048042617817818184b04804d417807818180900d38261781781818090084ca2248000bc1823048042617717ae018ec04804261781781828092a0042617817819f0090084c2a1781781828090084c40178178181809008202624817819c81404804261781d0bdaa060602402138000e81e0606024021370781818090084c3e17817818280c0484c3e178
  | 8, 1, 6 => 0x17e6c0c0c048042617817818185804d880213817a080c090084c40178178199e0c0480426178000bc0c0c0484c3e24717e680c0c2c024021381781818090084c30248000bc0c5804804262070001818090084c221771781818090084eb21785083c0c0c048042617817a080c0c0484c3e178000bc0c0c2a00426177178181809008b4261780781a9e0c0480426178000bc0c0c2c024261f7
  | 8, 1, 7 => 0x17818184b0484c3e178179f80c0c0480426178178181201099a8401781781818090084f381781781818096280426248000bc0c140480426247178181809099a83e17817819f00c04804d4178000bd300c048042617717a080c140480426178000bc0c0c0084ca296717818185804b1402138000bc0c142c02402137079240c0c0480426178000bc0c090084c402471781818de0480426178
  | 8, 1, 8 => 0x17ae00c0c2c02402138000bc0c090084d8c17717dbc0c0c0084ca21783e01818090084cd41781781ac60c2c0240213817818da090084c2a1781781828090084cd417817bc40c0c04804d41781781896090084c401781781818090084de617817818185804804268181781818090085430178178198e0c04804d41781d0bc0c14060240213817818280c048040e178000bc0c140480426717
  | 8, 1, 9 => 0x178181858048069c13817819980c0084ca217817819f00c0484c3e1781783012c523804261781781818090084c3e24817924180901004261780683c0c0c048042617817dbc18090084c521781781a220c048042617817ae00c0c048042624817e680c0c04804261781781818580084ca21781d0bd04060602402138000bc0ccc658042617717818284b048042617817818185804804261f8
  | 8, 1, 10 => 0x17ae00c0c04884261781781818090084f041781d0bc0c0c04804266a817b3018090084c52178178181201098550617817818180109854a217817819f0090084c401781781818094a80426178001f00c0c048042617717e780c0c04804261781781a9e0c2c0240213817830b0090084c52178178181201098833a178000bc0c0c04a7802137000bc0c0c04804f26a7000bc18010994452177
  | 8, 1, 11 => 0x179240c0c0480426248002900c0c0480426177000bcfc0c0480426177000bc0c0c1b8042617717818184b04804261d81781818090084d021781781828090084dca1781d0bc0c0c2582402138179240c0c2c02402138000bd3e0c0480426177000bc0cc304804261771781828f8048042617817830120109854521781781818c5290042617817e7c0c0c048042617817818186d04804d4178
  | 8, 1, 12 => 0x1d0bc0cf80602402138002ac0c0c048042617717c580c0c048042617817b540c0c0084ca21780003c0c0c0084ca2177178181809009aa2e1781781818090084f2a17817a09700c048042617807dbc0c0c04804261781781818e9048042617817818180900a0cd4178178181201098ec2a178000bc0c0900854d4177000bc0c0c048040e1771781818090084f401781781ac60c0480426178
  | 8, 1, 13 => 0x781818090084cb2178178181201098832e1781781b440c0480426178178181801099471417817818184b048782617817818da090084c4017817b5418090084c5217817818120109854a21780003c18090084c52177178181201098834217807819980c04804261781781818d70084ca2178178181809009aaba1781781812010404c2a17817818186d0484c3e1780781818580480426178
  | 8, 1, 14 => 0xbc0c0c04878261771781818090084c7a178178181809008ecd4178000bc0c09098543e1771781818090404c30178000bc0cf8048042a17717818286d04804261781781812010985430178178198e090084cd417807818180900d1026178000bc0ce104804261771781828090084c0e1781783012d70084c521781781818013084ca21780781818090084c2a178000bc0c093980426177
  | 8, 1, 15 => 0x1781812c50084c2a178000bc0cc70480426177178181809009a8a21781781b4a0c04804261781781b480c048042617817ae00c0c04804267d81781818090090c2624817818180900820d4178000bc0c090084dca177178507e0c048042617817818120109a0c40178178181801099444017817818180109947461781783012013084c5217817818180909a0c3e1781781818090084c52248
  | 8, 2, 0 => 0x178181809009a9e017817dbc0c0c2c02402138179240c0c04804263081785018090084c5217807b540c0c04804261781781818090084d921781781818990480426178000bc0c0c049a83e17717818195e048042617817818180900860d41781d0bc0c0c36824021381781b4c0c04804261781781828090084d0617817818280c0084ca2178178301201098805217817818184b0084d06178
  | 8, 2, 1 => 0xbc0c0c0084ca22471781818090084f5017817ae00c090084c2a178178181201098ec40178000bc0c142a0042617717e9c0c0c04804261780781818096b804261781781818090987d9c178000bc0c09009a840177000bc0c0c2c004265171781818090084cd01781781818096284c301781781a5a1404804261781781818de0484c3e178178181809098ec3e1781783012d70092026178
  | 8, 2, 2 => 0xbc0c0c070240213717819d2090084c2a1781781828090084c761781781818090987ca2178000bc0c9b04804261771d0bc0c0c0480426838001f00c0c04804d417717818180962804d417807818180900984261781781818090087826178000bc0c1404804d4177000bc185804804262971781818090404c3e17817819980c2c02402138000e85e060480426157178181201098543e178
  | 8, 2, 3 => 0x178181201a704c2a178000bc0c090084c0e177000bc18090084c5224717819980c04804262481781818090987dfa1781781812010404c401781781818580480426158
  | 9, 0, 0 => 0xbc0c0c2c0240213717818280c04804261781781818090084c4017817818180900984261781781818096b80426178178181809658042617817b540c0c04804261780003c0c0c048042617717818180901004261781781818090084c2a1781781818ec0480426178000bc18090084c5217717819980c04804261781781818580480426178000bc0c0c0084ca217717dbc0c0c0480426178
  | 9, 0, 1 => 0xbc0c140480426177000bc0c090084c40177000bc0c0c0484c3e1771781818090084c301781781818090084ca217817818180900820261781781818090084c76178000bc0c0c04804d41771781818090084d06178000bc0c090084c2a17717818186d048042617817819f00c048042617817818184b04804261781781818090084cd4178000bc0c0c048042624717a080c0c0480426178
  | 9, 0, 2 => 0x1781818090090c261781781818090084c52178179240c0c04804261781781a9e0c048042617817818180900d3826178000e85e0606024021371781818090084c3e17817ae00c0c04804261781781818096280426178
  | 10, 0, 0 => 0xbc0c0c0480426177
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 76
  | 9 => 76
  | 10 => 67
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x5e77bf5e77f7d79defdefb9fdffffc207ffc241fff081ffff0103ffffffffffffe78e78eefbf5fabcef7e8c0d4e2f3bdfacf337bbfc2f92fc2ee23f0be4bff03bc873c42073c4041cf108199e70102cf75b6cf7477b3dd6dbc3fdcdebcef7ebcefefaf3bdfbdf73fbf
  | 0, 1 => 0xffffffe78eaf3ffffff77dfbfdfffffffffffffcf1cf1ddf7ebf7fffffffffbbcffffffffffeff7f85f25f85fe47e17c97fe07f905e77bf5e77f7d79defdefb9fdffffffffffeeeffffffe6618341b9e39e39e38bce78e78ccf3e5f367b08167b01059ec205e1fc040
  | 0, 2 => 0xffffffffffffc00000088204027ffffffffffff4718d15c77a9b5709e49709fc85c27927bc07f21ffffffffffffffffffffffffff5e77bf5e77f7d79defdefb9fdffffffffffffffcf1081ddf7211179defd181a9c5e77bf59e66f77fffffffffdde7ffffffffff7fb
  | 0, 3 => 0x4c22924c22e21308a490f008c859eeb6d9ee8ef67badb787fb9bfffffffffffff000000220810080000000000000c38c3888205025e77bf5e77f7c00000088204027fffffffffffffffffffffffffffebfebfebffcffaffafff3fff224aa5a24aa2b892a969c172e2f
  | 0, 4 => 0xfc2f92fc2ff23f0be4bff03fc87ffc207ffc241cf1081ddf70102cf75b6cf7477b3dd6dbc3fdcdebcef7ebcefef80000011040804fff840fff8483ffe103fffe0207ffffffffeeeffffffe6618341acf75b6cf7477b3dd6dbc3fdcde07a0da07a01b81e836801f806f
  | 0, 5 => 0xffffff0000803fffffc44102817ffc207ffc241cf1081ddf70102cf75b6cf7477a38c68ac3bd4dbffffffffffffffffffffffffff5e77bf5e77f7d79defdefb9fdfffffffffffffffffffffffffffc001efc001edf0007bf00007f7ffff081fff0907ffc207fffc040
  | 0, 6 => 0xe78e78e78e2f39e39e333cf97cfffffffffffffffffffffffffffffff4bffffe8ffffd2ffffffa0bcea5abceaabaf3a96bdf72e2fb3dd6db3dd1decf75b6f0ff737fffc207ffc241fff081ffff0102862102e7e563a18840a6199089fffadbfffabb80000011040804
  | 0, 7 => 0xfff840fff8483ffe103fffe0205806805806881601a017801b803ffffffffffff4606386aea757bffffffffffffffffffffffffff5e70005e7040179c001efb80000000000000001ffffffbbefdfefffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 0, 8 => 0xfff840fff8483ffe103fffe0207fffffffffffffffffffffffffecf75b6cf7477b3d840bc3f9089671ad1671a3a59c6b45e19ee69a38c68a38c0d28e31a230cf1348000000000001ffffffbbefdfeffffffd181a9cffffff59e66f77ffffffcf1d5e7fffffeefbf7fb
  | 0, 9 => 0xe78e78e78e2f39e39e333cf97caf3bdfaf3bfbe8c0c70d5d4eaf7fffffffffffffffffffffffffffffadbfffabbf3c634777dea6dffffffffffffffffffffffffffffffffd1c6469ffffff3a6f9daffff5b7fff577fffd6dffffdcdffff081fff09059ec205f1fc040
  | 0, 10 => 0xffffffffffffc00000088204027ffc207ffc241fff081ffff0102cf75b6cf7477b3dd6dbc3fdcdfcf1cf1cf1c5e73c73c6679f2f9a18840a188082862102104602073c73c73c7179cf1cf199e7cbe461c61c61c743187187330c1a0c30e30e30e3a18c38c399860d06
  | 0, 11 => 0x2ed3e92ed3fd0bb4fa4f7a2ff43fffffe862220ffffff95158a84b84f24b84fe42e13c93de03f90e78e78e78e2f39e39e333cf97ca3031c23031388c0c7091c4cae400000061c54300000022081009fffffffffffff3c73c777dfafd
  | 0, 12 => 0xb3dd40b3dd182cf7502f0ff7207ffc207ffc241fff081ffff0103fffffffffffffffffffffffffffcff7ffcffef80000011040804fff840fff8483ffe103fffe0202f3bdfaf3bfbebcef7ef7dcfefec03402c03440b00d00bc00dc01fff081fff0907ffc207fffc040
  | 0, 13 => 0xffffffffffffc000000882040273c73c73c7179cf1cf199e7cbe7df7df7df7cfff7df7dfcfffdffffffffffffffd0c420530cc844ffffffffffffe8e31a2b8ef536d0c42050c404143108108230103ffffffffffffffffffffffffffdb55a5db55d476d56963e8d1d0
  | 0, 14 => 0xffffffe78eaf3ffffff77dfbfdfffeb6fffeaee0000004410201391785791788be45e15cccce52c0000000000000c38c388820502fc2f92fc2ff23f0be4bff03fc87ffffffffffffcf1cf1ddf7ebf7ffffffffffff00000022081009f85f25f85fe47e17c97fe07f90
  | 0, 15 => 0xffffffffffffc00000088204027ffeb6fffeaeffffadbffffb9bfffffffffffff00000022081009ffffff4311107fffffca8ac5425e77bf5e77f7d79defccc306832f3bdfaf3bfbebcef7ef7dcfeffffffffffffffa18840a61990880000000000002f3bdfacf337bb
  | 1, 0 => 0x5e70005e7040179c001efb800023031c23031388c0c7091c4cae79e39e39e38bce78e78ccf3e5f3ffffffffffffa3031c35753abd46063846062711818e1238995cffff3c7fff379fffcf1ffffcbe579defd79dfdf4606386aea757befbefbefbe7ffbefbefe7ffeff
  | 1, 1 => 0xfffe78fffe6f3fff9e3ffff97cfe17c97207511f85f25bb81de43ffffff9e3abcffffffddf7eff7ffffffffffff80000011040804ffffffffffffc00000088204027fffffffffffebcef7ef7dcfefecf6b4acf6aa8b3dad2bc3fa3a1ffffffffffffffffffffffffff
  | 1, 2 => 0xa18840a18808286210210460200c38c38c38e8600000044102013df7df7df7cfff7df7dfcfffdfffff081fff0907ffc207fffc040000000000000000000000000002b2b9eab2b9beacae7af1dcfafc0000000000005e77bf59e66f7630e30e30e3a18c38c399860d06
  | 1, 3 => 0xfffe78fffe6f3fff9e3ffff97cfffffffffffffcf1081ddf721139e39e39e38bce78e78ccf3e5f3fffffffffffff3c73c777dfafdfc2f92fc2ff23f0be4bff03fc87fffffffffffe00000044102013ffffffffffffffffffffffffffff5081ff50907fd4207ff9c040
  | 1, 4 => 0xffffffffffffc0000008820402261149261171098452487804642aeb3aaaeb334abacea8f33c6d3ffffffc81d447fffffeee27792e78e78ffff7ff9e39e3bbefd7eff3fdfff3ffbe00000044102013ffffffdf7efffffffffdfffffe000f7e000f6f8003df80003fbf
  | 1, 5 => 0xe78e78e78e2f3ffffff77dfbfd892a96892a8ae24aa5a705cb8bfb6ab4bb6aba8edaad2c7d1a3a1ffffffffffff80000011040804ffffffe788883ffffff77de2a17fffffffffffe00000044102013ffe103ffe120fff840ffff8081ffffffcf1d5e7fffffeefbf7fb
  | 1, 6 => 0x7bf0007b7c001efc0001fdfffffff8000401fffffe2208140bf0a0b7f0a117fc282dffc0805ffffffffffffff3c73c777dfafdffff7dffff7ff9e39e3bbefd7effffffa303539fffffeb3ccdeef9e39e39e38bce78e78ccf3e5f3fffadbfffabbfffeb6ffffee6f
  | 1, 7 => 0xfffffffffdddfffffffffff7b7af38002f38200bce000f7dc0003ffffffffffffe40e10eec8f529ff5081ff50907fd4207ff9c040fffd6dfffd5dffff5b7ffff737ffffffd9eecefffffff7a7fbdbfbea103bea120efa840cff38081ffffffffffffffffffffffffff
  | 1, 8 => 0xfdafd2fdaffa3f6bf4bff47fe87e17c97e17f90b84f24f780fe43fffffffffffffffffffffffffe00000030e2a180000011040804ffaffaffafff3febfebffcfffcfffffffffffff4010014c1120128f61b68f6037a3d86d843f80dffffffffffffff3c73c777dfafd
  | 1, 9 => 0xffffd2fffffa3ffff4bfffffe8261149261171098452487804642cf75b6cf7477b3dd6dbc3fdcdfff5ff5ff5ffe7fd7fd7ff9fff9e40e10e40e223903843330394859eeb6d9ee8ef67badb787fb9be862102862020a188408411808167badb67ba3bd9eeb6de1fee6f
  | 1, 10 => 0xffffffffffffecf75b6f8ff737af3bdfaf3bfbebcef7ef7dcfeffffff4bffffe8ffffd2ffffffa1ffffffffffff81c034111d886de78e78e78e2f39e39e333cf97cfed7e97ed7fd1fb5fa5ffa3ff42862102862020a1884084118081ffffffffffffaf3bdfbdf73fbf
  | 1, 11 => 0xffffff0000803fffffe54562a177d77d77d7779df5df59fe7cfe579defd79dfdf0000002208100967badb67ba3bd9eeb6de1fee6fffffffffffffffffffffffffffaf3bdfaf3bfbebcef7ef7dcfefd308a49308b884c229243c0232007a0da07a01b8128168017002f
  | 1, 12 => 0xffffffa188883fffffe54562a159eeb6d9ee8ef67badb787fb9bc00000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe880420c5906253f9fefff9ffdffe7fbfffeeff7ffff081fff0907ffc207fffc040
  | 1, 13 => 0xb9f958c00000298664222f3bdfaf3bfbebcef7ef7dcfefc000a48000a8800029200002321f85001f850807e14007fe04000b3dd6db3dd1decf75b6f0ff737812816812802e04a05a005c00bffebfebfebffcffaffafff3fff2b84f24b84fe42e13c93de03f90
  | 1, 14 => 0xfffffffffffffffffffffffffffe17dffe17fbff85f7fff81fefffffffc000200ffffff11040a05ffffffffffffffffffffffffff000000000000000000000000007ffffffffffffffffff6e3b351bffe103ffe120fff840ffff808143108143101050c4204208c040
  | 1, 15 => 0xfffffffffffff9e39e3bbefd7e80000000000000000000000000110084110088844021040c02121ffffffffffff800000110408045e77925e77f2179de49efb9fc87fffbeffffbfffffefbfffffbfff6a103f6a120fda840ffd18081fcff7ffcffefff3fdffff77fbf
  | 2, 0 => 0xfff840fff8483ffe103fffe0207befbefbef9ffefbefbf9fffbff9e39e39e38bce78e78ccf3e5f3f8ff2ff8ffe5fe3fcbffe67f965e77bf020485179defc6499395841041041060010410406000403fffffffebffcfffffffff7fff7fb5fa5fb5ff47ed7e97fe8ffd0
  | 2, 1 => 0xffffff03808d3fffffc44dc2b5ffffffffffffffcff7fffddfefe862102862020b9f9c795158a85ffffffffffffd0c420530cc844fc2f92fc2ff23f6bf4bff47fe87ffffff3c7579ffffffbbefdfec001efc001edf0007bf00007f7e00052400054400014900001190
  | 2, 2 => 0xa00800a00800280200210020007ffd697ffd751fff5a5ffff47413080013081004c200043c00001ffffffffffffd9eeb6df1fee6fb3dd6db3dd1decf75b6f0ff7378000000000001ffffffbbefdfeff0be4bf0bfc8fc2f92ffc0ff21fff28bfff2b1fffca2ffffcc46
  | 2, 3 => 0x3d06d03d00dc0f41b400fc03781e83681e806e07a0da007e01bfffffff9e3abcffffffddf7eff7f85f25f85fe47e17c97fe07f90fc2f92fc2ff23f0be4bff03fc87ffd287ffd351fff4a1ffff4343ffffffffffffffffffffffffffffffffffffffffffffdf9fef6f
  | 2, 4 => 0x3fff5b777df335fffc36fffc26ffff0dbffff01bffffffe802200ffffff95048a040000000000007f3fdfeef377bb12552d125515c4954b4e0b9717d9eeb6d9ee8ef67badb787fb9bffffffe862220ffffff95158a85fff081fff0907ffce3ffffc542
  | 2, 5 => 0xffffffffffffffffffdefb9fdffffffffffffffff5ff5fff7fff7fffffffffffffffffffffffffebc4f74bc4fee2f13dd3df13fb95e77bf5e77f7c4954b4e8b9717ffffffffffffe00000044102011308a49308b884c229243c02320000f74000f6e0003dd00003fb9
  | 2, 6 => 0x5005005000c0140140030003000000000000030e30e220814080000b400001700002d0000005ffffffffffffffffffffffffffffff840fff848286210298660207ffffff3c7578bcef7eb3ccdeeec974b6c97457b25d2dbc2edc5f67badb67ba3bd9eeb6de1fee6f
  | 2, 7 => 0xfe7fbffe7ff7f9838e3bbabd5e800000000000000000000000000000000000000000000000000009845249845c426114921e01190ffffffe78eaf3ffffff77dfbfd8003df8003dbe000c700000eaf7ffe103ffe120fffad2ffffa3a1fffffe8805447fffffa8e21592
  | 2, 8 => 0x1804001800800601000044020000016800002e00005a000000bffffffffffffffc2f92ffc8ff2967badb47181a59eeb6ce1be66bfff845fff848fffe117fffe0230003df8003dbe000f7e0000fefd308a49308b884c229243c0232167badb67ba3bd9eeb6de1fee6f
  | 2, 9 => 0xffffffffffffff0be4bff23fca7fffffffffffebcef7ef7dcfeffb0ba4bb0bb88ec2e92cfc0e721fffffffffffff3c73c777dfafdffffff0000803fffffc44102817fffffffffffffffffffffffffecf75b6cf7477b3dd6dbc3fdcdff85f25f85fe47e17c97fe07f90
  | 2, 10 => 0x1871871871d0c61c61ccc30683002802802800600a00a0018001bfffffffffffffffffffffffffff85f25f85fe426114931e01990ffffffffffffc06010088644220000002e39b96000000c5906253ffffffffffff5e77bf7bee7f7ffffffe0001007fffff88820502
  | 2, 11 => 0xffffffffffffe862102986642273c73c73c7179cf1cf199e7cbe6862102862020a1884084118081ffffffffffff80000011040804fc2f92fc2ff23f0be4bff03fc80000000000001ffffffbbefdfec414414414443105105300c180c00000030e2a180000011040804
  | 2, 12 => 0xffffffa188883fffffe54562a17ed7e97ed7fd1fb5fa5ffa3ff43fffffffffffffffffffffffffffffffffffffffbefbeff7ffeffffffffffffffffebfebffefffefe17c97e17f91c81c21dd81ea43ffffffffffffa18840a6199088bcef7ebcefef81021415152a2d
  | 2, 13 => 0xfffffffffffffffe103fffe4220003df8003dbe000a5a0000b8bffff5b7fff577e78c68eefbd4dbfff081fff0907ffffffffff7fbffffff0180883fffffc44542a17f3fdff307539fcff7fbbcddeec0f41b40f403703d06d003f00de0000000000002e39cba8e21592
  | 2, 14 => 0xfc2a92fc2ae23f0aa4bff028c87ffffffffffffffffa5ffffff5179defd79dfdf4600006aea100830e30e30e3a18c38c399860d06ffffffffffffc000a488820cca0000000000001ffffffbbefdfec060100060020018040001100800000000000000c3bdf888237bb
  | 2, 15 => 0xf7df7df7df3ffdf7df7f3fff7fff3fdfff3ffbffcff7fffddfeffffff4bffffe8ffffd2ffffffa1f85f25f85fe47e17c97fe07f900000000000002e7e71e54562a17fffffffd7ff9ffffffffefffeffffffffffffffffffffffffffe9845249845c426114921e01190
  | 3, 0 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffd789ee9789fdc5e27ba7be27f73fcff7ffcffefff3fdffff77fbf000000000000286210210460207fffffffffffe984524c79066500000000000000007bf00006f76000f7e000f6f8003df80003fbf
  | 3, 1 => 0x7920007b20001e480001fc8000000000000098452483804643fffffffffffffffffffffffffebcef7ebcefefaf38003df708045e77925e77f2179de49efb9fc80c38c38c38e8630e30e6618341bfff5b7fff577fffd6dffffdcdfffffffffffffffffffffffffff
  | 3, 2 => 0x3d06d03d00dc0f41b400fc037ffffffffffffffffadbffffb9bc0014b400145700052d00005c5fef1ef1ef1e7e7bc7bc7e79fef9ffffffffffffff9feffffbbfdffffffffffffff67b0817c7f2113df75b7df7477f7dd6dfcffdcdffffefbfffeffffffbefffffeff
  | 3, 3 => 0xfffffffffffffffffffffffffffffea07ffeac1fffa81ffffb9000f41000f402003d040003f0081ffffffffffff892a969d172e2ffffffaffffff3ffffebffffffcffffffffffffffffcf1ffffebf7f9fefff9ffdffe7fbfffeeff7fffffffffffffffffffffffffff
  | 3, 4 => 0xfffffffffffffffff4bfffffea7fd7e97fd7fd1ff5fa5ffe7ff43f8beebf8bfdcfe2fbaffe2ff73ffffffffffffffffffffffffff1821821821d00608608cc006807f3fc97f3ff91fcff25ffddfe400e01a00e0034038068003300d367badb67ba3b892a969c172e2f
  | 3, 5 => 0x1ffffffffffffaf38003df70804
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf00000000ee387c3fff8007ff8001ffe001fffe00031c39e31c3bfcc70e78c070e0f000000000000000000000000000f80f80f80e003e03e03fe0380063800063800018e000180e00000c33590c3343230cd643c0fdcce0c60360c61e683180d80300018
  | 0, 1 => 0xffffffc70e0f3ffffff01c383c639f3de39f7fb8e1cf180e1c1e3fffffffff83cffffffffffe0f1f01f01f01fe07c07c07fc07f8006301b063003018c06c018000c7ffffffffe865fffffe000000031c39e31c383cc70e78c070e0f06180006180001860001e078000
  | 0, 2 => 0xffffffffffffc0000000000000031e3d831e7fa0018c0000181800000000003c00000003b801f01f19fc9f19ff97c67f27fc7ffe706301b0630f3418c06cefb87cfe3980de39879b8e000180e0000018c06c18000c06301b00600031ffe037ffe0067ff80dffff8018
  | 0, 3 => 0xcf329bcf32f373cca6f0fc08cc00063000060600018c0701db99f1cf9ef1cfbfd000000000000007183087182011c78c39fc78f870000000000f00000000000000063873c63877f98e1cf1f7fdfffc0031800033f0000c603b80dfc00000000000000000001c070e07
  | 0, 4 => 0xc00e00c00ef03003803ee03fc063980063980018e000180e00000000000000000000000380e1c0e0c60360c61e680000000000000c73000c7300031cc003eff80007ffffffff8001fffffe00000000c30000c3000030c0003c0f1c0e0fe0fe0fe01f83f83f803f807f
  | 0, 5 => 0xffffff0000003fffffc00000007ff8007ff80018e000180e00000c33590c33432000c600000c0c1801cc1801df86007307dc77fe70000000000f000000000000000639f3de39f7fb8e7cf780e1c1e0003ffc003fff000fff0000ffff8e60018e600063980060380000
  | 0, 6 => 0xc70018c7000331c006301c000c7fffffffff87dffffff80e1c1e0c30000c303c030c0003f8f1f000c60000c60000318001df70e07000c60000c0c0003180000303063800063800018e0001f7fc0003e73f93e7fff3f9cfe4ff9fffcffffac9fffa1900000000000000
  | 0, 7 => 0xf8c000f8c0003e30003fe3c0001b9e8d9b9e81a6e7a3678e1b863ffffffffffff06001800600031f18001f181e07c60007fc78f87063000063000018c000efb80000000000000001fffffffffffffcc33590c337f230cd643f8fdfcfffffffffffffffffffe0387078
  | 0, 8 => 0x36f00036f0000dbc000ffbc0007c07f07c07fe1f01fc1ff1dff9cc33590c3343230c0003c0f0000601ac0601a181806b01e006e60000c60000c0c000318000030300000000000001f19fc9ff1fff9ffffffc18000cffffff00600031f19fc9801c187c67f260007060
  | 0, 9 => 0xc60000c0c0003180000303000000000007800000000000000018f1ec18f3fd063c7b3beedfffffe001ffe00063800060380000c73e7bc73eff71cf9efeffbfffffffff8006061fffffe00018183fff593fff432fffd64ffffdccfffe001ffe0001860001e078000
  | 0, 10 => 0xffffffffffffc1cc06c01c000c7ff8007ff8001ffe00180e00000c33590c3343230cd640000c0c1801cc1801c1860073060007060ffffffffff0ffffffff11c783c03063c03060780c18f000c181e0e3c61ce3c7c338f1873f8f1f0e7fe33e7fe3e79ff8cf9fff8f9f
  | 0, 11 => 0x38c18438c1008e30610100400000e03200e07e40380c877223f83fffffffffc3fffffffc471e0f00000000001e000000000000000c73e7bc73e0f71cf9ef01c383c1f60ce1f6081c7d833808c20060000000e3c7c30000003f8f1f0fffffffffffffe3873c60387078
  | 0, 12 => 0x30cd0030cd000c33400f03f70018600018600006180007f1e0003e33f93e33ff2f8cfe4c000e0c1fc7f37fc7fe680000000000000ffc000ffc0003ff0003fffc00003000c03007980c003077dc3e7cc03400c03400300d003c00dc01fde001fde0007f78007ff78000
  | 0, 13 => 0x30cd6430cdfc8000000000000063073c63070798c1cf180c1c1e3df3df3df3c3ef7cf7cfc7ffcffffffffffffffffffffe238f078ffffffffffffc00318000030307ce7f27ce7865f39fc98823c183ffffff1cfbfdffffffc070e0f1ffffffffffffffffffe3f8f1f8
  | 0, 14 => 0xc7301bc7000331cc06f01c000c7ff8007ff80000000000000000303f81f03f803c0fe07c00fe00e0000000000001c78c39fc78f87300d00300df00c03400fe037c07fe7fe7fe7ffd8e1cf180e1c1e3e33f93e33ff200000000000001f01f01f01fe07c07c060007000
  | 0, 15 => 0xffffe4fffffc800000000000007ff8007ff8001ffe001fffe381fffc06fffc3cd00000000000001fffffff39e197fffffe208f06006301b0630f3418c06c000000003180003187800c600077dc3e1ffffffffffffff9cfe4c411e0c000000000000003180d9df70f9f
  | 1, 0 => 0xee380000000000000000000000000000031c39831c3830c70e60c070e0c1ffffffffffff800000000000000600180600030180060018000c7fff3c7fff079fffcf1ffffc1e018c06c18c3cd06001800600030619ac8619a191866b21e07ee67
  | 1, 1 => 0xfff000fff0003ffc003fffc0007c07c06007001f01f018001c003ffffff003830ffffffc000e0c18e1cf18e1dfe00000000000000fefffffeffffc00000000000007fffffffffffe0c603600c00060c30a6cc30bcd30c29b3c0f2331ffe001ffe1e07ff8007fff8f87
  | 1, 2 => 0xf9cfe4f9cf0cbe73f93fe7fff39c78c39c78f8600000000000000db35f0db343e36cd7c3c6fdcffffe037ffe006fff80dffff8018cf329bcf320373cca6f01c080c03000c03000180c003070dc387c0000000000000000003b8e1f0e7183087183e11c60c21fc78f87
  | 1, 3 => 0xfff018fff0033ffc063fffc00c7ffffffffffff8e000180e000031c00031c0000c70000c0700001ffffffffffffe0073060007060f80000f800f03e00003fe007c01b7ebf9b7effe000000000000031cc06f1cc3cdc7301bfbfe1f3ffe0001fe00007f80007ff80000
  | 1, 4 => 0xfff000fff0f0000000000000007ff9cffff9f9fffe73f8fe2466020f38c20f3f1083ce30380c3c1ffffff801c007fffffe0007000c70e78fffffff1c39e301c383c7c07c07c07f8000000000000003ffffffdf3c3efffffffc7ffcfe001fc8001ff90007f200007fe7
  | 1, 5 => 0xc70e78c70e0f31cf9efeffbfffe481406481001920501f03c781cdbf5fcdbf7ff36fd7f07e1c3f1ff9ff9ff9fff00000000000000ffffffc700003ffffff01c00007fffffe39f7fa00000000000003ffc003ffc000f8c000ff8f00000c78f60c181e031e3d80306078
  | 1, 6 => 0x73fff073fffc1cfffc01c3fffffffff839801bfffffe00e00063e001ffe0003ff8007fff8000fff19fc9f19ff960073060007060ffff7cffff0fb1c39e301c383c7fffff8000001fffffe000000031c39e31c383cc00e60c000e0c06dfac86dfa191b7eb21ff7ee67
  | 1, 7 => 0xfffffffffd0cbffffff01c3030031ff2031f8640c7fc877ddc183ffffffffffffc00e00c000e0018e00018e00006380007df8000030cd6430cd0c8c33590fe3f733ffffff9866865fffffe000181833cc0033cc000cf3000c3f00001ffe037ffe1e6fff80dffff8f9f
  | 1, 8 => 0xf9cfe4f9cffcbe73f93fe47ff07c07c07c07f8000000077003e00dbf5fcdbf7ff36fd7f3fefdffe0000000061e08000001dc70f87f80fe0f80ffc3e03f83fe03ff07fffffffffffff01f018801c003fffffffffc3fffffffc47fe0ffffffffffffffffe7fe6238f078
  | 1, 9 => 0xf8cf80f8cff03e33e03fe3ffc0640140640178190050187004600dbf5fcdbf43f36fd7f3c6fdcfffe1ff1fe1ffe7f87fc7ff87ff8c00e00c00e00300380300038007ce7f27ce7865f39fc9f83ff99cc33590c3343230cd640401c0c0601ac0601a181806b01e076e67
  | 1, 10 => 0xffffffffffffcc33590f03f73383180d831879a000000771c3e1ffffe03ffffc0ffff80ffffff01ffffffffffff83803c00380078c70ffcc70f0fb1c3ff301c383c7c67f27c67fe5f19fc9ff03ff83e33f93e33c32f8cfe4c401e0c1f19fc9f19ff90000001dc70f87
  | 1, 11 => 0xffffff0000003ffffff1047830679f7de79f7fb9e7df787e1c7e33cca6f3ccbcd00000000000000619ac8619a191860001e078e07f8cf80f8cff03e33e03fe3ffc3e7994de79979b9e6537f7fc7e7c18c06c18c3cd06301b03e003300fe0fe0fe01f83180d8037001f
  | 1, 12 => 0xffffff30cd0cbfffffc10070301bfebf9bfe87e6ffafe78ffb9fc1cc06c1cc00d07301b00700031fdfffffdffffff7ffffff7fffff8cd64f8cdfcbe33593fe3f7f3fffffffffffff8e043180e04063e03e03e03fc0f80f80ff8eff0fffe309ffe2017ff8c27fff8000
  | 1, 13 => 0xf9fffcc000003fe7fff383980d839879a0e603677fc3e7c003ffc003fff000fff0000e3f1f00001f000007c00007fc0000030cd6430cd0c8003180e03b73383180d831801a0c603600dc007f1c39e31c3bfcc70e78fbf0fff19005019005e06401407dc01f80
  | 1, 14 => 0xffffe4fffffcbffff93ffffff3fc07f27c07fe5f01fc9ff01ff9fffffff240800ffffffc0102001ffffffffffffe39f3dfdff7fffc90280c902003240a0300408007ffffffffffffffffff8823c183ffff93fffc32ffffe4ffffe0c1f38001f380007ce00062088000
  | 1, 15 => 0x36fd7f36fdffc1831e0018303c0007f20007864001fc80001c1831c08631c080cc70218c0702031ffffffffffffe48140600810000000000000f00000000ee387c07ff80c7ff8019ffe031fffe387fe70003e70000f9c000ff910001fc7f37fc7fe6ff1fcdfff77f9f
  | 2, 0 => 0xfff280fff2003ffca03fffc80063873c63870798e1cf1f0fdf9ff3c3be33c383ccf0ef8c070e0f1f19f09f19fe17c67c27fc7ff8706301b000000018c06c0000000041841841878210610607000603fffffffc3ffcfffffffff0fff1f39f01f39fe07ce7c07fc8ff80
  | 2, 1 => 0xffffff07000f3fffffc01c003c7c67f27c67fe5f01f01ff1dfe1fe73f93e73c32f9ffe7ff9fffcfffffffffffff9866b20200e060f80f80f80ff03e73f93fe47ff07ff80de380019ffe03780e000600039ec003bfd000e7b0000fffe0005360005e680014d80001198
  | 2, 2 => 0xf80f80f80f003e03e0310038007ff94dfff979bffe537fffe46633cc0033cc000cf3000c3f00001ffffffffffff9866b20000606038cde438cd0c8e33790f03f7338000000000001ffe037fffe3e7ffcfe6ffcffcdff3f9bfff0ff31ffe209ffe2017ff8827fff8e07
  | 2, 3 => 0x7307b07300f41cc1ec01f803f83f80d83f801a0fe03600fe007fffffffff3c3effffffc471e0f1f01fc9f01ff97c07f27fc07fe0f90f80f90ff03e43e03fe43fc07ff90c7ff9019ffe431fffe4063e73f93e73ff2f9cfe4ff9fffcfffffffffffffffffff80006060
  | 2, 4 => 0x3fff593ffff733fff80dfff801bffe037fffe007fffffffe03c00ffffffc400e0000000000000007f1fcdfff77f9f06301b063003418c06ce1b870f9866b20006060619ac8701db99fffffff043830ffffffc010e0c1ffe001ffe0007ff8c3ffff8f87
  | 2, 5 => 0xffffffffffffffffffc018000c7c67f27c67fe5f01fc1ff01ff83fffffffffffff8cfe4ff8fffce0000000001e00000001dc00f8006301b0630f34000000e038703ffffffffffffe718308080200033cc06f3cc3cdcf301bc3f00330001ff0001ffe0007fc00007ff8
  | 2, 6 => 0x7f01f07f003c1fc07c01fc00f8000000000000006006771c3e1c1cc1fc1cc03f07307f007000fff19fc9f19ff91866b21fc7efe7fff000fff0003e7000310440007fffffe3870780c603600c00060c03400c03400300d003c0edc0e6198c06198181866301e07ee67
  | 2, 7 => 0xfe3f9bfe3ff37183863018380c03180d831801a0c603600c000600000000000000000003f8f1f0f9e7fff9e7fffe79fffe1f871f836fd7f060c0f0dbf5fc018303c0007ff8007ffe001cf00001c1e3ffc003ffc000fff29bffff2331ffffff8e04067fffffe0381018
  | 2, 8 => 0x7f07f07f00fc1fc1fc01c403c00003f800007e0000fe000001fffffffffffffff80f80c000e000619ac80018181866b200006060fff007fff000fffc01ffffc0038006bf8006ffe001afe0001bfff1cc86f1ccbcdc7321bc3f02330619a00619a001866801e07ee07
  | 2, 9 => 0xfffffffffffffe03e03fe03fc07fffffffffffe0c603677dc3e7f203a03203bc0c80e80c380e301ffe037ffe1e6e3800c60380018ffffff000f0cbfffffc00038301b780d9b7879a6de0367fde3e7cc33f90c33c3230cfe43c0ffccff01f01801de07c07c07dc07f80
  | 2, 10 => 0x30f10730f1f0cc3c41cfe3c7c3807803807800601e00e001e001fff3ff3ff3ffeffcffcfffffffff01f01f01fe064014061c01180ffffffffffffc07019000440300000007ff9f9e000001fffe7e7fffffffffffff0000003b8e1f0ffffffe7182017fffff82008000
  | 2, 11 => 0xfffffffffffff04398300438307fe7fe7fe787dff9ff988e3c1e3043983043830c10e60c010e0c1ffffffffffff8007f200007060f80f80f80ff03003803ee03fc000000000000018e7cf7f7fdfffcc30410c3040230c1043c0f1c0e00000071e3e180000000000000
  | 2, 12 => 0xfffffff9c0003ffffff10440007c87f07c87fe1f21fc1ff21ff83c33d93c33ff2f0cf64ff8fffcffffffffffffffbe7be7e3ffe7fffffffffffffffc3fe3ffc3ffc7c07c07c07f81801c018001c003fffffffffffff9c000c41100000c60360c61e680000000000000
  | 2, 13 => 0xfffffffffffffffc003fffc0000007ff8007ffe001ac80001b99ffff593fff432c70c60c070c0c1ffe001ffe0007ff80dffff8f9fffffff01c00cbfffffc00440307f1fcde307019fc7f3780c1c0601bc1fc1bc03f06f07f006f00fe0000000000007ff9cfffff9f9f
  | 2, 14 => 0xf80280f802f03e00a03fe008c07c67f27c67fe5f19f01ff1ffe0018c06c18c3cd0600000060000071e00671e1e09c78019fc78f87ffffffffffffc000a6c00008cc00000000000006dfafe7fdfbffc07019007003201c064001100c00000000000001c7fff9fc7ffff
  | 2, 15 => 0xf0cf64f0cf0cbc33d93f03ff33ff180dff1879bfc6037ffdc3e7fffc003ffc3c0fff000ffff1f01f19f09f19fe17c67c27fc0ff800000000000003e7ff9ffe7fff3fc67f27c07fe1f19fc9ff01ff83ffffff1cfbfdfffffffbfefffe0000000001e000000001c00180
  | 3, 0 => 0xfffffffffffffffc06ffffc7cfffffffffffffe6dfafe7fdfbffc1800601803cc0600183be01f318c7c378c7de6e31f0dfdf77f9f0000000000003e73f9310478307ffffffffffff9e653787e04660000000000000000fff0000fffe0000360001e680000d80000f9f
  | 3, 1 => 0xf80000ff00003e000003fc000000000000019e653787e04663dffdffdffffff7ff7ffffffffe0c60360c61e68318001df700000630000630f0018c000efb87c00018018018782006006771c3e1fe33593e33432f8cd64ff8fdccfffff37ffffe6ffffcdffffff9f
  | 3, 2 => 0xc06400c00c8030190003c033ffffffffffffffffac9ffffb99c003590003432000d640000dccfee1ef1ee1e1e7b87bc7e387e78ffffffffffffff8fe6fffbbfcfffffffffffffe618000781e0003df3593df3432f7cd64fc7fdccffffef9fffe1f7fffbe7ffffe7f
  | 3, 3 => 0xfffd7ffffdffffff5ffffff7fffffe807ffe801fffa01ffffb8001fc0001fc00007f000007f0001ffffffffffff8000001c070e07fffff8ffffff3ffffe3ffffffc7fffffffffffffffcf1ffffc1e0d8f46cd8f7cd363d1b3feedf3ffffcf7fffdfeffff3dffffffff
  | 3, 4 => 0xffffffffffffffffe03fffffc07f87c07f87f81fe1f01ffe1fe03f83e63f83fccfe0f98ffe0ff31fe7ff7fe7ffeff9ffdffff7fff3801803801f00e00600fe007c07f1fc07f1ff81fc7f01ffddfe001c01e01c003c070078007000f0619ac8619a190000001c070e07
  | 3, 5 => 0x1ffffffffffff8318001df70000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 105 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 105 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 425 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 425 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 425 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 425 then wireAt i else 0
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
  | 5 => 7
  | 6 => 143
  | 7 => 987
  | 8 => 698
  | 9 => 23
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xdc51cdab946b2cec8f8f3e0564977c4b4566ed1218c7b39e09de7d16
  | 6, 0 => 0x7fbaa0757d91ceef7c22e8bc791fb13574a70d3f736492e0704824c37013fe046f88e2aa6de658a06a5eb69164a3983c63ed0474629c4b375f4fc39b5f255dfc5a448c2c5720a96157075fe652589e2050947731508ec8f74ea8aacf4e5215154d713e324aeb872c474dfef046702cdf460f9845453068d74144ffcf40b50e8a405479f0401fcdea3e41de2f3d1e26f03b6c34a83b36d44a3ad63fb0343a81e12ca03f452c3faaab29a0b14f25ffebea258f073c2487bd5c20713f1c1ca4458c1aab376519843874175776dd1574dcd7143549a91139c6380da6af770bea3cc10b3188ea0adae4d305960e7a042f71230317462601a07d8a013fe8f000c28aff
  | 6, 1 => 0xec770d5cea1e8fc8e9490ee2e7fbb30fe79b1e75e64a949ce3dd4aeee3dd17cee0fb9efade709f93d842b69ad7a6e6fdd508bb3dd47d0621d17feccdd11f5833d0eab9dfd0d105eacce65d30cc161bb6caf37c9ac8e9b19ac2f530a9c2617e44bf30128dbca65fefbc6ad2e8bc3281f6bc2aa4bcb762ea7db72825afb591f943ac185791ab72e887ab147e73a8bfc34ca89190aaa7f21f9ba7c984ada7074f58a576a729a409bec19cbf52919b5e148498a598e797e363aa97c0281d94a270ea93ef945c90b8a5b79056f04c8ff627a78b1a38c08a5fcea189875fff8725f4c186c560278554439384d1399a8470a50083a490218025fd79801b350f7fe54d8b
  | 6, 2 => 0xffaf41bdff4d4269fc0c8674fbd0125cfb5d60d4fa715382f9f04475f8b5bbdaf8552740f6b0add3f63d097af56e767ff0563cbdef87dde6ee81a887
  | 7, 0 => 0x120705ce113d029c10ffd792103e02ad0f8e5a3f0f7635d00f49b4150ee8f3570d6346c70ce8c8fc0ce706bd0ca42c5e0c51f0e90c16fa1b0c0b7fb90bfa4df60badf40d0ba8a93e0b81e4470b7d1f170b39e2650b14f6d90b09c8170aa9415f0a4f8d5a09f3a98b09d1cbb00983d09309380fd408c457f108af03340891d3ec0863fbfc0800c97f0752c6750744141306f20f9f06d3b6a9065dc0c1063f2fa105bbb0bd05b2248e0587632c055d85100559d88404c274a20484cc9b0419ea11030af68902dad54b02d6b59702608f5601fd467d01c0a2e70121093500e66cc300e3454100d383ff0076f4040066647a006590fa001663120013caee0003a093
  | 7, 1 => 0x221c6cc021944118214cb835214c601e210ff91e20b88aaf2014f6c61f7e3e631e8327411e3e88b51e2997161e0e51b91dd253aa1dc793901dadbd1f1d29b4671ceaccc41caf01861c6a61181c5fdd8f1c1b4f211b0398801b02b2151acee2f11a7c3e521a64ce491a3904971a2fb73819f6988819b27fe019a37236195bc1fb193520121907633c19011df9187e5376184ad0d417e67a6017e080f017c4581e1720c06616bd0a59166030cc165ad6cc15fee91515418abf14ff5b6014af4fe214acddbc149c24eb146ac20b143549a9142c3a5b141844ef1396758c134c44e7133efebf12f0a6e212e2719812c0440d124acf1412373fbc12244500120d0f3e
  | 7, 2 => 0x328181fc3239526b321b92e731f4d6f431c618b530e893b330bc8543304e970a30427d503000cc942fee56932f3605002f1646cc2eaf13892ea2529b2e54f4a02e2af0ab2daf0cc52d2ef6242cc663a72c9c7e462c90c3832c6d3bcb2c5edd722c4acb402c21148f2bbf38c12ba14e5f2b3f02d92affe2af2ae907422ad4a25c2ab564ee2a8b34702a6042412a396cea29bb27ce29519a2028e734462890f66027e39002279ef9052763fe5f2763609f27612f0a26c7c58d269fd175263a0d0626046e40258c09fc25879043252bac0a25031c8a25018efc247873282465667b244f18fe241bded5240481082398168022f79af422b6e41b22976865225eb2ef
  | 7, 3 => 0x4589d37445341eb344f1f74244bfff0944b4d04744828f8a439188fe4324cc17428bfec1427382b7421dfd1941fcdb6b4154ef5241353852412f3f7f4128b85840f555e2403ab2a2400fab323fd77e7f3f50c0933f472f2e3ece0e933e64f3fa3e37de0c3e19e1073e02b9c43da1925e3d971bcb3d6d90453d46296d3d39331c3c1381c03bdd40a63afd72ea3abc1a4c3a98b8af3a87e91e3a542d0339eb461d39db945138fc011e38ae67c738684eb9383f350d37ed8090378cebf6376e6399373a6180372a0301369312473675ac153638a001354254953501054b349c32e333ef508433eead6533ad4302339d2cfd335a973e3315346132ef4f8132ad3064
  | 7, 4 => 0x537b981c532dee84529265b75205269551b5014851a5f80d516f604e50d7ac8050c39b6d50bdd60f506e1bf9501e1f455014689250145d9c500991ba4f9f42ad4f746b474f3eae134f25f3274e9f521f4ddf64444d77ae3e4d099d6b4cc298d04c6ab4684c56c0dd4be247ec4bd606374bb8176e4bad496e4b8939094b7b800a4b6ef1854b5ae9c44b4903c74b1aeb704a9e4dc54a6fee9c4a4e736549f3618549760394496ad4d249432ed849142b4f490f020548eba98648d1af4748ce69e548471d1648404e56480f745047f67d0e47f4ffc147c5c90a47bb4e75479db1304786bd424766f004472628a846ccef2a46b8ecfa46a69d5b465620a445b42704
  | 7, 5 => 0x639367c0635eaffa633afe7f632d2c436310e5846310ce0162f9466b61e6295461c56d4a61bf2c796142a86460d8711c60c95e0e609f99ef60516d925fcacb4b5fc674655f8fb3395f6e7bd95f6c8d035f5dfcb25f57bf115f312d7f5f0bf8695ee1b02f5e2745f25e0283845dce195b5da1eeea5d81b6995d3e28165d1d49095ca815a85bc1c96e5b5bdba75b0c3e735af9b9cd5acaf7bb5a7c5bdc59ed3ecd59e6785759e41b6359b2f5d35926e5ae589b46975867447e57bfedd657bb222d577cac4657725e56575f593c571c0e96565a280c55e5f96d55cf86e755c657515551201e54ac58c254907275542b245f541a9cfa53fd4ea65391adec538e5d68
  | 7, 6 => 0x73bb6831738dcc5f735dacb97318b350729fed68721356e97203e08171643149715feca870e28eb7707823f77016c77e7009e0f66f35f92e6eca2b486eb3647f6e4da1236e13287e6e1219f96e0c35176de45cc86dcc333c6d80bd476d53d52f6d2a7df46d035f566cf2dada6ce4cf136cb77e486c2c8a2c6bbd773c6bb2e8026b8f3b136b07e0e56af397156af070dc6ad0a6816a9d04e66a91573a6a5d6d8d69fa57be69c2e9c069982383695fc0e7694e8615686e0eae684d5acb67daed8f6760805466b227d966a7d9e96605d96865a1aa9e658526696546fc19653b971b6504efe464e4a61b6494b5b0647e4f7463e7e75063e0daa363d7187c63c728f9
  | 7, 7 => 0x84f40bf7841fad3d840328a083d55b4e83c1538f83b3d10983adc45383ad7fec83abaf398395fa12838348b9835b16b582af4aea824ec70381f6410c81ccab4781c944778159c9f081287f5180e1b548809b5ed7806bd0107fb9bcc77f7acd587f0ab6a87eed36297e2b04607dc6b32f7d62cb4d7cfd474b7c0e26227bf0e1537b92d5907afae88b7a36419879e783ce79789812791e169b786f4539784dcf2d784437a37842c007782a9b9878273e6277ecd19d77dab3ce77d5e44377befed677a74dff778c08a27746b965772b7408771bb92a771a35a976c95b7476ba1dcf75f9ddf475f169c575eb62dc75b65fd375b2629175904a587480cfe874650842
  | 7, 8 => 0x98825a899843f8449805368397e363aa979656a2978427f597448f8d97332a1497058daa966a7ec49630b4ed961fefa2960465df95fee2679567fe2395260585949cb6d3948a1205943093a2938c4e499386c3859334d6a19250cf149240c041918535209151415f9107ae2d90fb7e4b90b207da900b39ac8faee49f8f7a8f178f7a84218ec310da8e6a9e758e69880e8dfa9e6e8df3f5888deb1aab8d9ed34a8d6a1a8a8cea5a3a8ce629d58c939ae38c5bedf68c53eb798c1da04f8b1e129a8acb3b1d8a6f722c89f8786489b499ea895246698907f28588dac3a987ffda0c87ef607b87d213db87cf0516875bae16874096ad8658a74c85a3ed95858d57f8
  | 7, 9 => 0xac2c6002ac185791abe58abcab8c3860ab5de81dab52d8f7ab3ab488ab1a4f76ab117aa0ab00f988aafcea8daa7ec95eaa781ec0aa3b8cf8aa1d5a1ca9bafbb2a9b28841a8e56c26a890d603a872fa8ea80be5f2a7ad08ffa7a34756a776870ba6802427a66f1609a659c14ca64f4780a628a402a610798ba5c41861a541f90ca486c9fca3dc40b8a3d0fcc8a3af0e4da345b2d6a319f9e6a255624fa20d4196a20951b7a1ec7f24a15a5326a11191f4a026bf4fa01b88d49fc969229f4b0f349e9f54039e8fae4b9e0089cc9d65f69e9d1ccf2c9cbf52919ca44e9b9c54ffba9c06bc5f9b7a92549afed0ac9a9497b89a19798f9a0e4acd99ffa31e98c4220c
  | 7, 10 => 0xbe2a3a58bdf67486bda6d551bd54cf65bc76fd54bc3281f6bc180b75bc1668babb744ca7bb22517abad38781ba92e96cba3d9ccfba23c616b8fb9d58b804af12b777c4cfb74bd044b73af671b70e004bb6bbdeffb69361a9b678c9cab6620455b65b4a65b62f9bfdb6232706b6200b91b5f12616b496adb4b46c7d36b448aea4b3ded1f5b39c7094b398956eb2dc8055b2c0a3a0b2998481b2754e97b2506c9cb24175dab173051db16a0706b1650387b13da4bfb0dd1025b0747da8b03607c1b01b55ccaf966b0caf6d52c2af44ccefaee6cad0aec08c48aeab20e1ae929915ae46bcf3ad87e9d2ad85d426ad4a834daca07d09ac954e47ac52b293ac4af598
  | 7, 11 => 0xcaf37c9aca6a390fca314a43ca043aa5ca01f5a0c9df8cbfc95e316cc92fcd1bc91bed65c8bc9a67c8a872edc86e190ac83e3575c822b352c81bdad2c7bf2e41c7a5d554c76cd16fc6c1d49bc6af9efbc6a3567dc653f241c6454784c63a18c2c5bcbad1c5bb2290c5734682c56497b8c53766f3c526a1a9c4dd5980c4d6d259c49de94bc473b8cdc458e58ac4529e39c3780ea7c374aec6c3600df0c2ed5498c2931cfdc2836af4c2408d2ac1d329cac18604b2c16ce0f6c151d37ac14fac5fc124028bc11baa46c106b646c0dd8786c0974a05c08ea5d6c0147a6cbff642c5bfc19bc1bf9f4a40bf96f89dbf6b8354bf5a0d45bf458398bf2e94b3be7218cd
  | 7, 12 => 0xd994136ed9747152d90a68e1d8bb9b82d85bfd9ed7874384d74b9fccd6d47a9fd6aa6eaed692fa7dd633f60ad59032fad5669d3bd52aafa3d4f474f5d4a25d6ad40d082cd404650dd3ec0409d3cdb155d3b13f3bd3a4f701d39b3615d361e42fd354155cd317b4a8d2d98212d2c583e7d2a0df49d2863bcad24d6c20d218fcc4d1aa6d56d0d7dc28d06c82f9d048a15bd02b0a51d02833bad0100f4bcfd514a5cfb82fdbcf489faecf194fc1cefdb9a1ce8cb071ce860bb7ce6f4b48ce4c67c6ce07bc28cdf13a2ecd88a925cd7e1076cd3d5fe9cd241d95cd1e63bdcc7c83e6cc6abd50cc026b57cbf53717cba4970fcb909412cb77d926cb48cbdbcb0631c0
  | 7, 13 => 0xeafa1bbceae846f1ea10c129e9d2a346e96b6355e94fc49fe93fb4ede8b9d05fe86c532be83da145e7ff7344e7f9e7d9e7e12112e7a6c6a4e759c6e4e74256dbe6cb2dc4e64ef538e619fd63e5d3c32de58fb31fe575d4bfe565c8efe560858ce55666e4e53031e4e4e8e282e4d4099de3ed2915e3849698e38016cee362e40fe32b6ebce2d51d58e27d6bb2e1adf24de126981fe123dac1e0f770d9e0f0e582e068287be056ecece049e7b2dfa56737df0e1470ded9db51de338ed7de2a75ddde219390dda7b50cdd55e97fdcff0952dcd3cf97dcc2a131dc88f91adc8699b5dbef145fdb9571fcdb5dde68db1129d9da883d85d9f3d4e9d9ec8cf9d9c529f5
  | 7, 14 => 0xf8c4a614f82ee9e9f7e6eb49f7c9170cf798858af75b0d17f72cb833f7117d13f70bc6baf6ec2441f69a8615f6819ca5f62d47bff6220584f5c170eaf5bd2944f574474bf55246cef49fb52cf494a606f490a8b8f47c8197f46d3991f45fc54ff43eb79cf42bc336f3989f64f37d5a07f2d1b4b1f2917517f1fdc921f1ccf2f3f1c2e129f19d3487f19517eaf180fe26f0b53a11f0b17957f09ba2f8f0980234f003e6a9efed1a32efdaa42def2a0340ef2681aaef03871eeeaaf374ee617741ee5c41c7ee4952d2ee0e582cee090659edfcf8b4edb1d2a7eda871bfed852cc0ed555438ed33df06ecf6e7ddecf3a5d0ec5bc6f5ebfb74ccebcdba36eb1c1147
  | 7, 15 => 0xffd52eb8ff8e3074feda9194fed1a9d9feb4affffe4105c2fe3e28e3fe0f0de1fdafad56fd53c1b1fd501df9fd2cc536fd145395fce83ad3fccc309cfc97c4a3fbdf11d5fb5b1408fb5af1a9fb4a58f8fb3a3c78fad80a0ffa7ade33fa777575fa2780ecf9a1fff3f940df68
  | 8, 0 => 0x194af0fa191da05119056fde1895a00017beeb9216fa6d0e168f19c116864f0b166637bb165c071915c9f8f415bea2f31526407d1435e5a913a6f52f12afea601203cd3d11337061100ddd37100673930fd78a7a0fccaf800ebc67fb0e9f1ec40e4ac8b90dea341f0dd52f760d82bce40b1b9e2c0b0609310af405bf0a944c7d0a7c280e0a5094c20a1fa6d609d68ccf09bf261d09b19a350985763109362f25090539cd0803676207db97c807c4f17b0674480d05dedabf05cadbbe04d9263804cbd7cb0449746d0424380104016ee3037eba8d029f3d030262d47702364b0c01dbcf0801b074500177affb011ae94c00ebb03300e490f20066647a0028e6e6
  | 8, 1 => 0x2ee480802ecb0af82e8161812e591a172dc2dfc42db352fc2d0eeffb2c54b4db2b6edaf12b61d0852a6313172a2fc9032a134ad929cf5f9a29c14690299e18fb29961c032946da27292cd5a028e43b1e28c93b4a2763fe5f26f7bebc26b675c326404a90263c19f42603f20d25d8f38525b281e725ad0e8c254a64ef24ad4d7724582c84241156fd2406283b23c8f7f1234f5f79231e9d212301d1c922a83ace211ed87820e76f1520caa2101f1de2f31eec3c9b1e995aee1dedaf2f1dde28381dc9027c1d941fde1d6cc1251d4ba48b1cca14431c75e67e1c4e46341bfa5e071b87837d1b5837d81b3c53961aea0a4d1a8a871e1a69146e19cec22119a1e116
  | 8, 2 => 0x462e36a14603968e4575e0da455186bb454ab35b4518904744fac7644464ac9d43007ac4428905764273a13c426ce242422334834210a9cf41bedf3841af37b4416b83fa41579f7d40fbaa5140fa4d0f40bb7374404f1c0b3ff68f7c3f9f9cd63eaffdf93ea9d6383e8e344a3e70b6583d5b38783d421e443c82caf53c1a0eb13bef7fd43b7a38d33b1380523ab903833a93fdb63a5d6d8d3958a0f338b5980338475d9f37af9cee379bce51378e462f37839df3375cae67373450f136b8da2f368ed37d36749073360b263135d682b23562c8a73517af45340a2dc333eafd3e3380ffa7326090e231e4c1ee316d48f430f503c1303d10c4302c15b82f34f8b3
  | 8, 3 => 0x5ce8c23e5cdd937c5cd9d4965ccd19515c746d025c435a695b104e755b0571925ad971495abc8ed05ab1743c5a659f5158e90c7558d9d41758cd413d58afec95586cdc5d5843cc1457f54e3457a264895783654a5709eed656f6dacc56eedb8a562eb61155eec6f4555817c95509264154faa4b653af9a6d53a138d5536d36bc5305d9c752f4ce4052d9dbb352c7434052c2d7205288adbf51e8ca485169f3c25164aedd5146eedb50a5f51e50a438ce4fd860234f5e5f244f2f27f34ef8d9b44d654bd94d1f0d0a4c976bcf4c8095824c3c1ed24b8bd0864b7de2204b31801849e3d24e49749549493fdda9479eb2bf4732c7a14714695646be8d73466ebc01
  | 8, 4 => 0x72991b0a7124643070c1f146709f29e06ffb47d66ff842d26fdeeb236f47afdd6efb5b9c6ecbe70b6e9f6f316def1a866ddf9bf86db13d6a6d7021b16cf2f4b66ce1db266be59fe46ba28d866b6945db6b4ae0fa6adb2ea16a0030ca69c5140d6990f250698745fb696c7d4d6905f1de68cac95768745794686b79bd6822534b67fd978d670c27f9666135b4661c891c65a9e554657e3cb1653f837664fe0ced63e0daa363ce40ab63be5309636c4ec0632cf8986311418362ec7d2c62e4a8246298b1d1627e9f37621093cc619d587e61693307615fcb7161437d3a613a555660de9ed76067bfc35f4adbd55f0070025ec4e5225ec0a0d45df503545dce195b
  | 8, 5 => 0x89b41fc08955c91a887fc3178836d17687d44ae6878f7c00873abcfc8679d8ee85ac8cf985618e778552cf1785096e7584c9034d848e733984833e2e84554d618245fc6c81a96b4a81825f16815d8ac980761e00805cdfa17fd0a08c7f85e4ba7f4c37c27f3ab4d37f3218677f07cb617ed6088b7c5139427bf5a68f7be224367ba151157b71e4607b1e6e777b0689127a915ed17a73dcc579fa243b79eac4a479bacece796de2c778bbf1df789c2ad67885f9ca781bbe8877b1e1af775fe21d7703944876f5200b7656ba3b75df2cbd75835276757c98e97546e97a7432ac4a73f2d57473d6544573c806ee739aba4d73881af17356ee6e733ab4027304fa8a
  | 8, 6 => 0x9d5b548d9cbba7049c702a6a9c43ba019b8e60b89af4a6149ac5a49b9a24df759a1ae87b99e605dd99a889eb99714ea498a02c33989e38da988a940b9856c76d981aecec980b9786975388aa973ed5bb971b78fa971576b396215a7395f6170295cf9faa95beaa3695bd160095a8cac1958eb8279575775e94679700946101d89415222e93b48d9492e93b1e92b76c1d925f47ca925af4c592358d3092271bc392251e7691eed444916cbbed90bb5efa904481bd903fd50c8fedac6c8fe26d8f8ed83cbc8e158a828dcdc0d78d8d8c8c8d7050208cf5db518cd13e4f8ca08ee28b485b348af1f70b8af104c38acae67e8a80765f8a59084f8a3c1a1e8a31c075
  | 8, 7 => 0xb359fd8cb295fdaab24acdc3b1fbc708b1b9b89cb1835a13b12b8a76b0e519a9b0ba412eb07cfb78af8570ebaec60e88ae2e8767ae13f666adb40031ad45c27dad3efc7bace824dbace009d8acdaefa1ac905a35aba938e9aacf6c60aaab0016aaaa1b96a9dcb0daa9167427a8f87ef0a854886da850758ba8117547a7bf70fea7b45779a7a3524ca787170ba7325707a6c36e48a69ea38aa615137aa6132c8fa5979a20a5740083a54897d8a4219285a3bc95ada2856c09a22ad984a1f93924a1dd5d1fa1adb17fa0f9be8ca0db72d1a0a4cdc6a0580e3aa02f27bea01ea369a011c4b79fdffdca9f7083209e7fde839e6b37349e172e6f9d99e6009d88b8ae
  | 8, 8 => 0xd127475fd0a58c92cf7e006acf2bfc21cf1ff9efcd75390ecd087d4bcb9ed109cb56f0a8cb4cccc0caea6e3dcad798a1cacc134fc88e04d1c8056c20c78ef939c74fc98cc749d4ecc6c4a684c6a0e381c65b5b62c4fea445c4c3a943c3c94e1ec3106de0c28895cfc2838668c25b793ec25ad60cc24a4dcbc1da9248c1c7c6d9c1a17268c1162fb5c0ddd9c7c0b1d38bc036677ebffa6377bf932072bf203be4bf043721beaa9bedbd29a123bc6ee0c6bbec2fc5bbe65413bb949814bb73ec4ebb31b7f4baf6b536bac7e909ba84f501b94a71c2b917cd8fb91526ddb8d96746b8c5c946b7d91c3db6c6f64cb5f3d32ab54ee1f2b5416367b4cd11d0b36f1e86
  | 8, 9 => 0xe923b1c4e90c618ae815afe5e7b46f4be7919837e646e807e6156434e54a75efe548998ee5439b84e4f1973be4ee52bee474394ae3db6be9e39c45fae387b90ae2b31bb3e2ae8a03e15f5fa9e096dc3fe02ff8c6dffc3c88dff6d8e6dfeb0891dfbe34bfdf995cf2df7e4a35df632782df40a40bdf333469def13f23deea97d0ded08536de410a85de2301cddd836026dcdb46dbdcc17b12dc0897e0dbed6b78db9cc1d4db1011a3da3bba91da1f979ad9ce1a0cd98b05fad9695b84d92ff8bdd92f797bd8a178c2d85ec19bd7575791d744e4e4d7202886d6f86189d6ae1703d6755d41d5785759d5735d78d564cd27d512c8ded4950c5cd3360f72d12c9509
  | 8, 10 => 0xff4ee851ff42f187ff1600c5ff12e046fe1aa226fe0f0de1fd1bfcc8fcfd74c7fc959272fbd7cab9fbb7c077fb8c9ad2fb4c7a98faea3f8cfae06f9dfaa33a0cfa8ae9a3fa6270ccfa5cdbbbfa3b72c5fa15893bf9305a69f874fe18f7705476f7071055f701f7aaf65a6128f5fca222f589f083f5596c0df4ea3e47f3f7ad9df3b5534ff3a65cd3f2d80fa1f1d02b41f19d3487f198e4bbf1585dc2f0cb414af0ca0198f09436ceefced22eef8f5aa1ef56e089ef228e9eee43f5cfee41d0e4ee40ed3bed4cb68ced407379ed1a26b6ec02065ceb937f53e9c238a6e9b0e5b2e98d012ee945017f
  | 9, 0 => 0xf98822def7e6f7f4f1b3c92fe77c9626dec9a6b6c56e85b2c2f82f95b46c7d36aa83b7fa904481bd7be7163e7b9511f56992b6f763e0daa3475dbbe83f2081f13dd5d1c136c21e2331caa44b30be633519d9378513753dcd0542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x1c0315043000008160095301001c03148030187095600c540100180204953010009c600c530100180410c5300
  | 6, 0 => 0xa600c5301000002008120100181600c530100000600c52000000a600c530100180460c530100118600c5301000dd600c53010001e600c53010001e600c53010000061081201001c03144130100180058c5301000992001430100000600c5200001d4600c5301001c031406301000000000000300000650812010000005880201001c0164c030100000600c5200000c1600c5301001c03140630100118620c530100000600c5200000003148120100180620c530100180650c530100180058c530100180058c5301001c031414301
  | 6, 1 => 0x95600c530100180058c5301000000000000400180048c5301001d4600c53010000a600c530100095600c530100040164c030100180650c530100180460c530100180048c53010000a600c5301001c03140630100000360812010001e600c530100180460c5301000000488020100194620c530100000600c5200000003150420000040164c03010001e600c5301001d4600c530100180058c530100180620c5301000126009530100180654c530100180048c530100180048c53010000a6009530100000600c520000180028c5301
  | 6, 2 => 0x1000006014920000180650c5301001c0314143010001e600c5301001806049530100000600c52000000000000002000000000000200095600c5301001d92001430100000601492000000020414201001c0164c0301001804609530100000600c520000000204952010000060149200001c031414301000816009530100081600c53010009d600c530100180624c530100180650c530100194600c530100101600c530100014600c5301001c03141430100040164c0301000004648020100095600c530100000410c5200
  | 6, 3 => 0x6600953010011d600c53010000020002201001c031406301001c03140630100000654802010000a600c53010000020014201000004608120100000000000020000030080201001d5600c53010000020095201000002001420100180620c530100188600c53010000000000002000000000000300040164c0301001d831495301001c0164c0301000c06009530100000600c520000180048c530100000001091050000a600c53010000000109105001c0164c03010000060149200001c0164c030100180460c53010000000000002
  | 6, 4 => 0x3881201001c02541530100095600c5301000000188020100180464c530100180054c530100000600c5200001d4600c5301001d4600c530100000600c5200000c56009530100180620c53010000e6009530100000000000020001e60095301
  | 7, 0 => 0x3140e2010000000000002000000000000200000320c9201000000000000400000000000050000031414201000000000a10000000621012010000000000000000000000000000000164c0201000003000a201000000000e1000000031406201000003601520100000000c51000000000000002000000000a10000000000000080000000000001000000000000800000204c52010000000149100000000000610000000000000010000003814201000000000a101000000000000600000164c020100000000000080000000000007
  | 7, 1 => 0x3049520100000000000020000005881201000000000000600000000000020000000000002000006540220100000000000020000000000002000000000000800000000000050000042109201000000580a201000000000000200000000000040000000012100000006550820100000000c01000000000000006000006540220100000059012010000030012201000000281220100000000c510000000000000010000000000006000000000000000000000000050000010440201000000000000600000000000000000000012100
  | 7, 2 => 0x2000000581220100000000000020000000000006000006210120100000000000010000020014201000000000000200000000000010000030414201000000080a2010000000000005000004648020100000600c52000000036484201000000000000200000001091050000000000008000000000000800000600c5201000000010410000000000000040000046095201000000580a20100000000000010000000000000000006508120100000000000020000000104100000000000000200000000000060000001812201
  | 7, 3 => 0x84101000000000000000000600c52010000000000006000000014910000000620c52010000000000004000003600620100000000021010000000000006000003141620100000600c520100000650c1201000003000220100000600c5201000000000000800000000c010000000000021000000000000006000004608120100000008122010000000000005000001044020100000000000060000000000006000000000000800000600c520100000000000070000000000008000004644020100000000000060000000000004
  | 7, 4 => 0x6000000000000100000104952010000000000004000000000000600000000000060000002806201000000000000600000000000040000000104100000000000000000000611012010000036402201000000000000200000600c5201000000000000200000068c0201000000000000200000600c5201000006108120100000600c520100000000000000000000149100000000000000800000000000050000000000002000000000a10100000000000050000000000000000000000000400000600c52000000000000004
  | 7, 5 => 0x381220100000600c5201000000000000600000610812010000000000000000002108520100000000000060000030006201000000000000600000304c02010000065484201000000000610000000104142010000036440201000000181220100000421092010000000000006000000000000600000460c5201000000380a2010000000000008000003000a20100000460412010000000000008000000000000600000360412010000046095201000000000000800000460c92010000000149100000000000000500000600c5201
  | 7, 6 => 0x360062010000000000008000000489520100000364022010000000000004000000000000200000320c92010000000000001000006310120100000000c5100000000000000800000048c5201000000000000000000068c520100000068c520100000000000020000000000002000003601520100000655082010000026041201000000000000600000028952010000060016201000000000000500000000c01000000000000006000000000000200000600952010000000000006000000000e100000000000000400000028c5201
  | 7, 7 => 0x10000003802201000000000000400000300952010000002895201000000281420100000164c02000000030015201000000580a2010000000000005000000000210000000600c520100000018022010000000000002000000689520100000314c4201000000000000000000001091050000000000002000000010410000000000000080000000000006000000000000800000000000000000046041201000000281220100000000000010000040101201000000080a201000004350c20100000000000080000000000009
  | 7, 8 => 0x108100000006210120100000000000020000031402201000006540220100000048952010000002901201000003001620100000300142010000002814201000000000000000000000000060000046480201000000000210000000000000040000060016201000000581220100000260412010000036484201000000600e201000000010410000000000000080000000000005000006009520100000620c5201000000000000200000620c5201000000000000800000460952010000000000008000001640e2010000000000004
  | 7, 9 => 0x951010000000108100000000000000500000000000050000006406201000000000000400000000000060000030002201000000000000100000600c52010000002814201000000280620100000028812010000000000002000000490120100000600c5201000000000000600000600c5201000000481420100000164c02010000026414201000000000000600000600c52000000046440201000006310120100000000000010000000000006000000000000500000008952010000000000008000000000000100000008c5201
  | 7, 10 => 0x80000000006100000000000e100000000481420100000058022010000000000001000000500220100000000c0100000000000000800000028c5201000000000000600000000000080000000000002000000000000200000460c52010000003806201000000000610000000000c010000000460c5201000000000000500000304c020100000421092010000020412201000000089520100000028142010000000000002000000000000500000054022010000060095201000000380a201000000000000600000000c0100
  | 7, 11 => 0x600000300062010000000000006000000000000400000304c02010000000000006000003141220100000000000060000000000000000003644020100000000c510000000000000040000000000006000000000000500000460c5201000006210120000000600952010000000000005000000000000200000600c520100000600c52010000000012100000003604120100000600c5201000000010810000000360812010000031406201000000000000000000314062010000000000006000003140a2010000000000004
  | 7, 12 => 0x3650420100000654c82010000000002100000003608120100000600c520000000068c52010000003815201000000000000500000620c5201000000580a2010000000000006000000000000500000000000050000000000000000000189520100000000000020000030402201000000181520100000360152010000000000004000004608120100000000000080000000000002000000000000400000610812010000000000002000000000210000000000000060000060095201000000000000100000000000010000000000006
  | 7, 13 => 0x600c520000000600c5201000006500a201000000000000200000000000020000031495201000000000000600000464c5201000000580e201000000381420100000054c52010000000000008000003600620100000360062010000065480201000003004120100000000000020000000000008000000000000100000000000050000000000006000003640220100000058062010000000000006000000000000600000018142010000000000008000000000000600000000c5100000000389520100000000000060000000000005
  | 7, 14 => 0x8000000000e10000000620c52010000030406201000000000000800000650c520100000000000000000030040201000000080e201000004150420100000460552010000000000006000003640220100000000000080000000149100000000000000200000058c520100000600c520100000058c520100000600c5201000000000610000000001081000000031414201000002008120100000000021000000000000005000000000000200000000000010000000000008000000000000800000460c92010000000806201
  | 7, 15 => 0x6000003000a2010000000000000000000000000600000000000040000000000008000000000000400000314c1201000000000000800000320c9201000002008120100000600c5201000000000000600000600c5201000000000000600000000000060000000000005000000000e100000000000000200000000c510000000000000020000036015201000001040220100000631012010000000000005000000000000400000008c520100000038c12010000000000006000000000000000000000000060000000000000
  | 7, 16 => 0x200000300122010000040414201000000000000600000600c520100000000000060000000000006000000000210000000000000050000000000006000001044020100000000000060000000000005000000000000200000000000060000000000006000000380620100000460c520100000000c010000000404952010000065041201000003000a20100000000000040000065508201000000000a10000000460952010000065402201000000281220100000000c5100000004608120100000000000040000000000001
  | 7, 17 => 0x6110120100000600c5201000000000000000000600c52010000000002100000006014920000000460952010000000000005000003001620100000000000010000000000006000000384120100000464402010000000000005000000000a100000000080a20100000621012010000000000006000002041420100000058c1201000000000000200000000000050000046480201000001040620100000000000080000036484201000000000a10000000001041000000031406201000003000a20100000611012010000020495201
  | 7, 18 => 0x811010000000000004000000000000500000650c52010000000000004000003600620100000000000020000000000002000000000000600000654842010000031414201000000080e201000000000000600000000c01000000004802201000000008010100000365042010000000000006000003608120100000000000010000000000006000006009520100000314952010000000000006000003144120100000600c52010000000002100000006500a2010000030002201000000280220100000600c52010000000000005
  | 7, 19 => 0x10810000000000000010000005841201000000280e20100000300402010000041504201000004605520100000000000040000061101201000003644020100000364022010000000000005000000000000800000600c52010000000006100000000000000800000068c020100000600c5201000000000000800000360412010000000816201000000280620100000000000050000060495201000000000a10000000600c5201000000000000400000000000070000000149100000000000000100000304c02010000000109105
  | 7, 20 => 0x68c5201000006548420100000018122010000000000001000000600a201000000000000000000000000010000001812201000000000000200000028c52010000000000006000000000e10000000460c520100000460c5201000000380a201000000000a1000000046041201000000000000600000460952010000000000002000000000000000000401012010000000080101000000281220100000610812010000000000004000000000610000000000000060000030006201000000280620100000304c02010000000000006
  | 7, 21 => 0x21010000000000005000000080620100000654c520100000048c520100000600c5201000003000a20100000048c520100000000000060000000000006000000000000600000058062010000036041201000002604120100000300952010000000000005000000080e20100000000c51000000000000006000003640220100000028c520100000200812010000000000005000000000000200000028c520100000038122010000000000005000000000000400000000121000000021085201000000000000100000604c5201
  | 7, 22 => 0x6000000000000600000058c5201000000000000000000620c52010000000000002000006500a20100000000000060000000000001000000000000400000600c52000000030012201000000080e2010000000000006000000281620100000401012010000000000006000004350c2010000002895201000000000000100000264142010000000000002000000000000600000104402010000036006201000000000000100000000000010000002815201000006510120100000000000060000000000005000000580e201
  | 7, 23 => 0x600c520100000000000050000026414201000001640e201000000089520100000164c02010000000000006000000000000500000000000050000063101201000000000000200000300952010000000108100000000000000400000000000000000000000006000000000000600000008c520100000048952010000000000006000000000000100000000000000000030016201000000580a201000000281420100000654802010000000000006000000000000600000314c42010000004815201000000689520100000314c4201
  | 7, 24 => 0x6000000000000600000600952010000000000002000000000000800000000000020000000000002000000000a10000000000000040000000000008000000000000200000610812010000000000006000000000000500000001491000000065402201000003010120100000000000020000000000006000000000000200000058062010000030014201000000080a2010000060016201000000000000200000000000040000005812201000000600e20100000600c5201000000481420100000000000040000036440201
  | 7, 25 => 0x42109201000002540220100000300142010000000000001000003041220100000654c82010000000816201000000000000400000000000050000000000002000000000a1000000000012100000000000000000000600c520100000000000040000000000002000000380620100000000000090000000000001000003008120100000460c5201000000000000200000000021010000006895201000000014910000000000000040000000812201000000000000800000028c1201000000000000000000164c02010000065402201
  | 7, 26 => 0x460412010000000000004000004609520100000000000020000000000006000000000000200000314c02010000042149200000000389520100000000000080000000000006000000280620100000404022010000000000005000000000000600000050022010000061101201000000000000400000000c010000000600c5201000000000000000000068c0201000000189520100000460812010000000012100000000000000800000600c52010000000000004000000000000600000314062010000000000004000000000a100
  | 7, 27 => 0x284120100000264142010000005002201000000580620100000028c52010000046081201000000381220100000600c520100000000000040000002895201000000000000600000000000010000036504201000002108520100000654c82010000036081201000000000000500000314952010000000000005000000001210000000650c5201000000000000500000000000020000001812201000000000000800000000000080000000000006000002040220100000460c5201000000380a20100000000000000000000000008
  | 7, 28 => 0x20000000002101000000190120100000001041000000004841201000000181420100000000000080000000000008000000000000600000000000020000003895201000000000000200000048c520100000000000060000000000002000000000000200000000021000000000000002000000014910000000620c52010000000000002000000580e20100000620c5201000000000000600000000000060000026041201000000000000000000028142010000036006201000000189520100000000000050000065480201
  | 7, 29 => 0x600000460c920100000314c420100000000000090000000000006000002040620100000000061000000000109105000006500a20100000600c520000000620c52010000000000006000000000a101000003149520100000314952010000000000008000000390120100000000000080000030040201000004150420100000038142010000046055201000000014910000000401012010000036402201000004350c20100000058c520100000600c520100000360062010000061101200000003140220100000164c0201
  | 7, 30 => 0x2008120100000624c520100000000000000000025415201000000600e20100000000000040000000000000000006500a2010000000000006000000000000000000600c520100000650c5201000001640e201000006210120100000650c52010000001814201000000000000800000404c52010000000002101000000000000400000038812010000031414201000000000000200000314142010000000000002000000000000600000600c5200
  | 8, 0 => 0x50000000000006000000000e101000000000000600000001011010000000000001000000008510100000000000010000000000001000000000e10100000000000060000000000000000000000000500000000000060000000149100000000000000200000000000080000000000006000000000610100000000c5101000000004010100000000021010000000000004000000000000100000000000050000000095101000000000000400000000c410100000001011010000000000006000000000a1010000000002101
  | 8, 1 => 0x80000000000005000000000e101000000009510100000000121000000000000001000000000e101000000000000600000000000060000000000001000000000000000000000801010000000006101000000000000200000000c01010000000006101000000000a1000000000000001000000010810100000000c5101000000004110100000000000060000000000005000000004110100000000c510100000000c5101000000000000000000000000060000000000008000000001210100000000c01000000000000005
  | 8, 2 => 0xa10100000000c0101000000000a10100000000000080000000014101000000001510100000000000000000000000006000000010c10100000000000010000000000004000000000000100000000c51010000000095101000000000a10100000000c01010000000016101000000000610100000000000000000000014101000000000210000000000c51010000000101101000000000210000000000000000000000000006000000000000400000000000010000000000000000000010910100000000000050000000000000
  | 8, 3 => 0x21010000000016101000000000610000000001051010000000000000000000010410100000000000080000000016101000000000000000000000000000000000014101000000000000100000000121010000000000004000000001210100000000000050000000000002000000000000600000000811010000000000004000000000000500000000000000000000000000000000010010100000000000060000000000002000000001610100000000d510100000000c0101000000009510100000000021010000000002101
  | 8, 4 => 0x6000000000e1010000000000000000000000000600000000000060000000000008000000000a10000000000c510000000000951010000000000002000000000000800000000c1101000000000000400000000061010000000002101000000004010100000000000000000000000000000000000000200000000000020000000002101000000000000000000000141010000000000000000000000e100000000000000500000000c010100000000c11010000000149100000000000a1010000000095101
  | 8, 5 => 0x200000000c010100000000121010000000000006000000000e1010000000000005000000000000600000000000000000000000000000000000000100000000021010000000000005000000010410000000000c51010000000000005000000004110100000000061010000000000005000000000000600000000c510100000000c91010000000000002000000000000100000000c010000000000000080000000000000000000000000000000000121000000000000006000000000e10100000000000080000000000008
  | 8, 6 => 0xc5101000000000a10100000000000080000000085101000000000000000000000000020000000000005000000000000000000000c510100000000000050000000002100000000000610100000000951010000000101101000000000000600000000d51010000000000001000000000e1010000000000002000000000000600000000841010000000000002000000000e10100000000c51010000000081101000000009510100000000061010000000006101000000000000000000000c0101000000000000600000000c0101
  | 8, 7 => 0xc0101000000000a1010000000000001000000000e1010000000014101000000000000600000000161010000000115101000000000000800000000000020000000000008000000000000000000000d5101000000000e101000000000000600000000121010000000002101000000000000500000000000010000000108101000000000000000000000021010000000000006000000014910000000000151010000000000005000000000000400000000141010000000006101000000000000500000000000050000000000005
  | 8, 8 => 0x6000000000e10000000000c01010000000000008000000000000800000000000080000000000008000000000000600000000000010000000101100000000009510100000000951010000000006100000000010c10100000000c01010000000016101000000001210100000000c91010000000000000000000000000100000001051010000000000008000000001610100000000000050000000105101000000000000800000000951010000000080101000000010110100000000c510100000000c01000000000000000
  | 8, 9 => 0xc010100000000121010000000000002000000000610100000000000010000000100101000000000000100000000c51000000000002100000000000000100000000161010000000002101000000000a1010000000000000000000000e10100000000c5100000000000000800000000000050000000000005000000000a10100000000c0100000000001610100000000c010100000000000020000000006101000000000a100000000000000800000000000010000000000005000000001410100000000000060000000014101
  | 8, 10 => 0x50000000000005000000010d101000000000210100000000000000000000000006000000000000600000000c11010000000000006000000000a10100000000000010000000000000000000001210100000000000000000000000000000000000000800000000811010000000104101000000000000000000000000050000000000000000000000a10100000000000000000000000000000000000210100000000000000000000000002000000001210100000000c010100000000c510100000000000060000000108101
  | 8, 11 => 0x60000000000000000000000000000000000c410100000000000080000000015101000000000a10000000000061010000000015101000000000e1000000000002101000000000000600000000c410100000000021010000000000002000000000e10100000000000080000000000008000000000610000000000000000000000006101000000000000100000000401010000000055101000000008410100000000c8101000000000000400000000401010000000000005000000000210000000000000010000000000004
  | 8, 12 => 0xc510100000000c51010000000000006000000000e1000000000000002000000009510100000000000060000000000000000000000e1000000000000002000000000e10100000000c8101000000001610100000000c5101000000000a101000000014910000000000061000000000115101000000000e1010000000006101000000000000100000000121000000000095101000000000000100000000c51000000000000002000000004110100000000000000000000000005000000000e10100000000c51010000000000000
  | 8, 13 => 0x200000000411010000000012100000000009510100000000c5101000000000e1010000000108101000000000a10100000000161010000000006101000000000000600000000c0101000000010110100000000c5100000000000000600000000000000000000000002000000000000400000000c51010000000016101000000010d1010000000006101000000010c101000000000e1010000000000001000000000000800000000c0100000000001210100000000c9101000000000000800000000000060000000000006
  | 8, 14 => 0x12101000000000000100000000000060000000016101000000000210000000000000040000000108101000000001210100000000000040000000149100000000000000800000000000060000000000005000000000000000000000d5101000000000a101000000000000100000000c0100000000001410100000000c5101000000000a101000000000a1010000000000008000000001610100000000811010000000012101000000001510100000000000000000000000006000000010910100000000000040000000006101
  | 8, 15 => 0x8000000005510100000000c8101000000001410100000000000000000000000001000000000000000000000000020000000016101000000000000600000000141010000000000001000000010d1010000000000006000000000a10100000000951010000000000004000000000000000000000141010000000081101000000000a10100000000000040000000095101000000010510100000000000000000000000002000000001210100000000021010000000000000000000000000200000000c010100000000c0101
  | 8, 16 => 0x121000000000000000000000000e1010000000000005000000000000600000000000060000000000000000000000000000000000000060000000000002000000000e10000000000c01000000000000008000000000a1000000000000002000000000000800000000c11010000000000002000000000000800000001081000000000006100000000000210100000000000080000000000006000000000210100000000c4101000000000000100000000000060000000000005000000000000500000000000010000000012101
  | 8, 17 => 0x1091010000000000005000000000e101000000000e10100000000000000000000002100000000000610100000000061010000000000005000000000610100000000000060000000000008000000000000000000000841010000000012101000000000a1010000000000001000000000000500000000c51010000000000000000000000000000000000061000000000115101000000000000600000000c51000000000000001000000000210100000000000000000000000006000000000a10100000000000000000000012101
  | 8, 18 => 0xc9101000000001410100000000000010000000000004000000000000200000000000020000000002101000000000000000000000951010000000104101000000000a10000000001491000000000000000000000009510100000000000040000000000002000000000a10100000000000080000000000000000000011510100000000851010000000000006000000000000000000000c01010000000085101000000000000600000000c510100000000c510100000000c5101000000000000000000000000060000000000006
  | 8, 19 => 0x6000000000000800000000801010000000002101000000000a100000000000a1010000000014101000000000000600000000000000000000016101000000001610100000000121010000000014101000000000e1000000000000008000000000000600000000c01010000000080101000000009510100000000c01010000000000000000000000610000000000121000000000081101000000009510100000000000000000000000000000000010c1010000000104101000000000a10100000000000080000000012101
  | 8, 20 => 0x8000000000000200000000121010000000000006000000001210100000000021010000000000006000000010010100000001091010000000014101000000000210100000000c01010000000000001000000000000000000000000000000000000005000000000a1010000000084101000000010810100000000c0101000000000000000000000c110100000000000050000000012100000000000610100000000951010000000012101000000000000800000000c51000000000000005000000000e1010000000084101
  | 8, 21 => 0x800000000000060000000000004000000000e1010000000000000000000000a101000000005510100000001001010000000055101000000000000200000000c810100000000000000000000012101000000000000600000001041010000000000004000000000000000000000000020000000006101000000000000800000000000080000000149100000000010d10100000000000000000000000008
  | 9, 0 => 0x10000000000001000000000000100000000000010000000000000000000000000100000000000010000000000001000000000000100000000000000000000000001000000000000100000000000000000000000001000000000000100000000000000000000000001000000000000100000000000000000000000001000000000000100000000000000000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_63 roots_63 8 s ws hint
  | 1 => checkCutEntry dom_95 roots_95 9 s ws hint
  | 2 => checkCutEntry dom_107 roots_107 6 s ws hint
  | 3 => checkCutEntry dom_31 roots_31 6 s ws hint
  | 4 => checkCutEntry dom_55 roots_55 6 s ws hint
  | 5 => checkCutEntry dom_111 roots_111 7 s ws hint
  | 6 => checkCutEntry dom_123 roots_123 7 s ws hint
  | 7 => checkCutEntry dom_79 roots_79 6 s ws hint
  | 8 => checkCutEntry dom_119 roots_119 7 s ws hint
  | 9 => checkCutEntry dom_87 roots_87 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_107 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_79 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_87 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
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
private theorem z5_48 : ∀ i, 48 ≤ i → i < 49 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 49 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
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
private theorem z6_352 : ∀ i, 352 ≤ i → i < 360 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 352 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 360 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160)))) (range_split (range_split (range_split z6_176 (range_split z6_192 z6_208)) (range_split z6_224 (range_split z6_240 z6_256))) (range_split (range_split z6_272 (range_split z6_288 z6_304)) (range_split z6_320 (range_split z6_336 z6_352)))))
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
private theorem z7_352 : ∀ i, 352 ≤ i → i < 368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_368 : ∀ i, 368 ≤ i → i < 384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_384 : ∀ i, 384 ≤ i → i < 400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_400 : ∀ i, 400 ≤ i → i < 416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_416 : ∀ i, 416 ≤ i → i < 432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_432 : ∀ i, 432 ≤ i → i < 448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_448 : ∀ i, 448 ≤ i → i < 464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_464 : ∀ i, 464 ≤ i → i < 480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_480 : ∀ i, 480 ≤ i → i < 496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_496 : ∀ i, 496 ≤ i → i < 512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_512 : ∀ i, 512 ≤ i → i < 528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_528 : ∀ i, 528 ≤ i → i < 544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_544 : ∀ i, 544 ≤ i → i < 560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_560 : ∀ i, 560 ≤ i → i < 576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_576 : ∀ i, 576 ≤ i → i < 592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_592 : ∀ i, 592 ≤ i → i < 608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_608 : ∀ i, 608 ≤ i → i < 624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_624 : ∀ i, 624 ≤ i → i < 640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_640 : ∀ i, 640 ≤ i → i < 656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_656 : ∀ i, 656 ≤ i → i < 672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_672 : ∀ i, 672 ≤ i → i < 688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_688 : ∀ i, 688 ≤ i → i < 704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_704 : ∀ i, 704 ≤ i → i < 720 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_720 : ∀ i, 720 ≤ i → i < 736 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_736 : ∀ i, 736 ≤ i → i < 752 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_752 : ∀ i, 752 ≤ i → i < 768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_768 : ∀ i, 768 ≤ i → i < 784 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_784 : ∀ i, 784 ≤ i → i < 800 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_800 : ∀ i, 800 ≤ i → i < 816 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_816 : ∀ i, 816 ≤ i → i < 832 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_832 : ∀ i, 832 ≤ i → i < 848 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_848 : ∀ i, 848 ≤ i → i < 864 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_864 : ∀ i, 864 ≤ i → i < 880 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_880 : ∀ i, 880 ≤ i → i < 896 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_896 : ∀ i, 896 ≤ i → i < 912 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_912 : ∀ i, 912 ≤ i → i < 928 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_928 : ∀ i, 928 ≤ i → i < 944 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_944 : ∀ i, 944 ≤ i → i < 960 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_960 : ∀ i, 960 ≤ i → i < 976 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_976 : ∀ i, 976 ≤ i → i < 992 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_992 : ∀ i, 992 ≤ i → i < 1008 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1104 : ∀ i, 1104 ≤ i → i < 1116 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 1104 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1116 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 (range_split z7_240 z7_256))))) (range_split (range_split (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 (range_split z7_384 z7_400)))) (range_split (range_split (range_split z7_416 z7_432) (range_split z7_448 z7_464)) (range_split (range_split z7_480 z7_496) (range_split z7_512 (range_split z7_528 z7_544)))))) (range_split (range_split (range_split (range_split (range_split z7_560 z7_576) (range_split z7_592 z7_608)) (range_split (range_split z7_624 z7_640) (range_split z7_656 z7_672))) (range_split (range_split (range_split z7_688 z7_704) (range_split z7_720 z7_736)) (range_split (range_split z7_752 z7_768) (range_split z7_784 (range_split z7_800 z7_816))))) (range_split (range_split (range_split (range_split z7_832 z7_848) (range_split z7_864 z7_880)) (range_split (range_split z7_896 z7_912) (range_split z7_928 (range_split z7_944 z7_960)))) (range_split (range_split (range_split z7_976 z7_992) (range_split z7_1008 z7_1024)) (range_split (range_split z7_1040 z7_1056) (range_split z7_1072 (range_split z7_1088 z7_1104)))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 48 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_48 : ∀ i, 48 ≤ i → i < 64 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_64 : ∀ i, 64 ≤ i → i < 80 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_80 : ∀ i, 80 ≤ i → i < 96 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_96 : ∀ i, 96 ≤ i → i < 112 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_112 : ∀ i, 112 ≤ i → i < 128 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_128 : ∀ i, 128 ≤ i → i < 144 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_144 : ∀ i, 144 ≤ i → i < 160 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_160 : ∀ i, 160 ≤ i → i < 176 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_176 : ∀ i, 176 ≤ i → i < 192 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_192 : ∀ i, 192 ≤ i → i < 208 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_208 : ∀ i, 208 ≤ i → i < 224 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_224 : ∀ i, 224 ≤ i → i < 240 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_240 : ∀ i, 240 ≤ i → i < 256 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_256 : ∀ i, 256 ≤ i → i < 272 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_272 : ∀ i, 272 ≤ i → i < 288 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_288 : ∀ i, 288 ≤ i → i < 304 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_304 : ∀ i, 304 ≤ i → i < 320 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_320 : ∀ i, 320 ≤ i → i < 336 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_336 : ∀ i, 336 ≤ i → i < 352 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_352 : ∀ i, 352 ≤ i → i < 368 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_368 : ∀ i, 368 ≤ i → i < 384 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_384 : ∀ i, 384 ≤ i → i < 400 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_400 : ∀ i, 400 ≤ i → i < 416 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_416 : ∀ i, 416 ≤ i → i < 432 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_432 : ∀ i, 432 ≤ i → i < 448 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_448 : ∀ i, 448 ≤ i → i < 464 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_464 : ∀ i, 464 ≤ i → i < 480 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_480 : ∀ i, 480 ≤ i → i < 496 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_496 : ∀ i, 496 ≤ i → i < 512 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_512 : ∀ i, 512 ≤ i → i < 528 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_528 : ∀ i, 528 ≤ i → i < 544 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_544 : ∀ i, 544 ≤ i → i < 560 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_560 : ∀ i, 560 ≤ i → i < 567 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 7 560 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 567 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)) (range_split (range_split z8_208 z8_224) (range_split z8_240 (range_split z8_256 z8_272))))) (range_split (range_split (range_split (range_split z8_288 z8_304) (range_split z8_320 z8_336)) (range_split (range_split z8_352 z8_368) (range_split z8_384 (range_split z8_400 z8_416)))) (range_split (range_split (range_split z8_432 z8_448) (range_split z8_464 z8_480)) (range_split (range_split z8_496 z8_512) (range_split z8_528 (range_split z8_544 z8_560))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 41 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 9 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 41 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 10) : ∀ i < NN s, Z s i = true := by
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
  · exact fun i hi => z10 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_127 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 6 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_127 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_127 roots_127 goal_127 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_127 goal_127 := by
    have h0 : isConstB dom_127 goal_127 = false := by decide +kernel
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

end S_127

theorem low_127 : Lower dom_127 roots_127 goal_127 11 := S_127.noCircuit

def target (x : Fin 7 → Bool) : Bool := (28201097678236387608893724759112507263 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [7, 11]⟩, ⟨.and, [4, 2]⟩, ⟨.and, [13, 1]⟩, ⟨.or, [0, 14]⟩, ⟨.and, [12, 15]⟩, ⟨.not, [16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 128, dom_127.testBit r.val = true →
    roots_127.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_127.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_127, Avail mask256 roots_127 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_127 hfan 0 roots_127 roots_127 rfl hsup0
  set out := (execN C.gates roots_127).getD C.output 0
  have hout : out &&& dom_127 = goal_127 &&& dom_127 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_127.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 128 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_127 < 2 ^ 128)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_127 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_127).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_127)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_127).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_127 &&& mask256 = dom_127 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_127 = goal_127 &&& dom_127 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63, hout]
  have hncT : ¬ IsConst dom_127 goal_127 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_127 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_127 roots_127 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_127 roots_127 0 roots_127 from rfl) hwsD
  have hL := low_127 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_96049__k11_aux

theorem PEqualNP.Outside.V_meta_96049__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (28201097678236387608893724759112507263 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (28201097678236387608893724759112507263 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_96049__k11_aux.upper, PEqualNP.Outside.V_meta_96049__k11_aux.lower⟩
