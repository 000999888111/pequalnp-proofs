import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_96688__k11_aux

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

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xf5f5fff5f5fffff0f5f5fff5f5fffff0f5f5fff5f5fffff0f5f5fff5f5fffff
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x35f57ff575f77ff035f57ff575f77ff035f57ff575f77ff035f57ff575f77ff
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0x57575757575777775f5fffff5f5fffff57575757575777775f5fffff5f5fffff
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0x337777777777777733ff77ff77ff77ff337777777777777733ff77ff77ff77ff
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xf5f5f5f5f5fffff0f5f5fff5f5fffff0f5f5f5f5f5fffff0f5f5fff5f5fffff
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x357575757577777035f57ff575f77ff0357575757577777035f57ff575f77ff
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_61
def pairsG : List (Nat × Nat) := [(21, 5), (29, 13), (45, 13), (21, 17), (21, 20), (29, 25), (29, 28), (60, 28), (45, 37), (53, 37), (45, 41), (45, 44), (60, 44), (53, 49), (53, 52), (60, 52), (60, 56), (61, 57)]
def r1sG : List Nat := [21, 29, 45, 21, 21, 29, 29, 60, 45, 53, 45, 45, 60, 53, 53, 60, 60, 61]
def r2sG : List Nat := [5, 13, 13, 17, 20, 25, 28, 28, 37, 37, 41, 44, 44, 49, 52, 52, 56, 57]
def mpG : Nat := 0x3ffff
def pool6G : List Nat := [67333226038533]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 3 => 2
  | 4 => 8
  | 5 => 8
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfcbcf4ef21e730cf
  | 4, 0 => 0xe7b564bdd78f1ee6c08b79f8af8e79c19c145a662e249a992e19e91b2d8dd5bc
  | 5, 0 => 0xe335c3d3af8e79c1788d02857633680f6eaa8555672a002a653667d830ead967
  | 6, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x44444444444444473330000333300000c0c0c0c0c0c0c0f000300000000000888888888888888b300330000000000c0c00000c0c00002020202020202020
  | 0, 1 => 0xcccc0000cccf00030003000300000cc00cc00cc00cc033003333333333cccccccc00000003300330033003300c0c0c0c000000003030303030303030
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x14332103
  | 4, 0, 0 => 0x683c4ba104281346283468434a91346287462354
  | 5, 0, 0 => 0xb6a355062834ba83f5ba8135b68e356a2835b6a835b683d5
  | 6, 0, 0 => 0xb6a835
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x64203f2fb000039d849bdff9d84fcbee6f7f
  | 0, 1 => 0x34139de618864627bffe139de6ffe13ffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x76343e0f8c90a0180089cbf1c00303400307
  | 0, 1 => 0x7c1c18c638c64e3ffffc031ce636c00dbd7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 18 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 18 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 16 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 16 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 16 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 16 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_61 == dom_61) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 7 := by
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

theorem low_61 : Lower dom_61 roots_61 goal_61 7 := S_61.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(11, 3), (21, 5), (15, 7), (23, 7), (11, 9), (11, 10), (15, 13), (29, 13), (45, 13), (15, 14), (21, 17), (23, 19), (27, 19), (21, 20), (23, 22), (27, 25), (29, 25), (27, 26), (58, 26), (29, 28), (60, 28), (31, 30), (62, 30), (43, 35), (45, 37), (53, 37), (47, 39), (55, 39), (43, 41), (45, 41), (43, 42), (58, 42), (45, 44), (60, 44), (47, 46), (62, 46), (53, 49), (58, 50), (55, 51), (59, 51), (53, 52), (60, 52), (55, 54), (62, 54), (58, 56), (60, 56), (59, 57), (61, 57)]
def r1sG : List Nat := [11, 21, 15, 23, 11, 11, 15, 29, 45, 15, 21, 23, 27, 21, 23, 27, 29, 27, 58, 29, 60, 31, 62, 43, 45, 53, 47, 55, 43, 45, 43, 58, 45, 60, 47, 62, 53, 58, 55, 59, 53, 60, 55, 62, 58, 60, 59, 61]
def r2sG : List Nat := [3, 5, 7, 7, 9, 10, 13, 13, 13, 14, 17, 19, 19, 20, 22, 25, 25, 26, 26, 28, 28, 30, 30, 35, 37, 37, 39, 39, 41, 41, 42, 42, 44, 44, 46, 46, 49, 50, 51, 51, 52, 52, 54, 54, 56, 56, 57, 57]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [34218524738307]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 7
  | 6 => 52
  | 7 => 31
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xc68a8c93b46d09425fb2627c5cf577b154316c294de55c052393bfa6
  | 6, 0 => 0xfd76da79fac83e9af9a8b337f528b1c9f3181916ed36436ae6527f1ce2295a12d8ec7b58d11892cecc724561cc3c097fcbfdef38caf82cfdcad7f953c2d474bfbebd2cbbb9653685b4ed1118b0b62913acd99b96a8fc3611a1c9ba379c86972a979421728a7a9a9d84fccbd17a98c065764d3db56ef5db16652df3b560c081b75cfc81f058bcfd235883ea5043a4ce574303f2f43d7b1e3a3cc1177734bd92e330bf5dbd30b17a1b2ad82ba327ded55723a42b1a1f601c511e586d1a1ae554351780280510009c120feca8e60306fda9
  | 7, 0 => 0xfe971ab2f61649e1ee12c54de5f2c308d43a869fc708d5a6c68acfd0c43bc065c02871debc1d1430b40748eeb158ad0fb03b1c5fa42346309437159c8ff96af68f8b65ae8302b3d677cbd1826e4243824e31041e46d957713e51fe3b3d084ce73ba45360358f846f242a74e0196926bf1957081117a485a0167ebc1d
  | 8, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffff0000fc00fc00cc00cc00f0f0f0f0f0f0f0f0fffff0f000000000ff00ff00ff00ff00f0f00000f0f00000ccccccccccccccccaaaaaaaaaaaaaaaa
  | 0, 1 => 0xaaaaaa00aaaaaa00ffff000000000000f0f0f0f0f0f00000ff00aa00ff00aa00aaaa0000aaaa0000ffaa0000ffaa0000aa00aa00aa00aa00ffffffff00000000
  | 0, 2 => 0xffff0000fffffffff0f0fffff0f0ccffccffccffccfff0f0a0a0f0f0a0a0ffffff0000000000ffff0000f0f00000f0f0f0f000000000ff000000ff000000
  | 0, 3 => 0xffffffffff00ff00aa00aa00ffffff00ffffff00fff00000fff00000aaa0aaa0aaa0aaa0ffff0000aaaa0000f0f0f0f0a0a0a0a00f0f0f0f0f0f0f0f
  | 0, 4 => 0xa0a0a0a0a0a0a0a0fcfcfcfcccccccccf0a0f0a0f0a0f0a0ffffffff00ff00ffff00ff00000000005555555555555555ffffaaaaffffaaaa00ff00ff00ff00ff
  | 0, 5 => 0xfffffffff0f0f0f0fff0fff0fff0fff0f000f000f000f000ffffffffffff0000fcfcccccfcfcccccfff0fff000000000ffffaaaa00000000fafafafafafafafa
  | 0, 6 => 0xffaaffaa0000000000000000ff00ff00f0f0f000f0f0f000ffffffffaaaaaaaaaaaaaaaa00000000ffffffffaaaa000000ff00ffffffffffffaaffaaffaaffaa
  | 0, 7 => 0xffffffffff00ff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x120d104052101413d4e0cd040520c1412d48285049520718501440c20405
  | 6, 0, 0 => 0x1c38c506262210c504b620504081760c50405df6207785040621d405040621c0c504062070c504f62070c505b621a0c504062070d9040620304061762160c204062070c554062070d404064c70c50406
  | 6, 0, 1 => 0xb0e0c504062070c189862070eb140620715502061ea0c50406a470c5040620314189761c504081f62070e806762070cd04062070e6140620704062062070e504061c304061f690714102062073050406
  | 6, 0, 2 => 0x2120c504062070f50406d070c50736c870c504061c38c1018620a0c504061e314100961070c504069070c504061c314103162071418a061c314189f6207c050496bc70d104060e31410176207bad0406
  | 6, 0, 3 => 0xe078c504061e314102061f70c504061c31410366
  | 7, 0, 0 => 0x2070c508101c81c3a0504072070c504025c81ee0c504070070e314101881c314103372070c50407dc02070c506262070c504061c81f00c50407d081c314101c88470c504072070c504089c81ce0c504072070d014101c81c31410177
  | 7, 0, 1 => 0x81c315104070081c504081801c314101f6bc81c314101c02070c101862070e314101c81c316d04072070c50402dc85870c50407b081c314101f82070c504072070c504081c0203141017621d1c314101c81c31410277
  | 8, 0, 0 => 0x2070c50406
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffa8a7ffc8afaaff5f69375af5f2f796fceffffaf540100faaff5ff93f5af5a0a796c8a5cecdce6da7dc5d57fabffff
  | 0, 1 => 0xc5d57fabfffffffa8a540000af5f2f796d8afaaff5ff93f5c5d00a2bfc8afffa8a7ffc8ac08575ab93f5ffffffd40100
  | 0, 2 => 0x575800375ffffaf7fffce5dfcdee6fe7faf5f2f796fceffffffd40100fffa8a7d6c8aaf5f2f500100faaa807f9080
  | 0, 3 => 0x2bfefffaaff5ff93f5fffffffffffffffa8a7ffc8ac5d57fabfffffffa8a7ffc8aaf5f2f796fce50a0d0869031
  | 0, 4 => 0x85552f296fcefffffff6db7daf5f2f796fceffffffd46d0afaaff5d401003a2a80540000ffffffffffff05500a006c0a
  | 0, 5 => 0xfffffffd6fceffffffffffffaa0f257903c4fffffffffd8afffedefffeffffffffd40100ffffffd40100efdf7ffbffff
  | 0, 6 => 0xffffffd401000000002b92f5af5f2f796fceffffffffffffc5d57f800100fffffffffd8a05500a2bfeffffffffffffff
  | 0, 7 => 0xffffffff93f5
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff0007ffc00000fc06602200f0f0f7863ceffff0f000000f00ff07f83f00f00007860000ceccce65a2dc0d03f819ddf
  | 0, 1 => 0xc0d030019dd0fff0000000000f0f0f786000f000307f81d0c0d000019c00f0d0007f9c00c000300181d0ffffff800000
  | 0, 2 => 0xfff8003ffffff0f7fffce0ffccfe67e2f0f000f7861cefffff0000000fff0007860000f0f0f000000f000007f8000
  | 0, 3 => 0x7ffffff00ff00181d0fffff07ffff0ff00007fe000c0003f0181defff000019c000f0f0f0001cef0f0f0879c31
  | 0, 4 => 0xf0001ce0fefcfe65a2d000f0f7803ceffffff807c0ff00ff00000003f2fc07e6220fff03ffffddf0ff00f807c0f
  | 0, 5 => 0xfffffff863ceff0fff7fe3fe000f007803c0fffffffffc000fecccfe7a2dff0fff000000fff03f800000cfdf3ff9ffdf
  | 0, 6 => 0xf0dfff8000000000007f83f00f0f007863c0ffffff819ddfc0d03f800000ffffff819c000ff00ffffffff0dfffff9fff
  | 0, 7 => 0xffffffff83f0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 57 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 57 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 57 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 57 then wireAt i else 0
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
  | 5 => 5
  | 6 => 23
  | 7 => 14
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xdc33be76c9643fe6bb6ff18ba564d5a6337bb782
  | 6, 0 => 0xfdf4a2a0ecdb2a90ea0c25f7bbfbc9c3b7809a34b702945ea1d0719d99cced0992c42ceb8c0b847c8b02f4387ff4ae5b6e13b83669904ec95eba08105bf5441b5ac80da451b439c443cfd0223bcc4b8e21f40ce019fc6b3e0a18d2fd
  | 7, 0 => 0xf9554771f92dd199eab44034c0a94172ba47a138b749d50aa0e1879569904ec962a89ff75d017f5144efaef6448b58423ef2c930154a7685
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x421092008400c400164208001c8410000908200
  | 6, 0 => 0x38400000000000002100002102000042040000420800000a10000024200000000000001080000000000000c200000000000000000001081000001c2000000000000000000000a1000002420000018400008408000108100
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_61 roots_61 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 52 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 52 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 31 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 31 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 9 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 9 := S_63.noCircuit

namespace S_119
def pairsG : List (Nat × Nat) := [(67, 3), (21, 5), (23, 7), (71, 7), (21, 17), (23, 19), (83, 19), (21, 20), (23, 22), (99, 35), (53, 37), (101, 37), (55, 39), (103, 39), (53, 49), (55, 51), (115, 51), (53, 52), (55, 54), (67, 65), (67, 66), (71, 69), (85, 69), (101, 69), (71, 70), (83, 81), (85, 81), (83, 82), (85, 84), (87, 86), (99, 97), (101, 97), (99, 98), (101, 100), (103, 102), (115, 113), (117, 113), (115, 114), (117, 116), (119, 118)]
def r1sG : List Nat := [67, 21, 23, 71, 21, 23, 83, 21, 23, 99, 53, 101, 55, 103, 53, 55, 115, 53, 55, 67, 67, 71, 85, 101, 71, 83, 85, 83, 85, 87, 99, 101, 99, 101, 103, 115, 117, 115, 117, 119]
def r2sG : List Nat := [3, 5, 7, 7, 17, 19, 19, 20, 22, 35, 37, 37, 39, 39, 49, 51, 51, 52, 54, 65, 66, 69, 69, 69, 70, 81, 81, 82, 84, 86, 97, 97, 98, 100, 102, 113, 113, 114, 116, 118]
def mpG : Nat := 0xffffffffff
def pool6G : List Nat := [131354981499651]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000ff00ff00000000ff000000ff000000ff000000ff0000f000f000f000f000f000f000f000f0cc00cc00cc00cc00cc00cc00cc00ccaa00aa00aa00aa00aa00aa00aa00aaff00ff00ff00ff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc087fe00f83e47d5f6d6b5e6fdbead6b3db36dfffffffffffffff92a49
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc007fe00f83e07c1f0c631e63d8ea52915b36d18c6e9fe7ffffff80000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 40 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 40 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_119 == dom_119) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_119 goal_119 := by
    have h0 : isConstB dom_119 goal_119 = false := by decide +kernel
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

end S_119

theorem low_119 : Lower dom_119 roots_119 goal_119 7 := S_119.noCircuit

namespace S_123
def pairsG : List (Nat × Nat) := [(11, 3), (67, 3), (11, 9), (11, 10), (27, 19), (83, 19), (27, 25), (27, 26), (58, 26), (43, 35), (99, 35), (43, 41), (43, 42), (58, 42), (58, 50), (59, 51), (115, 51), (58, 56), (59, 57), (67, 65), (67, 66), (75, 73), (75, 74), (83, 81), (83, 82), (91, 89), (91, 90), (122, 90), (99, 97), (99, 98), (107, 105), (107, 106), (122, 106), (115, 113), (115, 114), (122, 114), (122, 120), (123, 121)]
def r1sG : List Nat := [11, 67, 11, 11, 27, 83, 27, 27, 58, 43, 99, 43, 43, 58, 58, 59, 115, 58, 59, 67, 67, 75, 75, 83, 83, 91, 91, 122, 99, 99, 107, 107, 122, 115, 115, 122, 122, 123]
def r2sG : List Nat := [3, 3, 9, 10, 19, 19, 25, 26, 26, 35, 35, 41, 42, 42, 50, 51, 51, 56, 57, 65, 66, 73, 74, 81, 82, 89, 90, 90, 97, 98, 105, 106, 106, 113, 114, 114, 120, 121]
def mpG : Nat := 0x3fffffffff
def pool6G : List Nat := [135770274988803]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa5dcf513
  | 6, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000f0f0f0f00000000f0f00000f0f00000f0f00000f0f0000f0f0000000000000f0f000000000000f000f000f000f000f000f000f000f00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ca0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f0f0f0f0f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x356886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ff807ff00fc3e1f87c3f0807e100e7399bef77fffffffff9bdff67bffffff90422
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ff007fe00f83e1f07c3e0007c000c73998e730dad51f7bb894ab639dfffff80000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 38 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 38 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 7 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 7 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 7 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_123 == dom_123) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_123 goal_123 := by
    have h0 : isConstB dom_123 goal_123 = false := by decide +kernel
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

end S_123

theorem low_123 : Lower dom_123 roots_123 goal_123 7 := S_123.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(21, 5), (29, 13), (45, 13), (21, 17), (21, 20), (29, 25), (29, 28), (60, 28), (45, 37), (53, 37), (101, 37), (45, 41), (45, 44), (60, 44), (53, 49), (53, 52), (60, 52), (60, 56), (61, 57), (85, 69), (101, 69), (93, 77), (109, 77), (85, 81), (85, 84), (93, 89), (93, 92), (124, 92), (101, 97), (101, 100), (109, 105), (109, 108), (124, 108), (117, 113), (117, 116), (124, 116), (124, 120), (125, 121)]
def r1sG : List Nat := [21, 29, 45, 21, 21, 29, 29, 60, 45, 53, 101, 45, 45, 60, 53, 53, 60, 60, 61, 85, 101, 93, 109, 85, 85, 93, 93, 124, 101, 101, 109, 109, 124, 117, 117, 124, 124, 125]
def r2sG : List Nat := [5, 13, 13, 17, 20, 25, 28, 28, 37, 37, 37, 41, 44, 44, 49, 52, 52, 56, 57, 69, 69, 77, 77, 81, 84, 89, 92, 92, 97, 100, 105, 108, 108, 113, 116, 116, 120, 121]
def mpG : Nat := 0x3fffffffff
def pool6G : List Nat := [137977921864965]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 4 => 11
  | 5 => 82
  | 6 => 160
  | 7 => 37
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf532ebd7e65c72a6e102f0b7d54ea186c92ebfe1a64c4df18f798a835b3f70af544b43e531694fe812d5b0c2
  | 5, 0 => 0xc7d96d07bf14cb3cbd493a00b7cb0c71b05e7a68a370e93fa36b2d6da343d025a316d30d9ff981689c006d3299219fc89330c7a3903000908f111b188a7a82cd89352c2a87dcc3118746929586a4df577f4d10987b889e607542e9f8727acce76b3265486b009dbb67cdedbd662a233c5c199e8c5bc55f6e5b1f5cc6597b924559207ccd581e95b3567acb32549191135280fa3f51b779af5013af2e4f6b0d954f3527b84c6a4682499bf30446ccab0e46032a7e4597db3a4482b943411a7b744036fb1637c8f62f3626766635662c4332ef32de31adb345314b685d2cae886d2a2c3676254178711802445110b8822c0eb01f000c14072904864b4b02e280ca
  | 5, 1 => 0xff3e2577feada240f8d1fc1af86f6d08f66197a4f2f9530ff100395cee9d9a93e91f6332e91a31b2e8b6d5b0e7f3a51fdf7d5a09dd02867fdc984b2ddaa14eced950b4f8d3a8a61b
  | 6, 0 => 0x66624956663b838f5d5578105bef35945b1004795a72ab8556afb06e523a0d0c50a6e719506226d54ebe5c544da620064cb773214c99fa3e4c369e3c4b8cb06b49bfaa24488d192b477c7a5b473f040246e10234458b199e44bcb20b43e3f0ed402c8e2f3fe498da3d7c4b913d03404b3cc3300e3b5f75ca3b42634e3a2ccf15397ce6d235d51faa35ca2371345f24ad3178ef1d314ef11a2ac4fe4c22abcf352289c63121a2644e1b71132a1b3c5ef41a28a22f19f93f8f1938f3fb1884d7ae17fa4f0915d57e7714a9ac310f2d99250f008e8b0d89cea40cc7043d0b3484ef09dd871f09c63d2a077bfb8d06f0b1cb04e2a2dc04b6b3e704958a0f00dccf2f
  | 6, 1 => 0xd3aa1b22cc8fa5d9cb4db649c9d85d8dc9a9ebc8c8afaa02c812d1f5c5aee2efbff9652cbf47c6ebbe9f2552be024d45bcfb5ad1bcc574f4bca04559bb9e5e3fb9fa93beb71e4c67b67c685db665698cb600c2cbb537423bb4cbf2f7b39377bab2b4f044b0cf86c6ae2f43c7abdaa921a97f61cba917a3c6a7ec0bf5a67e9ab8a5bd370ba49a4400a418ba4da3b6c3a2a0e1cb02a07f801a9e8a05c09d952cbd96a7afdc95fb9d5b959baac091db74c98edaadb68ed1c5e1887391b287365c0e85f13fbb8592918d81c111387e417bfd7df7bdbe7b820cdd7514ab28723a4727721698876f93cfb56d6d352f6b6a8dd46accefa66846f903680613d76801e1b7
  | 6, 2 => 0xfd7c562ffca16854fb6bce69fa0dd59efa09d4bdf9bbb8b6f8e34d32f6b0902ff56a379cf42e3e38f3afc91cf12d7725f0c2ab57f05f58e3ee55858cec34bc3bebf427c4eb5c8b9deac65b21ea0bed13e933f528e5b43da8e2ccd924e269e89ce04a872ddbd7da04daba89eed8c2b284d7a56f06d68e7610d55e3af9d500e37b
  | 7, 0 => 0xfe062aa8f2c48082f0d71c25eeaae7c2e1fc56cbdefb8fb8d89473b4d61221bdd19c27b9ce189fc0cdd223a0cccb0285bdf27411aa938d87a3933c6aa08308d79edf3e5690b8d5e99041d7e28bf79fb68b6345508b1f343287b8ef6b82fe925773bf584e7225d74b66f7d17c62c57de85d899d4950560ced328aca9e3012a4f72b929a811a9e14f319fc30e913fcf8380fb02c82
  | 8, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x808080808080808080808080808080833220000332200003322000033220000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c22222222222222222200220022002200cccccccc00000000cccccccc000000033330000333300003333000033330000c080c080c080c080c080c000c080c0022222222222222222222222222222222
  | 0, 1 => 0xcc88cc8800000000cc88cc00000000030303030000000003000300000000000cc00cc00cc00cc00cc00cc00cc00cc030300000303000003030000030300000cccccccc00000000cc00cc00000000030203020302030203020302030203020c000c000c000c000c000c000c000c0033333333000000003000300000000000
  | 0, 2 => 0xcccccccccccccccccc00cc00cc00cc033223322332233223322332233223322c0c08080c0c08080c0c08080c0c080822220000222200002222000022220000c000c00000000000c000c00000000003030303000000000303030300000000000cc00cc00cc00cc00cc00cc00cc00cf3333333333333330000000000000000
  | 0, 3 => 0xcccccccc00000000cccccccf03030302020202030303030202020208888888800000000888888880000000030333330303333303033333030333330c0c0c0ccccccccc0c0c0c0ccccccccf33330300000000033333030000000004c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c0003333000033330000333300003333
  | 0, 4 => 0xc0c0c0c0c0c00000c0c0c0c0c0c000030303030303030303030000030300000ccccccccccccccccc000c000c000c0000000000333333330033003333333333cccccccccccccccccccc0000cccc00033003300000000003300330000000000888888888888000088888888888800030303030303030303000300030003000
  | 0, 5 => 0xcc000000cc000000cc000000cc0000022222020222220202222202022222020ccccccccccccccccc0c00000c0c000022202220222022202220222022202220cccccccc00000000cccc0000000000032323232000000003232323200000000444444444444444444444444444444473332222000000003333222200000000
  | 0, 6 => 0x8888888888888888888888008888880303030303030303030303000303030008888888880808080888888888080808333300002222000033330000222200000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f3330000000000003333000000000000c0c0c0c080800000c0c0c0c0808000032320000323200003232000032320000
  | 0, 7 => 0xccccccccc0c0c0c0ccccccccc0c0c0c332233220000000033223322000000000ccc0ccc0ccc0ccc0ccc0ccc0ccc0cce2002200220022002200220022002200cccccccc00000000cccccc00000000033223322332233223322330033223300cccc0000c0c00000cccc0000c0c000032003200320032003200320032003200
  | 0, 8 => 0xcc00cc00c000c000cc00cc00c000c0033333333333333333333330033333300cccccccccccccccc0c0c0c0c0c0c0c0c0000000303030300000000030303030cccccccccccccccc88880000888800033003300333333333300330033333333cc88cc00cc88cc00cc88cc00cc88cc033333333333333332200220022002200
  | 0, 9 => 0xcccccccccccccccccc00cc00000000033033303330333033303330333033303cc00cc00cc000000cc00cc00cc0000033330303333303033333030333330303000000000000000000cc00cc00cc00cf3333030333330303333303033333030ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc33333333222200003333333322220000
  | 0, 10 => 0xcccccccccccc0000cccccccccccc00033333333333333333333000000000000cc00cc0088008800cc00cc0088008803333333303030303333333330303030300c000c000c000c000c000c000c000c23232323232323232323232323232323cccccccccccccccccc000000cc0000033002200330022003300220033002200
  | 0, 11 => 0xccc00000ccc00000ccc00000ccc0000333322223333222233332222333322220000c0c00000c0c00000c0c00000c0c33333333333333331111111111111111cccccccccc00cc00cccccccccc00cc033333333222222223333333322222222cc00c000cc00c000cc00c000cc00c0033333333333333330000000033333333
  | 0, 12 => 0xccc0ccc000000000ccc0ccc000000002222222222222222222200002222000000cc00cc0000000000cc00cc000000033333300333333003333330033333300c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8000000000000000000033330000333300cc00cccccccccc00cc00cccccccccd0101010101010101010101010101010
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x43c28040c2c2804043470741a307004042c4874060850441a2c6074042c5004042440740618284406080804
  | 5, 0, 0 => 0x63439c20a0869e3a4146920070828d1800d905043491920a6868c0041418d18648282161448051a2c28030a0c11714014692181c82822c2c28050634a9420a0c1130e4141120e448283181c8905
  | 5, 0, 1 => 0x6092890ea8c10d241d41a31a303a821a14024506086a00ea089090e41418c121c82971a4860051a4839820a8c692180141220a8482831a310005243048020a346073e41410d0a3802821a1cd905
  | 5, 0, 2 => 0x4ad10500a086aa0e4141890e6082821a2c2a95042439f20aa0685284141821a983a82449c0105043492600a0c10932414122241c828344303905444860020a0c1160a1141171a483a832e346075
  | 5, 0, 3 => 0x43458066ac86854241410d620082820a2440050618b8500a0c6b00e41410b5e14028304984805043428800a3490c5241418d18b882831ab460750608b890ea0d182121d46925a30028304256105
  | 5, 0, 4 => 0x243001120a0c1077a41418214f0828d16146005760868500a0c13a0a015c8d2400828304e03905044898720ac86a70041410b0a008a92184c010506086856ea0c10d6c01410d24d482b41a14e905
  | 5, 0, 5 => 0x13e2e1402821a2c2875
  | 6, 0, 0 => 0x868b0a01410d0a0221060608685010d810d0a494906060a1050041818d0a3149060608ba20a0181821a157106060869e004181a304882806060a0850041818d601401060608685010181821a9c01067e08692004181a20a00c106
  | 6, 0, 1 => 0x60a685004181cc1a1401060608685012d81ca1a300106060a4890041800d243001059008685004181828e14010604f8685004181821a156806060958d0a0181c60434280604349000e4181821a14045605082803e41818d18003906
  | 6, 0, 2 => 0x608280a64181821a280106045c68b0a0181820a25490606086856a4181821a16910606342a9304181821b442806060868500118182a014010606086cf0a0180021a48390504342a93e4180031a3039050608033224181829c140106
  | 6, 0, 3 => 0x6146002241abb21a1401060609105524181820a01e906060ab0d0a0181821a1d990606e468500418182120039060608b8d0aa5810d240199060634600664181a304342a96060aa85004181827014010604149130041aa021a140106
  | 6, 0, 4 => 0x6340333041818d0a303906b6091050041ad021a14e90604340333e41868524300106000c1090e41410d0a02c1f60608287224181820a4c01060608baf0a018182b21401060608695004181829e8828060414900224181821a140586
  | 6, 0, 5 => 0x6d06850041810d0a00d906077c6850041818d0a00e1063408685004181821a14c9060609100664181850044c10607786852841818d0a02e90604140113e4181822e340336068c10d00cd81821a1405c606084806641810d0a483906
  | 6, 0, 6 => 0x68c685180181821b8c390606086890e4181821a1406260608685400181052424010604342873e418185182401061a14900304181820a0309060608685c04181822c15e1060608b85004586851800f90606086854a0181a304140116
  | 6, 0, 7 => 0x618685004181e45e1401060488292004181821a022b36068828c004181822e342876060868c0e4181a3043428760608685584181820a243906045c6852401810d24300106065c6851801818d0a1cc10606082a5120191821a149006
  | 6, 0, 8 => 0x6086850199810d541401060614480304181829c0199064608685007d81cc1a01990604144803e4181821aa599061a140183e4181821a1509060608b170a0181821a1530065008685004181820a03290606091050e4181821a2c2806
  | 6, 0, 9 => 0x608685b8a5818d0ab46006a808680664181820aa4890606086920e4181220a00e90604882803e4181822e14480606086d2664181971a140186068c105120181a31a140186ae09105004181671a140106063490c004181171a1401f6
  | 7, 0, 0 => 0x608685007c838304342800e41eb83043428020e001821a0199067e0c10d0a00838305246850041c1821a1401820e0c10d0a480107b40c10d0a0083800608685524181821a8828020e0c10d0a30010706086e30a00838304342890041ed83043428020e0c10d0a014907
  | 7, 0, 1 => 0xd1821a1403000608289004180031a1401820c0c10d0a00a1070008685007c8303c8086850041c1821a1401120e0c10d0a019907000c10d0a1c830394086850041c0021a1490020c0018d0a30010606086af0a00838304342807841c1821a1401d20e001820a008906
  | 7, 0, 2 => 0xc1161a140107077810d0a00838304c86850041c003048828020c001822e342806
  | 8, 0, 0 => 0x1821a140106
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x9bdff37dfff0fafe2fbfffffffffe6f7fc1d66ffe15ffe13f0fafe2fbfffffffffe6f7fcdf7f
  | 0, 1 => 0xffe15ffe13ff8573d84e7399ce79bf0fafe2fbffe15cf613fffffffffe7399ce79bff8573d84
  | 0, 2 => 0xfffffcf79bffffffffffffffffffe607acc27be7211ce613ff857ff8418c6631867ffff80400
  | 0, 3 => 0x1ea001effffffffff9bc1537c100f0501d04001ea001efff857ff8464200c82000f0501d04
  | 0, 4 => 0xfffffffffffffffe6fbfffffcf798007a8c27bffffff9bef9c84739849bdff37dfffffff3de6
  | 0, 5 => 0xe4389c838a6f7fcdf7fffffff9bee6f7fcdf7fffe15f9a03ff857ff8464200c8203ff857ff84
  | 0, 6 => 0x9bdff37dfffffffffff9bdff37dfff0fafe2fb0000000003f0807e280fffffffffff0fafe2fb
  | 0, 7 => 0xffffffffffff857ff8418c66318660c6641966ffe15ffe13ffffffffffc3ebf8bef9ce6739e6
  | 0, 8 => 0xe7399ce79bfffffffffffffe01000007a8007bfffff319ef9cfef39ffff3fbfefffffffc1d66
  | 0, 9 => 0xfffffcf6139ce6739e6e7399ce79bf0fafe2fb0000030867ffffffffffffffffffffffffffff
  | 0, 10 => 0xfffffffffffffffe680e7399ce79bff857ff8418c66318666f7fcdf7ffffffc938b9ce6739e6
  | 0, 11 => 0xfc3ebf8beffffffffff03c1407413ffffb2480fff9dfff9bfffffffffe7399ce79bffff8047b
  | 0, 12 => 0xffe15ffe126f7fcc67b18c0431803fcfeffbfffffffffffc00000190418dee319ed908032080
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1e01c1f20e8640e836b5e6df5e252fc0826ffc01ffc03e0f87c0f80631e0c31a252fc4f2f
  | 0, 1 => 0xcf4019e000da0003000c73998e398c0d0180d0ffc018e00018c7837c7063180c31bff0003000
  | 0, 2 => 0xfffff8e39b3defe7fef3035e61f5e202844028060000c000da001b70038c6671c67ffff80000
  | 0, 3 => 0x3fe003fcda079b7078940113c033f2fe7f2fc97ff923fffa007f700fffe1fe3e01f0783f07
  | 0, 4 => 0x36b406df40dad7980d0ffffe0c31800ff9c7ffffffff03e31c0063800894a113ca0dad7830c6
  | 0, 5 => 0xc038180382202fc472fffffe603420427c0f27ffc01f0002ff005ff0076b40ec343e5007cf00
  | 0, 6 => 0x894bf120b8dad79b0d68941f13c1fe0287c028c94a1920a3e0007c000368006dc02e0f85c0f8
  | 0, 7 => 0xfff5ffff5f3d0067f00f9ce7f3ce6042640826ffc01fe0033defe78eef8341f03421ce6438e6
  | 0, 8 => 0xc73198e31bffffff8fefffff920a000d7800d7fffff100a31cffe38ffcf3b99e3bbffffc0826
  | 0, 9 => 0xfffff8e0033dee678eec73818e383e5f87c8f80000071c67faffff7fff7bdfeffdfff287ff28
  | 0, 10 => 0xfffe1fffe3fffffc000c70998e09bff287ff283084661c47252fe4f2ffffff8038304e6608e6
  | 0, 11 => 0xf03c1e03c3e5fffcfff0681e0dc1fffffbb0d0fff99fff9bff2ffff2fc63998c39bffff800ff
  | 0, 12 => 0xf7801efc02252fc402838c0071c03fcfe7f8febffff7fffc000003f0738ffe71ffcdad01b0d0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 38 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 38 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 104 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 104 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 104 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 104 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 5
  | 5 => 37
  | 6 => 62
  | 7 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe293182bbaf61fabaf41d07a915d568a3ca9343e
  | 5, 0 => 0xf781505bd94854f8d75be031d088e5bfcee51b3ec4d4968eabdd4bfba8ebed3fa1f53875a136ea1ba0f13251a028fcca9f931f9a9d8d00449d379e0e964d63b495829aea874e97c8860ad847750916c268dfc774673bfcf35cc6ed7f4612e0b742c4fc7b41b8d2013b470a6933d489122f92bb3824b582a22311b8211e75e8371901337117fa4f09089a509c03359f8c0191d50b
  | 6, 0 => 0xf8bd29dfefbcc179ef96ef20dbeb7557d7f3021ed690079bd67014b0d65d2a19d3f4b901caf8f74dc9b98deac6107012c529f8c4c3e03a50c046b60bbdc46414b5cae217b4dd4703b1f1b2669ec6d2f59c4480fe96be746e944aff019245cfde912822ac88354b2e869180ad82308d36731587a770c5ecc86c1a19286997c73166b5681865119d97619e45345c39f4055b719aa55b088ec552de91925195a4913ed383c43e1932fb3cc81d843a45cb8d39f1b78f34311f753408ae4b3264e3ca324c49902fc8e74429d13a2728894ab423bcff051ee8eac41b4021d01a3d0cf50ec737570c6bb5cb0744fdc20691b5f904b6b2a70312e826
  | 7, 0 => 0xf36265a2f0619e8fc3e03a50bcf88b7eab927ca7a916c3b29b78a8688a1299917f48a6dc68cbee9b5765dfc45588ceb14962669d459f7b623979f2f72813e420
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x9841040300984104030098410c43000020508200c442040300
  | 5, 0 => 0x410c42000042040200004104020000425082000010104200002104020000420c420000100c4200004110820000410c4200004350820000410c4200000590820000000000000001908200004104020000100c420000210402000051108200000010810000401082000021040200000090820000210c4200004104020000100c4200002510420000410c420000001081000021040200004104020000100c4200
  | 5, 1 => 0x410c420000100842000003908200004104020000100c4200
  | 6, 0 => 0x84100000000e100000010410000000c410000000121000000000000000000610000000000000000108100000000a100000000000000000401000000084100000000e10000000061000000000000000010410000000c41000000012100000000000000000000000000000000000000a100000000a100000000000000000021000000040100000010410000000061000000108100000010410000000c4100
  | 6, 1 => 0x21000000000000000000a100000000e10000000061000000108100000004010000001081000000000000000000000000000000000000002100000010810000000000000000084100000000e1000000012100000010810000000000000000084100000000e1000000002100000001210000000401000000000000000010410000000c41000000108100000000a1000000040100
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_61 roots_61 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 40 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 11 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 0 = true)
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
private theorem z5_80 : ∀ i, 80 ≤ i → i < 82 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 80 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 82 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80)))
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
private theorem z6 : ∀ i, 0 ≤ i → i < 160 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 37 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 37 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_125 goal_125 := by
    have h0 : isConstB dom_125 goal_125 = false := by decide +kernel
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

end S_125

theorem low_125 : Lower dom_125 roots_125 goal_125 9 := S_125.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(11, 3), (67, 3), (21, 5), (15, 7), (23, 7), (71, 7), (11, 9), (11, 10), (15, 13), (29, 13), (45, 13), (15, 14), (21, 17), (23, 19), (27, 19), (83, 19), (21, 20), (23, 22), (27, 25), (29, 25), (27, 26), (58, 26), (29, 28), (60, 28), (31, 30), (62, 30), (43, 35), (99, 35), (45, 37), (53, 37), (101, 37), (47, 39), (55, 39), (103, 39), (43, 41), (45, 41), (43, 42), (58, 42), (45, 44), (60, 44), (47, 46), (62, 46), (53, 49), (58, 50), (55, 51), (59, 51), (115, 51), (53, 52), (60, 52), (55, 54), (62, 54), (58, 56), (60, 56), (59, 57), (61, 57), (67, 65), (67, 66), (71, 69), (85, 69), (101, 69), (71, 70), (75, 73), (75, 74), (79, 77), (93, 77), (109, 77), (79, 78), (83, 81), (85, 81), (83, 82), (85, 84), (87, 86), (91, 89), (93, 89), (91, 90), (122, 90), (93, 92), (124, 92), (95, 94), (126, 94), (99, 97), (101, 97), (99, 98), (101, 100), (103, 102), (107, 105), (109, 105), (107, 106), (122, 106), (109, 108), (124, 108), (111, 110), (126, 110), (115, 113), (117, 113), (115, 114), (122, 114), (117, 116), (124, 116), (119, 118), (126, 118), (122, 120), (124, 120), (123, 121), (125, 121)]
def r1sG : List Nat := [11, 67, 21, 15, 23, 71, 11, 11, 15, 29, 45, 15, 21, 23, 27, 83, 21, 23, 27, 29, 27, 58, 29, 60, 31, 62, 43, 99, 45, 53, 101, 47, 55, 103, 43, 45, 43, 58, 45, 60, 47, 62, 53, 58, 55, 59, 115, 53, 60, 55, 62, 58, 60, 59, 61, 67, 67, 71, 85, 101, 71, 75, 75, 79, 93, 109, 79, 83, 85, 83, 85, 87, 91, 93, 91, 122, 93, 124, 95, 126, 99, 101, 99, 101, 103, 107, 109, 107, 122, 109, 124, 111, 126, 115, 117, 115, 122, 117, 124, 119, 126, 122, 124, 123, 125]
def r2sG : List Nat := [3, 3, 5, 7, 7, 7, 9, 10, 13, 13, 13, 14, 17, 19, 19, 19, 20, 22, 25, 25, 26, 26, 28, 28, 30, 30, 35, 35, 37, 37, 37, 39, 39, 39, 41, 41, 42, 42, 44, 44, 46, 46, 49, 50, 51, 51, 51, 52, 52, 54, 54, 56, 56, 57, 57, 65, 66, 69, 69, 69, 70, 73, 74, 77, 77, 77, 78, 81, 81, 82, 84, 86, 89, 89, 90, 90, 92, 92, 94, 94, 97, 97, 98, 100, 102, 105, 105, 106, 106, 108, 108, 110, 110, 113, 113, 114, 114, 116, 116, 118, 118, 120, 120, 121, 121]
def mpG : Nat := 0x1ffffffffffffffffffffffffff
def pool6G : List Nat := [104863220564739]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 12
  | 6 => 96
  | 7 => 465
  | 8 => 364
  | 9 => 31
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xef342989e8a58f57dd3b9429cac7b73dc81630adc4e2869bc3562ac3c1ddce14b863ca4760d5cd7c3eccfd3100526b62
  | 6, 0 => 0xa820fa6ca7d9fea19bda2ff19aa0f1cd9418ea2593d7e1c193c317468ffb7b5a8cf978fa8cdb9e198c3408b389101c2277df355c77a28deb73a70f997009635a66403ae363b691825e0cd01e5bbc583f591270ca559e585654cd5276548bc94e52cac4094f9439744f2f7af24dfe75e24dbc4c074a219f0048a7841c4480167d42d1a81642315d963f70d16e3e2596733df17c4b3a267840331bb1023287811d30d6b87e2f4444ca2ded168c2d3b5aa92c0753bf2abc6f922926ac00291bdbb5250952dd2256a0f72013a4311e54c4981bf0edde190e9bcb17f6bf5a1729bb080dafb73b0cff19540ad2ac050a0624f10533d000044411d3011bf20200f6f8a4
  | 6, 1 => 0xfed3f6a6fb3bda4ff8da16a5f765388cef3e5183ec21580ee704dad0e66639b9e65d7e14e0810917de1e6cb2d9b1eb60d84d46b3d65aad40d650497dd27940ecd0ba547ad0a8005fca21e182c3ea8f37c1e713d8c13a898fbe40317cbcd42805ba746958b621ba70b58a5ce7b4da217eb4d3453caf5a339dae6e2c61ac525be8
  | 7, 0 => 0x231151c22281c12e21833ea1211c5a1e200c89161fdd55ed1f295e471ebb6f221d9683e81cc6a2d91c546f011c463f541c2f00e41c1b4f211bf5e1041be51b771b56186d1b23906819f358c8199cc2f119780ef019352012191c6461190ee44f19011df916e1723716dbe841166030cc1603e69b15568145141844ef14094de512b0971f1246b2cf122014f911dea18211a581a2117c81ed0eb93ba60e8866b00e4e2f900e150fb00d1cb5990cd582ae0b90d24c0b5ddb490b1c734109ec861708c240fe07fe22880754c31706f32c2d05bbb0bd05521b8604efe5920439cce803ba1955032977ee02a8b17401a196cd019b0ddb016521d6012c01f600f4df22
  | 7, 1 => 0x49dd75b7483e998a457ff40045553f8843d8e3b5428ebcaa42502cdc424d1e51422a4e42416d450241331525407d2a90406ff8b6401a2ca23fc828593e02b9c43df523733dbcd7213da1925e3d6d90453d0d03423cdba6723bb226ad3ba96b083b1b967c3ac20c3b3a9dbba639db9451395d73d239529d45390fc926380d6a0d376dc5563720881d356cfdb3349c32e3347febe2347c9b2f33a2557d33215d3932baa1dc328181fc31d1dc0f31d12a2b3056d5992d72b0da2d64f8e22cc663a72c6d3d172becf9ce2bc41b672bb7946e2ba69a342a9d14172a994cca2a2fc903276891f82631db7925d2ce66254d36b024f4c5d323981680233bb58923283cb8
  | 7, 2 => 0x6b0e9c426aa947506a5d6d8d69ed824b69d59c89699cf85e694e8615691db11f68e379ff68afb55267938b906760805466b11b4b64e4a61b64b7501c64b2fce36395eb7f636292ca6261d50e621c3cdc6075211c601e98f95fbd65735f2e7e875c81875f5bf685265bf3cfaa5b8cfa695b0829275a7fbcf459b50b98598ffec7593f69f9589f70ec583bc26957acf5a3578644875738079256fee7b2565a280c56089bd155e5f96d538940e052cac409525156fe52391401519206525143c95d5046531d5042b19a50145d9c500991ba4fd735c54f0792e54e60f9c54e2603994d8676594c30b8a94bdef1464bce8f284b0558164a9e4dc54a4e73654a323177
  | 7, 3 => 0x903084ac8fed42668da15e9c8d86bf6a8d4fec4b8cef61e18c384a368ba7fbe18903e7df8839f47e87ffda0c87e6404787cf051687b53e838794cdf6875bae16868e905285dbc1bd856b7e6685325e868505c93884b65c87848f91948395fa128303c5de81f99a1681ab1ba07f7740317ebb8bcd7e6987847e67c8a97e0a1fd87dd0fff87dc6b32f7d98ab6a7b72c8097b31f1ee7aad131c7959983a7911f3f07907e9167851514777a28deb762482bc75fe789e75eb62dc7480cfe873dd4e9e73bf77c173a42ebe7318b350729db504725cb801713cdad2705d79146fc74e8e6e295eb96e1219f96dfc4d186de910696c8a5b1b6b7def1f6b47c2456b32bbf0
  | 7, 4 => 0xaec08c48adc0bf04ac9d4b7eac52b293aafa63baaa193f6aaa0b4670a9fa1bdaa9e6cc51a9de45e6a999d69aa920f00ca8d2b317a8b96270a80d0559a7e96a77a7a34756a77c7965a696b787a5fa450da5c41861a47b67e6a458f83ba450281ba40cdf66a31a7acda30dd09ba2d4b0bba29e7d11a1e8076da1dd5d1fa0c6a2d0a0aa04589f2cd8c89eb422719e6e2e249d68ba619d2ff76b9d1992669cf8b8919ce06c6b9cbc98229c8253ef9a9a9c9d9a5a1d33999fc4e39969f8b9995bc4f198b30fcf98640f4297ad9c0c977d4a8a97332a1497047a5c96ce4bb094bcbe62949cb6d392a8f0ed9248a434920424a69165c45d91132d5b90faa97290e9361a
  | 7, 5 => 0xd969bdaed94e5bbdd8951d7ed85bfd9ed79a6020d6d07c34d69e9c4fd64efb37d4a25d6ad46da0e1d2a0df49d157af5fd071c7b8cfb82fdbcf81ad46cecab364cebc9fcbceb9b6ddce696cdece0d0bd6cd2b2250ccfe52ceccf20270cbe02928ca9be243c94df1b1c8d006c4c8bc9a67c8a872edc861f688c81d73e1c7ec76bfc6a3567dc69de180c639282cc577fa23c5753c92c45af3f8c3bf7ce8c2931cfdc1ef4465c18604b2c1609695bfc77b96bf670b3bbe31eb63bc1a0e58bbe8538dbb70eca8b7156339b7103733b6fad843b678c9cab5a043ffb57f9fa7b5422f97b2de4f3db1a7239cb18643e4b07dc9feb0121dedaf6199c2af5c0aa0af16551d
  | 7, 6 => 0xf87c35dcf85763bff85308cbf7e7fcb5f7aedcd5f778a92bf5c9ffdaf574474bf5506ddcf4386308f3ff4328f3f94533f3e928d1f33ec79ef2801299f25253aef0af8180f0a2ede2efd3f6e7eef3e85ceed4f82aee936416ee8ec002ec951fcaec470c6eeba35667eb3c4ef7ea9f905bea2a57a9e9930e60e94cce91e83190e8e759c6e4e668c321e651a75de6036a68e5f53b92e575d4bfe514bc35e4d3fea7e485ba91e3f6a68ee3d2522ee3d20e2be399324ee391b03ce2712dbce16874dae15cfaa1e123dac1dfc005fcdf5dfbe3df0e1470ddde13f9ddc1cec0dc9f5b07dc0a198cdbe4d9c2db6756b3db5596eadb4c28afdb1f061fdb0be1e5d9f4ebb4
  | 7, 7 => 0xffd52eb8fe3a0db3fda31b0afd6ce760fcb7da38fc699d43fc5978d2fc3421c7fbaa49f4fb8a5c8dfb763187fb3a3182fabb6d83fa7ade33fa6b5027f9fe96e8f9ac929f
  | 8, 0 => 0x2fa0f73f2ee480802ddde4f12dbc729b2b7606152a709c152a4c6ab92a2fc9032a134ad929fa667029c14690299e18fb298a64c9292cd5a0281f5435263c19f4258b0893254a64ef24582c8424088cbf2406283b21973671211ed8781f6c42e51f598dcd1f54e0291f1de2f31ec5cdd51d29cf891cb620801a7c3e521a69146e19cec22119adf713190b69dc18d249fc168f19c114e4c638143b447a13d5d6711383d228137f559c13172ba70f0eb80d0b0609310ab4a1890ab35a530a7b81a90a1fa6d609bf261d09362f2508f35af206d230d8069910f804c06354039fa6b5030b9f2e01dbcf08012c952500e34df100ddf2a300cfb35b0028e6e600274461
  | 8, 1 => 0x5ec4e5225d9313835cd9d4965ccd19515c99a7b05af5aeb05abc8ed05a2a1e475a0e8d6456e4d518562090c755eec6f455ce8c7e55cccda355b56957547a381d53af9a6d53a138d5536d36bc53064a7252ffcd5b5259d3f651800ebb5146eedb4fb656414f76e66f4f3dc68f4f23b3f54f0792e54ea4dd984c976bcf4b8bd0864b7de2204982a83a48c49ed04881287348729a874747e7a8466ebc01462e36a145d30e8d454ab35b4273a13c40bb737440883beb404f1c0b3f3c68383d6e44253b6409d33b2099f6394fb8b4392c4c5d379bce5137839df335758c3a356cfdb33517af4534f2412832f7a626321af59831e4c1ee31cd2cc230f8a76830f503c1
  | 8, 2 => 0x890870db8552cf17848e733984833e2e84554d618315e72a7f4e6f717e29b6107dc0c5337c6652a27be06ce07ba151157b71e4607b0689127a72d5957a27f81c79eed83c79eac4a4796de2c7790dfdbf78684b4e770394487610422374a6dd50748f851c74558c937433b9e773f2d57473c806ee724cc6ed715d84107124643070c409cc709007b36ffb47d66ffad12e6ff842d26ee24f846ecbe70b6def1a866dc9ac696c7230226c21c35c6be59fe46bdfc9916ba28d866b6945db69a020e96905f1de68cac95767c3833566a00faf6673a3f365dd194a65a3f96a6589e6d0648b31c763c0dad363794d0762c0d36d60e283725fe8db155faa0f485f007002
  | 8, 3 => 0xb6c6f64cb6b87180b6ad522db640ec43b5416367b3a73663b36f1e86b3294770b2840b19b270e6dfb1c03c6dafe6373aaf22ab5caec60e88adb40031ad2b887fac03c689a920f00ca9167427a8d2b317a850758ba7d6ccb2a7a34756a77df1eca7451c10a64c4c6fa6132c8fa437d960a34f92c2a2dc573ea1dd5d1fa1227608a0580e3aa0191daa9fdffdca9eb37de09e2ebeaa9d7dd3be9d5b548d9af4a6149ac5a49b9a24df759980045f98a02c33971b78fa96d0746a934110679250f5f5916cbbed90bb5efa9016997d8fd5b8278f7e85b78eb3789d8eaf71d78e6174548d7d2b808ca08ee28bfe1f158b313f378abc432d8a80765f8a59084f891d8b73
  | 8, 4 => 0xe5c202e2e5b9d19ce5b3348ae527729ee4ee52bee48b24f7e2b31bb3e04b7191df752a01df632782df4c7c1bdf333469df23b7b0deea97d0ded08536dcdb46dbdb1f1e4fda67937eda3e4308d92f797bd8f8205fd8bf007fd8a058a1d70629ebd6d9413cd303e22ad2ef6187d220727dd170931fd0deac72d0cad57cd0a58c92cfa4cb5dcf7e006acf539ec1cf2bfc21cb56f0a8c9317ce4c7bf2e41c78ef939c74fc98cc577fa23c401c7bcc397ce49c2838668c1c7c6d9c0b1d38bc07263b9c058511fc01f313fbeaa9bedbe9151c1be46a967be3cff8dbc61b383bb22517abaf6b536baf17c84bab74564ba7e2584ba6412eab917cd8fb8c5c946b76a8e48
  | 8, 5 => 0xfd5e2e2ffc959272fbf0e057fbdf11d5fbb7c077fb8c9ad2faea3f8cf8213c27f7705476f6b1a46cf5fca222f5c31063f589f083f4d53b27f4a87c20f3f7ad9df2d80fa1f2721ab8f1585dc2f110d2ecf0fd7c3cf08bbb4af041f989efbcf3f8ef56e089ef3c85c6ee9ef714ee936416ee40ed3bec49cb77ec3b263cec02065ceb6e52dfea52f08fea37daa7e9c11186e98519f3e955a311e8a21715e815afe5e7ab06f8e6c9add1e646e807e60659a2
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92fcbc2a3a1c2f82f95b777c4cfac905a35a31aba40a11191f49222e7707be7163e7b9511f56aa615615c4f4d0e586cdc5d4d8b8bdc475dbbe83dd5d1c13d421e4436c21e2330be63352eaf12402a92cbe4227957f715d5932112859ef012462f1e120d0f3e11f2fca40c51f0e90542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffaa0000aaaa0000ffaa0000aaaa0000ffffffff00000000ffffffff000000000055ffff0055ffff0055ffff0055ffffffaa0000ffaa0000ffaa0000ffaa0000ffffffff00000000ff00ff0000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaa00aa00aa00aa00
  | 0, 1 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa555555555555555555ff55ff55ff55ffffaaaaaaffaaaaaaff00aa00ff00aa00aaaa0000aaaa0000aaaa0000aaaa0000ffa00000ffa00000ffa00000ffa00000ffff0000ffff0000ffff0000ffff0000ffaaffaa00000000ffaaffaa00000000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
  | 0, 2 => 0xf0f0f0f0a0a00000f0f0f0f0a0a00000ffffffffffffffff0000000000000000ffffffffffffffffff00ff00ff00ff000000ffff0000ffff0000ffff0000ffff00000000ffffffff00000000ffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fff00ff0000000000ff00ff0000000000fcfcfcfcccccccccfc00fc00cc00cc00
  | 0, 3 => 0xff00ff0000ff00ffff00ff0000ff00fffff00000f0f00000fff00000f0f00000f0f0f0f000000000f0f0f0f000000000ff00ff00aa00aa00ff00ff00aa00aa00fcfcfcfcccccccccfcfcfcfcccccccccffaaffaaffaaffaaffaaffaaffaaffaaffff000000000000ffff000000000000ff00ff00ff00ff00ff00ff00ff00ff00
  | 0, 4 => 0xaaaaaaaa00000000aaaaaaaa00000000ffffaaaaffffaaaaff00aa00ff00aa00a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5ffffffffffffffffaa00aa00aa00aa00000000000000000000ff00ff00ff00fffafafafafafafafafa00fa00fa00fa00a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0ffff0000f0f00000ffff0000f0f00000
  | 0, 5 => 0xfffff0f000000000fffff0f000000000f0f00000f0f00000f0f00000f0f00000555555555555555555555555555555550000ffffffffffff0000fffffffffffff0f0f0f0f0f00000f0f0f0f0f0f00000aa55aa55aa55aa55aa55aa55aa55aa55ffaaffaaaaaaaaaaff00ff00aa00aa00ffaaffaaaaaaaaaaffaaffaaaaaaaaaa
  | 0, 6 => 0xf00ff00ff00ff00ff00ff00ff00ff00ff0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a000ff00ff00ff00ff00ff00ff00ff00ff00550055005500550055005500550055ffff0000aaaa0000ffff0000aaaa0000f0f0f0f00f0f0f0ff0f0f0f00f0f0f0ffff0f0f000000000fff0f0f000000000ff000000ff000000ff000000ff000000
  | 0, 7 => 0xffff00000000ffffffff00000000fffffcfcfcfcfcfcccccfcfcfcfcfcfcccccffa0ffa000000000ffa0ffa0000000000000ffffffff00000000ffffffff00000000ffff0f0fffff0000ffff0f0fffffff00ffff00000000ff00ffff00000000aaaaaaaa55555555aaaaaaaa5555555500550055ffffffff00550055ffffffff
  | 0, 8 => 0xaaaaaaaaaaaaaaaaaaaaaa00aaaaaa00ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa00f0f0f0f0f0fffff0f0f0f0f0f0fffffffaaff00ffaaff00ffaaff00ffaaff00ffaaffaaffaaffaaffa0ff00ffa0ff0055555555aaaaaaaa55555555aaaaaaaa5555aaaa5555aaaa5555aaaa5555aaaaf0f00f0ff0f00f0ff0f00f0ff0f00f0f
  | 0, 9 => 0xff0000ffff0000ffff0000ffff0000ffffff0000ffff0000ffaa0000ffaa0000f0f0f0f0f0f0f0f0f000f000f000f000aaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa0aaaaaaaaaaaaaaaaaaa0aa00aaa0aa00f0f0a0a0f0f00000f0f0a0a0f0f00000ffaaaaaaffaaaaaaffaaaaaaffaaaaaaffff0000ffff0000ff000000ff000000
  | 0, 10 => 0xfffffffffffffffffff00000fff00000fff00000fff00000fff00000fff00000ffffffffffffffff5500550055005500ffffaaaaaaaaaaaaffffaaaaaaaaaaaafcfcccccfcfcccccfcfcccccfcfcccccaaaa5555aaaa5555aaaa5555aaaa555500000f0fffffffff00000f0fffffffffffaaaaaa00000000ffaaaaaa00000000
  | 0, 11 => 0xf0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5fffffffffffffffffff0fff0fff0fff0fff0fff0ff00ff00fff0fff0ff00ff00ffffaaaaffffaaaaffffaaaaffffaaaaff00aa00ff00aa00ff00aa00ff00aa00ffaaffaaff00ff00ffaaffaaff00ff00ffffaaaa00000000ffffaaaa00000000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0
  | 0, 12 => 0xccccccccccccccccccffccffccffccffffffff00ffffff00ffffff00ffffff00f0f0f0f0f0f0f0f0f0f0f000f0f0f00000000000000000000fff0fff0fff0fffffffffff0a0a0a0affffffff0a0a0a0af0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0fffffffffffffffff0f00000f0f00000ffffffffffffffff5555555555555555
  | 0, 13 => 0xf0f00000f0f00000f0f00000f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0ffff0000fafa0000ffff0000fafa0000ffffffffaaaa0000ffffffffaaaa0000ffffffffaaaaaaaaffffffffaaaaaaaafffffffff0f0f0f0fffffffff0f0f0f0aaaaaaaaaaaaaaaaaa00aa0000000000fffff0f0ffff0000fffff0f0ffff0000
  | 0, 14 => 0xffffffffffffffffffffff00ffffff00ffff5555ffff5555ffff5555ffff555555550000555500005555000055550000ccccccccddddddddccccccccdddddddd050505050505050505050505050505055555ffff5555ffff5555ffff5555ffff000f000fffffffff000f000ffffffffff0f0fffff0f0fffff0f0fffff0f0ffff
  | 0, 15 => 0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc0000ffaa0000ffaa0000ffaa0000ffaafffff0f0fffff0f0fffff0f0fffff0f0ffffffffffffffffff00ff0000000000fff0ff00fff0ff00fff0ff00fff0ff0000005555000055550000555500005555ffffffffff00ff00ffffffffff00ff0000ff00ff0000000000ff00ff00000000
  | 1, 0 => 0xffffaaaaffff0000ffffaaaaffff0000ffff0000ffff0f0fffff0000ffff0f0fffff0000ffaa0000ffff0000ffaa0000ffffffffffff0000ffffffffffff0000fffffafa00000000fffffafa000000000f0f0f0f0f0f00000f0f0f0f0f0f0000ffffffff00000000ffffffff00ff00ffffffffffffffffffff000000ff000000
  | 1, 1 => 0xfffffff000000000fffffff00000000000000000ffffffff00000000ff00ff00ffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000ffff0000fff00000ffff0000fff00000aaaaaaaaaa00aa00aaaaaaaaaa00aa00ffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000
  | 1, 2 => 0xffffffff000f000fffffffff000f000ffffffffffffffffff000f000f000f000aa00aa00aa00aa00aa00aa00aa00aa00ffff0000a0a00000ffff0000a0a00000ff00ffffff00ffffff00ffffff00fffffff0fff000000000fff0fff000000000aaaaaaaaaaaa0000aaaaaaaaaaaa0000fffffffff0f00000fffffffff0f00000
  | 1, 3 => 0xff55ff55ff55ff55ff55ff55ff55ff5555005500550055005500550055005500ffffffffffffffff5555555500000000ffffffffffffffff00000000ff00ff00ffff0055ffff0055ffff0055ffff0055000000000000000000ff00ffffffffffffffffff55555555ffffffff5555555555555555000000005555555500000000
  | 1, 4 => 0xfff0fff000000000fff0fff0ff00ff55ff00ff55ff00ff55ff00ff550000ff000000ff000000ff000000ff00ffffffffffffffffffffffffff00ff000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0afff0fff0fff0fff0fff0fff0fff0fff0f000f000f000f000f000f000f000f000f5f5f5f500000000f5f5f5f500000000
  | 1, 5 => 0xfff00000fff00000fff00000fff00000ffff0000f0f00000ffff0000f0f0ffffffff00000000fff0fff00000000000000f0f00000f0f00000f0f00000f0fffffffffaaaaaaaaff00ff00aa00aa0000ff00aa00ff00aa00ff00aa00ff00aafffafffa00000000fffafffa00000000ffffffff00000000ffaaffaa00000000
  | 1, 6 => 0xffffffff00ff0000ffffffff00ff0000fafafafafafafafafafafafafafafafa5555ffff000000005555ffff00000000ff00ff00ff55ff55ff00ff00ff55ff550000ffff0000aaaa0000ffff0000aaaafff0f0f0fff0f0f0fff0f0f0fff0f0f0aaaaaa00aaaaaa00aaaaaa00aaaaaa00ffffffffffffffff0505050505050505
  | 1, 7 => 0xffffffffffffffff5555000055550000000000000000000055ff55ff55ff55fffffa0000fffa0000fffa0000fffa0000f0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0a0affff0a0affff0a0affff0a0a00ff000000ff000000ff000000ff0000000000000f0f0f0f000000000f0f0f0f00ff00ff00aa00aa00ff00ff00aa00aa
  | 1, 8 => 0xffffa0a000000000ffffa0a0000000000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a00000000ffffffff00ff00ffffffffff000000000000000000aa00aa00aa00aaffffffffffffffffff55ff55ff55ff55aaaa0000ffffffffaaaa0000ffffffffaaaaaaaaffffffffaaaaaaaaffffffff00000000aaaaaaaa00000000aaaaaaaa
  | 1, 9 => 0xffffffff00005555ffffffff00005555ccccddddccccddddccccddddccccddddf5f50000f5f50000f5f50000f5f50000000000ff000000ff000000ff000000fffc00fc00cc00cc00fc00fc00cc00cc00ffff000fffff000fffff000fffff000fff00ff00ffffffffff00ff00ffffffffffffffffffffffff0000ff000000ff00
  | 1, 10 => 0x55555555ffffffff55555555ffffffff03033333030333330303333303033333aaaaffffaaaaffffaaaaffffaaaaffff0000aaaa0000aaaa0000aaaa0000aaaa000000005555ffff000000005555fffffff0fff0f0f0f0f0fff0fff0f0f0f0f00000000055555555000000005555555500000000ffaaffaa00000000ffaaffaa
  | 1, 11 => 0xffffffff00000000ffffff0000000000ffffffffffffffff0000555500005555ffffffff00000f0fffffffff00000f0faaaaaaaaaaaaaaaaaa000000aa000000000000000000000000ffffff00ffffffffffffaa00000000ffffffaa00000000000f000f000f000f000f000f000f000fffffffffffffffff0055005500550055
  | 1, 12 => 0xfffffffffffffffffff0ff00fff0ff00ffff0000ffff0000fff00000fff00000ccddccddccddccddccddccddccddccddaaaaaaaaaaaaaaaaa000a000a000a000ffffffffffffffff5050505050505050ffffffffffffffffffaaffaaffaaffaaf5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f550505050505050505050505050505050
  | 1, 13 => 0xfffff000fffff000fffff000fffff0000000000ff00ff0000000000ff00ff00005555ffffffff00005555ffffffffffff0000ffff5555ffff0000ffff5555f0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f0ffffffffffffffff000000005555555500000000ffffaaaa00000000ffffaaaa
  | 1, 14 => 0xaaaaaaaaaaaaaaaaa0a00000a0a000000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0000ffff5555ffff0000ffff5555fffff0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5ffffffffffffffff0f000f000f000f0000000000000000000f0fffff0f0fffff03030303333333330303030333333333ffffffff00550055ffffffff00550055
  | 1, 15 => 0xfafafafaf0f0f0f0fafafafaf0f0f0f0fafafafaaaaaaaaafafafafaaaaaaaaa00aa00aa00aa00aa00aa00aa00aa00aaffffaa00ffffaa00ffffaa00ffffaa00000000000000ffff000000000000fffff0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f500000000fffff0f000000000fffff0f000000000ff00ff0000000000ff00ff00
  | 2, 0 => 0xffffff00ffff0000ffffff00ffff00000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0affffffaaffffffaaffffffaaffffffaaaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0fffff000fffff000fffff000fffff000ffffffffff000000ffffffffff0000000f0f0f0f000000000f0f0f0f00000000faaafaaafaaafaaafaaafaaafaaafaaa
  | 2, 1 => 0xfffffffffafafafafffffffffafafafa0f0f00000f0f00000f0f00000f0f0000fafafafa00000000fafafafa00000000aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ffffffffffffaaaaffffffffffffaaaaffffffffaa00aa00ffffffffaa00aa00fffffffffff0fff0fffffffffff0fff0ffff0000ff000000ffff0000ff000000
  | 2, 2 => 0xffffa0a0ffffa0a0ffffa0a0ffffa0a0fffffff0fffffff0fffffff0fffffff0ffffffffffffff00ffffffffffffff00fffffffff000f000fffffffff000f000fffffafafffffafafffffafafffffafafafaf0f0fafaf0f0fafaf0f0fafaf0f0fafa0000fafa0000fafa0000fafa0000ffffffffffaaffaaffffffffffaaffaa
  | 2, 3 => 0xffffffffa0a0a0a0ffffffffa0a0a0a00f000f000f000f000f000f000f000f0000f000f000f000f000f000f000f000f0faf0faf0faf0faf0faf0faf0faf0faf0ffffff0000000000ffffff0000000000aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0ffffff00ff00ff00ffffff00ff00ff00aaaa000000000000aaaa000000000000
  | 2, 4 => 0xfffffffffffff0f0fffffffffffff0f0fafaaaaafafaaaaafafaaaaafafaaaaafffafffafffafffafffafffafffafffa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x2008020009a82408020080140c040400400a06020040012505044200207a81808020083940c0d0100418a0605808020050502410010028180e020080140c02008000aa040180802005
  | 6, 0, 0 => 0x3028302200885800060200802005030102a010784980c0a06808020f605068060200801840150c074020f60507c04010785980c0b0a808020f6050242a080083d83c180e8041e1660506804010004d8141c0d8081e166030280802008018141a04808020060c8602e010785981215010041e146
  | 6, 0, 1 => 0x188605c010785980c3001004180060302850020080185e18170045a166048102a020083d8302b0083c581660c854302b0083d80c040a820020f60302804011505980c0a14808020f6050a02a020089d80c1813008020c60302830011285981409010041e2460502404010788d80c1a0200802006
  | 6, 0, 2 => 0xc074020f1d85987415010041e1460506004011c85981415010041e386030286e01078598081501808020f60302830360080185e2e0083c6a166050242a020083d80c04010041e246030280401000d180c04010041e2361986056010785981418190041e16605054221b0103d80815010041e136
  | 6, 0, 3 => 0x3010300200801840180e8045a1660506004012105980c180100482166030540401078158141c158041e166030102a0200801814090a808022d60306080010785987e18010041e1660c8607c2b078598143d0a808020f60302830080080180c040a808020f60302830100103d830020083c78166
  | 6, 0, 4 => 0xc86094010785980c490a808020c6198602e0107859866180d8081e1660c86056011685980c18240080247610074020f1a85980c0a23008020060c860020f2285980c070a808020f6050e82a020083d81409010041e006030102a02008b585e150c0b8020f60302888020080180c0a21808020f6
  | 6, 0, 5 => 0x3060040129059814090a8041e126030283408008018302e0083ca2166051402a020083d80c1a01004001460313c04010785980c0a0d004001260313830020080180c0a0d008020e603028304d0093180c04010041e0060c8ac020f1a85980c0a24808020060302830020092d81415088ac020f6
  | 7, 0, 0 => 0x3170b602008302ce0a0a8c004010784dc14310c008020f0b3828b411010041e1672c82830580083c2ce0a14060040113859c0c0a0c160022d0b38181411010041e237030288815010041ee062b95830020083dc5e0a0c008022d0b38181418010045a557031503002008302ce060505430530103dc0c18298081e140b38005e18170041e166
  | 7, 0, 1 => 0x506036020784c2ce6305060020f09059c0c0a23054040107b81814150c188020f703060c401078502ce06050c004010788dc0c0a01184020f1ab8181402009805a357030282a01078486ae060083c24350a059c0c0a0c17c020f0b38181418158045a16705070041d0083c2ce0605178304d0083dc145d08808020f0b38180818040041e167
  | 7, 0, 2 => 0x3028b001078d42ce06050600401079a5c0c0a04854040107b9a03218010041e167030282a180119c1ee062e060020c09059c1415018c0040107b8bc14020083c6a167031986001078482ce0605060040107839c0c15180085c0107b82830011684826167030282a18328041ee0902060040107859c0c0a0c008020f3238182a020083c6a147
  | 7, 0, 3 => 0x3060e001079bc2ce060c008020f00051c0c6e0c0b8020f0b38188830010041e16705060221b0103c2ce0a0c14c040f09859c0c5c0a8600401063818da18010041e1673602830170083c2ce0605060020f00049c14150c008022d09b9ac6618010044e167350282a180e8041ee18010045a1409859cd4180e8041e140b381030020083c26167
  | 7, 0, 4 => 0x30283802008b42ce060c008020f30051c0c200c008022d0b3818ec1801004ea167030289215010041ee6b0500802271a859c0c0a0c008e80f0b38281218010041e167030283002008905ae0605060020f30049c0c0a0c008022d11b818141800884e61670c860042b0083c2ce062e060040139059c0c0a158041e350b382830020083ce2167
  | 7, 0, 5 => 0x31f42a18170041ee0605060f80107849cd80a0c008020f0b3818f630010041e167030600401061e82ce0619870040107859cf20a088041e120b382830020083c70167050540401078d426e020083c6a1409859c0c200c074020f0b38181415010041e78705060c4010784c2ce0a0a8600602008b5c0c770c120040107b828020f090d426167
  | 7, 0, 6 => 0x18141a0100400c0605060020f41059cb8180100418130b399860020083c261674082830020083c46e060c1f0040107851c0c0a0d054020f0938189c150c008020f71d0600401078502ce0605061000107849c0c0a0c008fe2d0b3964145b010041e1673c8440401078502ce060c008020f3f059c0c0a2d808022d0b381814150c00802477
  | 7, 0, 7 => 0x46860040107a302ce0645860040107859c1411010041e8a0b3a2430020083d101670505406020083c6ae870c860040107859cd85c0c008020c0b38190c18010041e167030800401078d42ce060d054040107851c1418010041e0009b8183080010041e1470321430020083c2ce8405070040107859c141c010041e270b3a0c1418010041e167
  | 7, 0, 8 => 0x35828300200a442ce590505430020083dc0c560c0041e120b396430020083c281674806430020083c2ce0602060040107859c0c0a0c088040107b818141a0a820020f705080301d0083c2ce8f05060040107859c0c190c0ac020f0b381814150c008024c70505430020083d1ce0a0c008020f3004dcb20a0c0041e120b38282a1101074020f7
  | 7, 0, 9 => 0x4b82830020083c2ce6b05060360207859c0c5b010041e0c0b3818141801258022d7030cc2a18010041ee0a4905430020083dd2418010041e140b382812020083d2a167031582a18010041ee7d0c0b8020f09859c0c940c008020f0b380014090a808020f60506006020083c00e0649854040107851c0c330c0041e120b382924180083c24167
  | 7, 0, 10 => 0x302830020083d3ae0605060026016849cd60a0e00802270b39b814180e8041e167050f430020083c2ce0a0d05404010784dc0c0a2d960020f0b38283080010041e1370506004010784d38e0605060100116859c0c9b0c008020f0b3828307c010041e1370302830020083d34e06050102a020083dd320a0c00802980b382834090a808020f7
  | 7, 0, 11 => 0x30282a11010045ae00100603a010785980c93010041ea50b3a90141801808020f73182830020083c2ce060506804010788dc0c1801184020f0a38183002009805a1470305430010784828e0605060020f51859c14190c0ac020f0b38281218010045a167408282a18010041ee0651284020f0a059c141850008020f0b3818149f010053c167
  | 7, 0, 12 => 0x52b42a18010041ee2f0c008020f0a059c0c18170041eac0b39b01418010045a167030281001078d42ce0a0d05406020083dc0c0a0c2ac040107b81814020083d54167420643002008b42ce0a54860040107859c14a80a860040107b8bc14180083c2416705060040107a9c2ce060c008020f02859c0c0a53008020f0b3818141a010041e247
  | 7, 0, 13 => 0x30605601078502ce0a04808020f1a859cb218010b8020f0b381860020083d6216703010040107a542ce6c19860040107859c0c0a0c008020f58381830020083d5e16703060040107ab82ce06050546002008b5c000602054040107b01814150c160020f71986004010784c2ce060c160020f0a059cac18010041e130b38bc14150c008020f7
  | 7, 0, 14 => 0x30296c01108d42ce0a0c008020f5a859cd60a0a860040113b9ac30020089c281670302968020083c2ce000c86056010785990819010041e350b382944a10083c2616703028301b010b42ce060c008020f59859c0cb20c0b8020f0b39ac14180089c24167420282a11010041ee0a0a84404010789dc0c1a02054040107b81814150c0ac020f7
  | 7, 0, 15 => 0x30283053010b42ce0605044040107801c0c1a010052a140b38180e18010041e1670a86004010785026e0a1d060040107859c0c040c008022d0b381814020083d70167360280401078d42ce06050604c020083dc141801184020f09b818141a00a5424167050600401300b426eb705060040107859c14150c0041e1209b860020f0905026167
  | 7, 1, 0 => 0x505430030083c24e060c008020f12051c0c0a0e0041e120b38182a30010041e0c7032f430020083c2ce0610060020f09059c0c18010041e230a381814280a808020f705060b0010784c2ce0605060020f12049c0c0a0c2f0020f0b381976180083c24167030282a020083d74e0605060020f0908dc14180e8041eb90b38183c18010041e167
  | 7, 1, 1 => 0x30283062008b42ce0605060040107b11c0c0a61860040107b8543003010041e147030700401078502ce06050c0040107801c0c0a008b424350b381840150c008020f705060040107b082ce840c860560107859c1418158041e130b3828300200b058016703028340800a542ce0605060040107afdc0c0a0d8081e350b38181418010041ebe7
  | 7, 1, 2 => 0x315830020083c2ce060c008020f0a321c0c0a298081e350b3b1c1418010041e16705068120200a542ce06050540401078d1c0c0a0c0041ec60b3818145b0083c24167030292615010041ee0a0a860040107b15c0c0a0a808022d1ab8180401168d428167030100401078d42ce0a0c280040116859cb20a0c008020f0b38181418010045a9d7
  | 7, 1, 3 => 0x2e1643002008302ce06330c0040116859c0c30010041ecc0b3828340200a542616735028301d008b42ce060505430360083dc0c5b010041e140b3818141b658081e1670c860040107a442ce0a0c044560107859c0cca0c008020f0b38186618010041e1670524830020083c2ce0619860c40107859c0c490c008020c0b38299215010041e137
  | 7, 1, 4 => 0x1006004010784c2ce0a0c008020f1204dc0c0a310041e350b381814180103dac1670306004016ab502ce0a0c008020f69859c1418010041e2309b829a4180e8041e16705060040113b442ce6c0c860040107859c0c0a0c008020016b82830020083da01676782830020083c2ce06050682a0200801c0c0a0c0099c0f0b381830cd010041e167
  | 7, 1, 5 => 0x514030020083c2ce0a0c00c04010788dc0c7d0c0b8022d0b38bc1418010041e16719860041d0083c2ce062e008020c1a859c0c0a0d0600401003b681418010041e16703029420107b642ce0a010045a3509859cd40a0e8041e350b38181418010041ed8703028ae18010041ee6b0506004016b859c141c010041e130b382830020083ca2167
  | 7, 1, 6 => 0x3029c4180100400e0605061c20170059dbe0a0a860040107b8181418010041ede7030282a18040041eedd05060040107859c0c18040041e140b381814183e008022d703068080200a542ce0605060040107b71c0c0a0c008020f6db828b6020083c261670306004960083c28e7905044040116859c0c2f0c0b8020f0b381814020083c00357
  | 7, 1, 7 => 0x420643001078482ce067305430020083dc14090a860040107b82430020083c281670316c042e0083c2ce0605060040116afdcd60a0c18802270b38181415088041e127031703058008302ce060506004e507859c14090c0041e120b381814020083cc0357030283415010045ae0605060040107b91c0c0a0c200040116b8181418010045ae37
  | 7, 1, 8 => 0x30282a185b00442e060c2d802210a059c1418758041eea0b3a1032150c008020f72c8283002008b42ce6c05060020f09059c14190c06c040f0b3818fa2e0083c6a1670305422020083c28e060530c3002008b5c0c0a0c008020f74b82830020083dd01675b8280401078d42ce06051682a020083dc0c0a64854040107b81814e70c008020f7
  | 7, 1, 9 => 0x506004960083c26e840c008020f16059c0c330c008022d0b38292418010045a1677802830020083c2ce060c008020f77859c14090c020020f0b3818ac18010045a16705044040107bb82ce0a0c008020f76859cd80a0a860040107b8bc1418170041e167360600401078502ce0605054600107849cd60a0c0ac020f0b3819d818010041e167
  | 7, 1, 10 => 0x302804014a8d02ce0605060020f093cdc0c0a0c008ce0f11b8181418010041ef270302838620083c2ce0610060040107859c0c0b0c008020f0b3a48ac18010041e167030619a02008b42ce0a0c020020f09859c0c0a0c008020010b9f45e18170041e167030600401078ec2ce065d860040107859c0c1518008020f0a381814180103de2167
  | 7, 1, 11 => 0x35080301d0083c2ce0a64808020f7c059c0c0a0c008c20116b81814150c0045a12703060022d090502ce0602060020f09059ca80a0c00802270b396414020083c6a1670302834020083c00e0605054301b0103dc0c180d8081e140b38181418010041ef770302944a1008b42ce0605060020f7b059c0c18010041ef50b381814187a0041e167
  | 7, 1, 12 => 0x2c8600401078302ce060a860040116851c0c040a860040107b81866020083c6a167052480401078d42ce190c008020f7d859c0c0a0c008020c0038294492508041e167030282a02008b53ce0605061f40107859c0c56010041e350b38282a11010041e13703288aca10083c2ce0a0c008020f7c859d08330c008020f0b38cc30020083c4e167
  | 7, 1, 13 => 0x2830b60088426167
  | 8, 0, 0 => 0x50600401078d4261682e1641418010041e1680302830020083cf0168031701418010045a168030282a18010041e2d8030600401078b4281680302830b60083c241683c82830020083c26168030289218010041e1680306004016a83c281680302830fe010041e1680302830020083dfa168030283001078b424168033f01418010041e168030283218010045a168030280401078486a168
  | 8, 0, 1 => 0x3060e0020083c281680302830020083da21680302834150c008020f80306830020083c281680302832020083c6a1680302830020083d7216805060041d0083c26168420283218010041e1680506430020083c4e1680302830ff010041e1680302834180083c2416803060040107851a81680306004010785118168030282a185b008020f83582830020083c26168030616c020083c28168
  | 8, 0, 2 => 0x30283418040041e168050600401078b4261684201814180083c2416803029c4150c008020f80302830010789c241680506022020e8041e168810181418010041e16803028300200b041e1680317014020083c6a1680306430020083c181680302830020083e02168000181418040041e1670302830020083db2168030283100010041e16800018141801258020f73e82830020083c26168
  | 8, 0, 3 => 0x317014182c0041e168350181418010045a16800018141508808020f70302830e1010045a168034141418010041e1680506004010784d801684201814150c008020f8000281218010041e1674201830020083c28168030282a18010041e2780306004010789c281680324c30020083c281680302830020083e08168050616c020083c261680317030020083c181680340c1418010041e168
  | 8, 0, 4 => 0x341c1418010041e16800018141518008020f70506004010784d1016803029a418010041e1680302830020083d581680506830020083c261680302830020083d62168001b01418010041e167030283002008b4261683501814180e8041e1680001814185b00442167030283002008b428168030280818010041e1680302830020083e0c168002103218010041e167050681218010041e168
  | 8, 0, 5 => 0x30280401078d426168000181418008b4241674202830020083c26168030280401078d4281680506004010789c261680302830020083df6168850181418010041e168030296418010041e1680001814180d8081e1673501814020083c6a168030283011010045a168848181418010041e168030282a18010041e21803060040107884281680302a1018010041e168358181418310041e168
  | 8, 0, 6 => 0x3028300200b541e1680317014180100418168031981430010041e16803028300200a545a168000181418298081e1673c8181411010041e168030282a18010041e0c80306004010783028168030283030010045a1680001814150c008022d7000183002008b428167030294418010045a168000180818010041e1670302830020083ce616803060040107850de1680302830010783024168
  | 8, 0, 7 => 0x858181418010041e1680302830020083d801680302830020083d18168030280401078d4f0168031501418010041e168030282a18010041e12803060040107848281683582830020e8041e168030282a18010041e238052892418010041e168420283011010041e1680302830020083ce41680506022020083c4e168030680818010041e16803288ac18010041e168030280401078d5fa168
  | 8, 0, 8 => 0x31641418010041e1680302830020083d74168031981418010045a1680302830020083d981680302830020083e18168000181415010041e357000180401078d4281670302944020083c6a168031a01418010041e16803170145b010041e168000181418310041e1670302830020083dae1680302830020083da8168000181401078486a167030283002170045a1680506004010788426168
  | 8, 0, 9 => 0x18b818010041816700018cc30010041e167030292418010041e168030293e18010041e16805060040107830261680306060020083c1816803028310d010041e168000283002008b426167001a814180e8041e1670302830020083d10168030285018010041e168031f41418170041e168030283002508045a168030283070010041e1680302832180083c24168030600401078514a168
  | 8, 0, 10 => 0x317030020083c28168880181418010041e168050600401078482616803028bc150c008020f80302830020083c58168878181418010041e16803028042e0083c6a1683602830020083c18168031d81418010041e168000181418010041e0070317014180083c241683c8181418010045a1680302830010784a1c1680302830020083cc02d80302832150c008020f80306430020083c28168
  | 8, 0, 11 => 0x18fa18170041e1674c8181418010041e1680302830020e8045a168030283112010041e168000280401078d426167358186618010041e1680532430020083c261680319814020083c6a168000181418010041e607350184018010041e1680302830020083c68168030283111010041e168030292618010041e168358181418010045a168030283002008b46a1680317014150c008020f8
  | 8, 0, 12 => 0x3581814020083c6a1688a0181418010041e1680302830020083ddc1680506430020083c261680302830020083cf4168421ac1418010041e1680001814183e008020f73582830020083c4e1680321c1418010041e168030bc1418010041e168030286618010041e168001e41411010041e167031f41418010045a16803028ac18010041e1683c81814020083c6a1680344c1418010041e168
  | 8, 0, 13 => 0x3028300107848261683501814150c008020f83501830020083c28168030643002170041e168358181418010044e1680506004010784dd4168030283001078482816803028041d0083c6a168480181418010041e1683501814180083c241680302830b6010045a1682e02830020083c261688a8181418010041e1680302834020083d2a16800018141a0a808020f700018141840008020f7
  | 8, 0, 14 => 0x30280401078b46a168000186618010041e1674681830020083c28168000292418010041e1670345c1418010041e168030283418010045a16800018ac18010041e167031703002170041e16805061d6020083c26168030282a18010041e1380306004010785026168031dc14150c008020f8030282a18010041e148034581418010041e168001641418010041e167031f414020083c6a168
  | 8, 0, 15 => 0x302830020083d301680001814a2508041e16703028ba18010041e168030282a1801134020f80302830020083cea1684482830020083c261680306022020083c28168034641418010041e16803028b418010041e168030299218010041e168031d81418010045a168030296c020083c6a1683e8bc1418010041e1680302830020083e301680302830110083c24168030293e18010045a168
  | 8, 1, 0 => 0x302944150c008020f80328830020083c281680302830020083e341683502830020083c2616803028300107a54241680302834020083c6a168030280401078d57416800018141801184020f70302830300083c2416800018141801004c02d70001814150c0041e12700018300107848281670302944180083c24168420181418010045a1680302830020089c5a168030282a1801808020f8
  | 8, 1, 1 => 0x181418158041e1674201814020083c6a168030283002008845a1680302804010789c6a1680302830020083e1c16835818141c010041e1680001814182c0041e1670302830010784a021680346c1418010041e168000bc1418010041e16703060040107a54281680506004010784df01684c8181418010045a16805060040107850261680306060020083c28168000182a18010041e147
  | 8, 1, 2 => 0x30288818010041e1680302830eb010041e1680302830010784a0c16800028300107848261670319814150c008020f80319830020083c28168030280401078d63a168001ac1418010044e167030283002008b5c01680319814180083c24168030283002008b53c1680506022020083c26168030284018010041e168030282a18010b8020f803028311c010041e16803060042e0083c28168
  | 8, 1, 3 => 0x30282a18010041e008030280401078846a168030283001078486a1683c81814150c008020f83c81830020083c281680302830010784a3c16805060040107a5426168030283002008305a16800018141a010052a1670506060020083c261680506430020e8041e1683c81814180083c24168000282a18010041e13700060040107850261670528830020083c261680306004a10083c28168
  | 8, 1, 4 => 0x30606002170041e1680506004016083c261683581814150c008020f83581830020083c28168030600401078d4281680302830b60083c42168000181418010041e247030283002008b424168030288c18010041e1680302a4018010041e168000181418010041e2378f8181418010041e168420181418158041e168032241418010041e1683581814180083c24168031b81418010041e168
  | 8, 1, 5 => 0x3060041d0083c281680302830020083d22168000181402008b46a167030283002008b530168910181418010041e168030283002008b4ea168030281218010041e1680302830020083d14168030283121010041e1680302830e1010041e168000282a1801808020f7030282a1824008020f805060042e0083c2616800018141c010041e16703028f618010041e168000184018010041e167
  | 8, 1, 6 => 0x5201814150c008020f8360181418010041e168031f414150c008020f800018145b010041e167031f430020083c281680506004a10083c26168468181418010041e168420183218010041e1683302830020083c26168030280401078306a168031f414180083c24168030282a1801074020f8
  | 9, 0, 0 => 0x31f41418010041e1680302830020e8041e168358181418010041e1680302830020083c6a1683c8181418010041e1680002830020083c26167030283002508041e168031981418010041e168030283002170041e1680302830020083d2a168030283030010041e1680001814150c008020f70001830020083c28167030294418010041e1680001814180083c24167030283011010041e168
  | 9, 0, 1 => 0x302830020083c261680302830020083c28168350181418010041e168031701418010041e168030283218010041e1680001814020083c6a1670302830020083c241680302830020083c18168000181418010045a1670302830020083c42168420181418010041e1680302830020083c4e168030283418010041e1680302830b6010041e1680302830020083c5a168
  | 10, 0, 0 => 0x181418010041e167
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xfffa807ffc823fff5091fff90a7fffffea00821fffffffa8010000015fe000df70002bdb8001bd7fff500fff9047ffea123fff214ffffffd401043eb5ff6f500200579796bcb5e795e5f2fcf2cfcf173736b9b59e75cf66f1e6dd3f78aeaff57ffffe0615edd5ccfeb
  | 0, 1 => 0xc5757fabfffff17aaffeafffff9d45402a000007e7a848a8cc053fffffffffffffad7fdbff99fd78ae00057f90462f401215ff214ffaa807fe8823fdf5091ffb90a7ffd403ffe411fffa848fffc853ffffff500410fffffffd4008015e5e5af2d79e5797cbf3cb3f3c
  | 0, 2 => 0xaf2f2d7969862bcbe5f9e59b0a7fffffffffffe0100092002008bfffffffffffffad7fdbff99fd6000aff0006fb80015edc000deb0000002bfefbc0000000affdffa86869434a186a1a0d030d3030fea3fc1500400fa57f92d400801ffffffedaefbfd6bfedfb4cdeb
  | 0, 3 => 0xfa8ff0547d0bfe95fe4b51da1b7fd5403eb4411fefa848facc852bcbcb5400410af2f97e5000801f51fe0ff07e07d2bfc97fc4fc9fffffff6d77dffffffffdb76fdfffffffffffffffffffffffffffffea01500000fffd4245400001f51fe0ff07e07d2bfc97fc4fc9
  | 0, 4 => 0xc5757f800104317aaffe0002007fffffffffffff5affb7ff33fae5696b4b5af3c953ad7e2d67e79ffffffffffffe0615edd5ccfeb000000000000014a009001980a77bfbffdfffffd58f7b7f733fae1494b4a5af3c852a97e2967e79fff500fad1047ffea123eb3214
  | 0, 5 => 0xffffad5401043ffff5f95002005795003cb44115e5a048f2cc850ea2a015000003a154005400000000aff57ffff80015edd5fffffaf2f2d7969862bcbe5f9e59b0a6002b815c1f8180857255713f27fffffffffffffad7fdbff99fd7ffffffffffffffffffffffffff
  | 0, 6 => 0xaa5f22f917c0eaa1e44de44785579796bcb5e795e5f2fcf2cfcf015c03e01f03f05a806d007606c00000000000000000000000000fffa807ffc823fff5091fff90a579796a94a9a75e5f2fca53130ffebeb5500410ff7fd7e5400801f51500ff01007d2aa003fc4200
  | 0, 7 => 0xfffa80540279ffff50915004f5ffffffffffffffffffffffffffffebff5500410ff7fffed400800000aff57fb0c00015edd5ff61400057f82977dc000af6e0a66f5fd47ffea00821f4affb7a80100315d5fe000410c5eabff800080000000057fdf7800000015ffbff
  | 0, 8 => 0xc5757fabfffff17aaffeafffffffd7febff5ff9feffffdffdfff543434a1a59e750d068186993d7ffffe0ffffe47ffffdb7ffffddffffffffffffffffffffffffff9d45403fff7de742a800fffeffcea3fff500df73a17fdbd401bd75e54a5f2d165d796952fcb32d7
  | 0, 9 => 0xfa8a8fff808dfe955125fe21117ffd403ffe411fffa848fffc852bcbcb5e5af3caa0795a7901e518aeaff57ffffe2f55ffd5fffffc5757fabfffff17aaffeafffffd79796bcb4c315e5f2fcf2cd853fffffffffffffffffffffffffffff500fff9047d6aa003fcc200
  | 0, 10 => 0xffffffffffffffff51b5fff91b7fd5403ff4411fefa848ffdc853ffffffffffff3a954495410045fffffffffffffffffffffffffffffedafffefbffffdbd7fffdffe2b80015fe4118bd004857fc85000014aaffbef0000281abff7ffffffffa802087ffffffea00400
  | 0, 11 => 0xaf2f2d796bcf2bcbe5f9e59f9e7fffffffffffffffffffffffffffebff5fe0fd0ff7fffeff89f93fffffffffffffffffffffffffffa8ff07f83f03e95fe4bfe27e4ffffffffc1fa1fffffffff13f27ffffff500410fffffffd4008015e5e5af2d79e5797cbf3cb3f3c
  | 0, 12 => 0x5cdcdae6d679d77f9bd79bfcfffffff83ffff91fffff6dfffff76bcbcb5e5af3caf2f97e7967e780000000000002abc35243770d5ffffffd69534ffffffff5a6261d79796bcb5e795e5f2fcf2cfcf3ffffffffffffafad06d797646dffffffffffff9d4aa24aa08022
  | 0, 13 => 0x52d00034d0000a5680006947fffd6beb5e79ffffafcfacfcf3ffea01fff208fffd4247ffe429fffffffffb0c7ffffffffff614fffffffffffffffffffffffffffffffffeb5e79ffffffffacfcf315d5feafffffc0c2bdb8010845ffff5afffb0c7fffebf3fff614
  | 0, 14 => 0xfffffffffffffffffffffffffffffd403ffe411fffa848fffc850ea2a015000003a154005400000b9b9b5cdacf3ae7b378f36e9fb108080040000040410001000001d47ffea01bee742ffb7a8037ac01400aaffbef00800012bff7ff5e5efff2d7ffd797dfffcb3fff
  | 0, 15 => 0x7ededaf6d679dfbddbc7db74fd8002bfc001bee00057b700037affffeb5ffff3cffffd7e7fffe79fffffffffffffd6bfedea08422ffaff07febf23fdffedbffbfee800000000000000000000000003fffffffe0fd0fffffffff89f920ae01f00000802d40368000000
  | 1, 0 => 0xfffffffffd863ffffffffffb0a7ffd403ffe597fffa848fffcb5fffea01fff208fffd4247ffe429fffffffffb0c7ffffffffff614ffffffd401043fffffff500200286869434a000a1a0d030d30003ffffff500410fffffffd466829fffffffffffffd6aa24bfcc222
  | 1, 1 => 0xfffffd5401043ffffffb50020000000015ff7de00000005732fafffffff500df7fffffffd401bd6000aff00020800015edc000400fffa807fe8823fff5091ffb90a62babfd5c1fa18bd57ff5713f27ffea01fffbeffffd4247fff7fe00000057f904000000015ff214
  | 1, 2 => 0xffffffd41504ffffffff5042017ffffffffffff550f2b6f223cab0015c0ae0fc0c042b92ab89f93fff500fad1047ffea123eb3214fa8fffff83fdfe95ff6ffe27f5ffd7feaa00821feffffda80100315d5feaff618c5eabffabfec29fffffffad30c7fffffffeb3614
  | 1, 3 => 0xfa8ff07f83f03e95fe4bfe27e49d45402a00000742a800a800003ffffffffffff3a954495410045ffffffffffff804002495ccbebfffa807ffc823fff5091fff90a00000000000000a5004857def77ffffff500410fffffffd400800751500a800001d0aa002a00000
  | 1, 4 => 0x2beafb00000000afbdfefd47f83fc1f81f4aff25ff13f240015c0000dc00002b928001b93fffffffffffffffffffffccfeb50d0d2869430d4341a061a6061ffd7febff5ff9feffffdffdfff6a83c81e40f00aa079127901e117f5f5aa802085f9febf2a00400
  | 1, 5 => 0x57d00037d0000af6a0006f48002bfc001a6800057b700034a3ffffff500410fffffffd4008000000a50000618000140c0000c3fffffffffffffeb5ff6ffe67f582b807c03e07e0b500da00ec0dbffffff500410fffffffd400801ffffffa802087ffffffea00400
  | 1, 6 => 0xffffffd47d063fffffff51da0a77bfbffdfffffdfdf7fff7ffffcea3fff5004103a17fdbd400801f51fe0ff07e07d2bfc97fc4fc900057f80037dc000af6e0006f5ffd7d6bff5e79feffafcffdfcf315d5c0afffc8c5eabb6abfffbbffffffffffff88482248208022
  | 1, 7 => 0xffffffffffffcea5512550401100000000000007e7a848a8cc053ffea01fff208fffd4247ffe4295e5e5af2d7ffd797cbf3cb3ffffffad2fffcb2ffff5a97fff96b82b800003e0100b5004800ec0500000000a50c3000000002981860ae01f00f81f82d4036803b036
  | 1, 8 => 0xffffad5401043ffff5f9500200286869434a186a1a0d030d3030c000000affbef05280242bff7fe00000000000002940120033014fffffffffffffeb5ff6ffe67f5e2b80015ff7df8bd004857fefff15d5feafffffc5eabffabffffe00000057fdf7800000015ffbff
  | 1, 9 => 0xffffffd401043fffffff5002002e6e6d736b3ceb9ecde3cdba7eefeaa01f5a208bf3d4247d6642800001f00001b80000248000022fa8ff07683703e95fe4bda26e4fffd417ffe417fffa84afffc85bea3fc1ffffeffa57f92fffffffffffffffffff80415edc008deb
  | 1, 10 => 0x3a8a807ffefbce855001fffdff80009280008200001214000100315d5feafffffc5eabffabffffe000aff0006fb80015edc000deb000000000279c00000000004f5ffd7febeb5e79feffffdfacfcf00000000000000000000000000000000057fdf7800000015ffbff
  | 1, 11 => 0xffffffd401043fffffff5002007fffffffffffe0100092002008bffffff5004d3fffffffd4009878aeaff57ffffe06002495cc222000000000000014aaeda019eeeffffffea00821fffffffa80100001400a00500300800010010005ffffffffffff80400248008022
  | 1, 12 => 0xfffffffffffffffffffffffffffffd403ffe411fffa848fffc85173736b9b59e75cf66f1e6dd3f78aeaff57ffffc0414ad9488f2affffffffffffcaa141254040117fffffffffffffffffffffffffefebeb5f5af3cbf3fd7e7d67e78541400a0000015028002800000
  | 1, 13 => 0x557f80177dc020af6e0046f5800000003e05e000000000ec0d8000000affbef00000002bff7fffff500fff9047ffea123fff214af2f2d7bffffebcbe5f9efffff80000014b5658000000052cecf3ffffffffffff0080049001004400000057fdf7800000015ffbff
  | 1, 14 => 0xc5757fabffffe16a01b4a5d91b286869434a186a1a0d030d3030c0015fe000df70002bdb8001bd75e5e5af2d79e5797cbf3cb3f3cffffffffffffd4341b261a60718000000000000a0a5f250d1372400000024a20800000000922409ffffffa802087ffffffea00400
  | 1, 15 => 0xef7f7ff96bcf3bfbefffe59f9e77bfbffdfffffdfdf7fff7ffffc15c03e01f03f05a806d007606dffffe0ffffe47ffffdb7ffffdd000000000279c00000000004f5d79796bcb5e795e5f2fcf2cfcf0000000affb2c00000002bff6780000005705e0000000015c4bc9
  | 2, 0 => 0xfffff07ffd823ffffedbfffb0a202829414a1868180503053030fffffffffffffffffffffffffff8a4afa57d7fe62b55ff55f7ffdffffa07fffc23ffff4d9ffff8e7fffffffc0c21fffffffff1180143434a10000050d06818400001defefff7fffff7f7dfffdfffff
  | 2, 1 => 0xffffffffffffffffffffffffffa86840034a000a1a08000d30003bdfdff400410efefbffd0008018aeaff52d79e62f55ffd4b3f3cffffffffffffffffffffffffffffffffffc1fa1fffffffff13f27ffffffffaffcfffffffffefffbfff500ff01007ffea123fc4200
  | 2, 2 => 0xffffad7fffcf3ffff5f9ffff9e7ffffebfffff9ffffffdffffff7ffffffffffd8ffffffffffffbbfffffffa07887fffffffe80f08fffffffffffffffffffffffffff7bf96bdffe79dfdf2fcf7ffcf3bde801eff208efed0247bfe429ffffffffffffffffffffffffff
  | 2, 3 => 0xfffffffd6bcf3ffffffff59f9e2840680340180a0a0d010d1030414803401a03c052806c0066069de5efaf7d7fe77b7dff7df7ffdfffff05401003ffffedb50020062ba9695ffe798bd52fc57ffcf3ffffc1fe0fc0fffffb6ff89f938ae00000000062f40120000000
  | 2, 4 => 0x7fffffffffe79fffffffffffcf3bdfdffefffffefefbfffbfffffffffffffffffffffffffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf03000018c003c3a00000678007fffffc000001fffffff00000003f3ffe01cfff0f17fff8061fffe06000ff180078740003fcf000ffffff8000003c01fe000000000787863c31e781e0f0fcf0c3cf03333299948a20cf6671e65d177806063031baee0000c000c0740
  | 0, 1 => 0xc03031818dd7703a07fe067bbf9fe7e73f391447fffcfffcfe2ffc0c0c7fe375df0001807f80e81806000031800607400000cf000f000007f80003c000001fe00007ff8003ffe001fff0000fffc003c0ffc6000000f0effff8000000001e00f0078e0003c3f3c00f3c
  | 0, 2 => 0xf0f0c00000003c1e1f80000007fffffffffffe00000000000003fffffffffffff007f807f81f80001fff0007ff8003fffc000fff0000007fffffc0000001fffffff87879c3ce187e1f0f030f3c30fc03fc0000000f007f8000000001f9f9ccca4510003f003300880
  | 0, 3 => 0xf00ff0007c0ffc01fe0001f81fff80003c30001fe00000f0c00003c3c300000000f0787e0000001e01fe00303a07803fc000c07400fcfce66522883fdf9ff99745df81ff8ffc7fbbe1dffffff3ffffffc000000000fff80000000001e01fe0ff07e07803fc03fc0fc0
  | 0, 4 => 0xc03031800000303a07fe0000007ff818fffeebbe000300ff01d00c3030818479e301067e0600f79ffffffffffffe0000c000c074000000000000003fe01fe01f81fe79f9efcf7efb800f300f303d0000000000071c000007e0000e79ffe000f0c0007ffc0003c30000
  | 0, 5 => 0xffff0c0000003fffe1f80000000780003c300001e00000f0c0000ff3f39f9c8a23f17e007e61100001fffffffff8003ffffffffff0f0f0c78600003c1e1f9e1800067e01f00f8ec59e2030003c1d03c0ffc606375df007f800180e81e07fe3031baef877fffc0cf77f
  | 0, 6 => 0xff03f81fc0c03fe007e07f818787863c31e78000f0fcf003cf03fc03e01f03f0ff807f807e07e1f801c00e01107880000030000fff000018c003ffe000006780007878603ce1861e0f0fc0f3c30ffc3c30000000ff0787e0000001e00000ff000078000003fc0000
  | 0, 7 => 0xfff0000003fffffe00000007ff87e7e73f391441fefcfffcfa2efc03fc0000000f007ffe0000000001ffffff8000003fffffff000000fff879fffc001fffe1e7ffff807ffc000001e00ffff000000300c0c7f9c8a2c0e81fffe611001f801cffffff87880003ffffff
  | 0, 8 => 0xc03031818dd7703a0600067ba07807f83fc1fb9e00fffcff03ff3c3c3ce1e7ffff0f8781879ffffe07fe0ff1fe07877fc03fcffc0f03ff1ff8ff77c01fe01fe07e01fe7e700c6eba7e2fc00033ddfcff00c7f9c75d3f101fffe60efe1e01e7f0c06187803c0fc300c3
  | 0, 9 => 0xf0000fff800ffc0001fffe001ffff8003ffe001e1d0000ff3c0003c3c31e18f3c00078007801e01806063031baee0000ff00c077cc03031818dd7700006000603a00780003c300001e000fcf0c0003c0c0c7fe375df0e81ffff9eeffffe000fff80078000003fc0000
  | 0, 10 => 0xffffffffffffffc00001ff80007f80003ff0001fe00000ffc0003ffffffffffff3007e007e01101ffe063031baefffc0ffc0cf77f0fccca7e722883fd99c7f9f45de01fe700c714581dfc00033e2000003cfffffff0000781fffffffe0606300000078740ffc000000
  | 0, 11 => 0xf0fce7863ef83c1f9f9e187de7fffffffffffffe0fffcffc3ff3fc3ff1fe0fc0ff07ffe7f81f81ffe063fffbaefffc0ffffff77ff000307f81d03c000601fe03a0781ff8ffc1f81e1dffffff03f03ffc0c6000000fff81ff80000001e0000f0c38e078003f3c3073c
  | 0, 12 => 0xcccca66522883ff99ff99fc5ffffff83ffff81fffff00fffff003c3c31e18f3c0f078007861e000000000000007ffc3ffc3ff0ffffffff818c107ffffffe0678218787860000e381e0f0fc0001cf3ffffffffffff0f000007860001ffffffffffff9f8bf003f30880
  | 0, 13 => 0xf0c0003cf0001e1f800079e7fff863c31e79ffff0fcf0c3cf3ffc001e7b000fff800079fe001ffffff0318007ffffffc0cf000ffffff818dd77ffffffe067bbffffffffc31e79ffffffff0c3cf300c0c606375dc0001800000001fffe18fff8007fffc3f3fff000
  | 0, 14 => 0xfffffffffffffffffe01ffffe07fffe73fff145ffffc00fffe200ff0001f9c0003f100007e60000199994fce451067b338ff3e8bb30c0c20610208c0418001800401fe7ffff39ffe7e2fffffcc3ffc03c00fffffff00f8001ffffffe1e1ffff0c7ff8783ffffc30fff
  | 0, 15 => 0xfcfce7e722883fdf9c7f9f45d8007f8c001fba000ffff0003ffffffc31ffff3cffff87e7fffe79fffffffffffff803fc00000000ff0ff07fe3f03fc1fe01ff87e00007e70001144000fc000002203fffffffe0fc0fffffffff81f801fe01f00000007fc03fc000000
  | 1, 0 => 0xfff031fffc003ffe07fffff8007ff8003ffe187fff0000fffc30fffc001fe3000fff80007f9e001fffffffff8007ffffffffff000ffff3d8000003fffe7fe000000787879c3ce001e1f0f030f3c003fffffe000000fffffff807e07ffffffffffffff8000003fc0000
  | 1, 1 => 0xfffffc0000003ffffff80000000000003fffffe0000000ff03f03fffffe000ffffffffff8001ffe001fff0000000003fffc000000fff0007fe0003ffe0001ff8000601818c0c0e8181d03ff0301d03ffc001fffffffff80007fffffe000000fff80000000003fff000
  | 1, 2 => 0xffffff801c00fffffffe007801ffffffffffffe000f000f003c030000c0060740c0001800180e81ffe0000000007ffc0000000000f00fffff83fffc01fffffe07ffff87fe0000001fe0fffc000000300c0c6063000c0e81ff819e001fffffff0c0007fffffffc30000
  | 1, 3 => 0xffcffe7ff3f8bfc5fe01ff87e01807e03f01100600fc00fc02203ffffffffffff3f17e000000001ffffffffffff80000003fc0fc0fff00e7ffc08bffe0001fff80000000000000001ff00ffffffffffffffff9c8a2ffffffffe611007f9f9c0000001f8bf000000000
  | 1, 4 => 0x7fe3ff00000001ff87fe7807ff3fc1fc5e00ff00ff03f00003fc0000fc00007f800001f81fffffffffffffffffffffc0fc0f030f1878c307c3a1e061e7861ff87fe3ff1ff9fe0fffcffc3ff0003c01e00f0000078007801e007f9f9c0000001f8bf3f0000000
  | 1, 5 => 0xffc0003ff0001fff80007fe0007ffc001e78000ffff0003cf3fffffe000000ff07ffe00000000001e700006180003c0c0000c3ffffff818dd77c01fe000603a007f800c03e03a1ff00ff00fc0fffcfff6000000ffeffff8000001ffffff0000007877fffc000000
  | 1, 6 => 0xffffff807c003ffffffe01f800679f9efcf7efb9fdf3fff3ffdfcff3ffe0000003f17fff8000001e01fe0ffe7f17803fc03ff0fc0000fff8001d74001fffe0003bfff87863ff1e79fe0f0fcffc3cf300c0c0063740c0e8180019ee81ffffffffffff98083000300080
  | 1, 7 => 0xffffffffffffcfc40001f9800000000000000007fffcfffcfe2fffcc001ffb000ffe80007ffe0001e1e18f0c7ff8783c3f3c30ffffff031fffc107ffe0607fff82187f800003e0001ff000000fc0000000001e70c30000000079e1861fe01f00180e87fc03fc00f03f
  | 1, 8 => 0xfff0000000003ffe01f8000000787879c0c6083e1f0f03033c10c000001ffffff0ff807fffffffe000000000000007403fc00f03fffffffffffffffc5fe01ff87e06018003ffffff81d0000fffffff00c0c7ffffffc0e81ffffffffe000000031bae800000000cf77f
  | 1, 9 => 0xffffff800228bffffffe0004400667e7332914419efce3ccba2ecff0001f9c0003f100007e6000000001f00001f800003fc00003f000fc06602200001f8019804407ff801fffe007fff0003fffc00fc03fc1fffffff007f807ffffffffffffffffff8003fc00000fc0
  | 1, 10 => 0x3fcfce7fffffcfc5f801fffffff8199ac0c6ebbe01331c0305d1300fffe063fffc0effff819fffe0000630003ae80000ffc00077f0000007e73ffc0000001f987ffff87fe3c31e79fe0fffcf0c3cf0000001f9c8a200000007e61100000000ff1fee80000003fcffff
  | 1, 11 => 0xffffff8000003ffffe000000007fffffffffffe000fc000002203fffffe0000c3fffffff8000187806063031baee00000000c000000000000000003fffffe01fffffffff8c000001fffffff000000003c00e00700300f8001801e007ffffffffffff87880000030000
  | 1, 12 => 0xffffffffffffffc1fe01ff87e07ff8003ffe001fe00000ffc00003f333999c8a20ff6671e67d177806063031bae80000000000700ffffffffffffc3c1e001e184007ffffffffffffe1dffffff3fffcff3f39f9cfbe3f17e7e7e61f781e1e18f0c4100783c003c30800
  | 1, 13 => 0xffff801fffc03ffffe007fff800000003e07e000000000fc0fc003f39ffffff0007e007ffffffffe000fffc517ffc0003fff8800f0f0c7fffffc3c1e1f9ffffff8000003c31e780000000f0c3cf3ffffffffffff00000007e61100000000fffbae80000003fff77f
  | 1, 14 => 0xc03031818dd740000000000000787818c3ce083e1f03030f3c10c003ffff9cfff0007ffffe61ffe1e1e18fce7df0783c3f3f30fbcfffffffffffffc001e001e00600000000000001e1fffff0f3ffffc0c0c666b75df00818019a2e89ffffff00e0117ffffffc030000
  | 1, 15 => 0xcf3f3df863cf33fbe7ffe1879e679f9ec0c6ebb9fdf3ff033ddfc00c00600301d00e807f801e07fffe060fffba07ffc0c03fff7400000000003ffc00000000007ff87e7873c39e7c1e2f0fcf0c3cf0000001ffff3c00000007fffe78000000ff07e000000003fc0fc0
  | 2, 0 => 0xfffff07ffc003ffffe01fff800601818c0c608381d0303033c10fffffc7ffffddffffffffffffff8000600303ae60000ff00c077cffff007fffc03fffe001ffff807fffffffc0001fffffffff00003c3c3ce000000f0f87818000001807e63f31faee077cfffccff7f
  | 2, 1 => 0xfffffff9efdf7fffffffe7ffbff8780003ce001e1f00000f3c0033cfcf6000000cfef9ff800000180606300038e60740ffc00073cfffffffffdd77ffffffffffbbfffffffc0c0e81fffffff0301d03ffffffff8ffcfffffffffe1ff9ffe000ff00007ffc0003fc0000
  | 2, 2 => 0xfff0007ffdc73ffe01f9fffb9e7ffffe3fffff9ffffffcffffff3ffffffffffc0ffffffffffff81fffffff007807fffffffc00f00ffff3dffffdf7fffe7ffffffbfe79f863cf7e799fdf0fcf3ffcf33cc001e7b000cfe800079fe001ffffffff1feefffffffffcffff
  | 2, 3 => 0xffffff8001c73ffffffe00039e78007803c0181e000f000f003003c003001803c0f0007e00600799e1e78f3c7be6783cff3cf0f7cfffff00000003ffffe0000000060180000c6e3981d00fc033dcf3ffffc1fe0fc0fffff807f81f8180600000000060740000000000
  | 2, 4 => 0x7fffffffffe79fffffffffffcf33cc0c7e7b75dcfe81fff9feefffe7ffbffdffefff7ffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 105 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 105 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 291 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 291 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 291 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 291 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 6
  | 6 => 64
  | 7 => 382
  | 8 => 469
  | 9 => 28
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xeb76eb97bb3526879f90c81a720e5bc2616c092a2256a0f7
  | 6, 0 => 0xfddd4025f4dcb50ef013d1daee12e1cded822078e1772a0cdbbf686bda371db2d46e1752d405cc96d004eb2ccf9f241ac75a48b6bf41a5cbbe5d2826bb2f4a96ba61021bb779322cb0a4bef6b063e8dbaee82ba1ab83590aaa3bdef8a480c0a3a2827ed49a0b7224929ce1308dacde3e8d6db95684b65c877d0a8ba671439ddd6aa947506a51646865dbb605636591d65cb52d15583655f9573688a6556c29df5245069650ac99ed4fa694894c9b7b3a43db1ae140c2d88b4092e2213df523733d83c0b4394061ae3367f44a24ea15352249b27121d1976f1beb0ea91bbb183f1a55cef019f5bffe193eb3bf1081137b10511d1107156e1303985e7a00f4df22
  | 7, 0 => 0x23daaaca22b6e41b21fa3f092194411820a9d5a32014f6c61f84e77c1f5c86281ef55c2e1ec5cdd51dd253aa1d85e8be1ba8c3501ac9611a19f69888195bc1fb1827dd851776e90c171fe5ec16db87d516bd0a5915d1e5dd157f923a152fb4ee146ac20b1312457f127d75521268587c125300e012462f1e122f385d120d0f3e10ffcc9c107b378a102a1e840d0c48db0cff68d80c51f0e90c50b1400c4eb3f30bd9af5c0b530f2b0b39e2650ae7b09c0ada0c450aa9374f0a6f002f0a4f13c70a43a2c80a35e04f09d1cbb00975d7d208eb2c8808b20ca806702c4b05cf907a05af99e505adbcb6058dcbef0587632c0562d82e02f6ee5302dd727601c0a2e7
  | 7, 1 => 0x4fbbe0534e3b135b4c761c6b4c0a60d84b96cca048d1af4748a6f85548649b0848471d164754165347495d3246ccef2a446036eb4386065c42aa1d8c428bfec14062af3140383abf3ff9b4543fc732ad3f8d0eb13ef440913e4b1ee13dcec4d33dac8adc3cecc8393c3901413bf15eaf3bdd40a63bcb07e53b94d43b3b2099f63aa9afbf39ef9572399693b2390150a33859d1e037f16c8736412658360fe99035263120350afef9335a973e32604fe3311bb38730be6335305d900f2f89bf642f2ce4cc2edb727b2ed47f692ea2529b2ddde4f12d7c1e0829cea10f29b34711296dbe1528e7fda328e7344628ab0abf2763609f26bde4b62460eddc23f828bc
  | 7, 2 => 0x7dc0c5337d959fbc7d5f779a7d4c2e8a7d4a313d7cfd474b7bf0e1537b783ff27b3f201279e783ce7827639377dab3ce77be808d77911035778f12e876ffd320760046df75f9ddf47595b231758401bd74558c9370f82e5c70e28eb76e87f4876e7d88a06e13287e6d7c20ac6d53d52f6cab3c426bdbbe3f6aa783276a33f91d6a31dc946769073667292f5065dc3e3865cc2a05653b971b651dc5fb642d2295642b931f63e0daa3639367c063794d075ebc5bb65e0501665d81b6995d514b225d1d49095c615b075c5dded35c31649d5a7c5bdc5a56edbf59b2f5d358990b0c586e969a57efe95c567cb445556c29df5476faa352313ac0506e1bf950068e5d
  | 7, 3 => 0xb33107d2b2df2d80b2053b79b0f7444bb0eb1d55b0058a34afa095e0af2f93d3ae1cc239ac013418ab1a4f76ab180c14aa446650a89574a1a890d603a839ef4ba70b66daa454e127a345b2d6a20951b7a133486ea11191f4a0d8e4b1a00816c69f2ea13a9f0023059ef5815a9ec982f99ebf4db09e36c5729da1da419c542b6c9bfd82819bfb85349adddd159a552cae99f07409993a630598825a8997b68f5e95ae3162955ff46d94b41c9b943088ac93c5aa75938c4e498e6a9e758e4a8ecf8e40b9f28dda7e7c8d9ed34a8ad854c189a19c168822531b85ad787d856ed5b2855611828524b87e83d55b4e83b5fb24834c6f4282af60f180b0623380980f6f
  | 7, 4 => 0xd8c02ba6d7d4ee3dd74b9fccd72631afd7227789d5723b89d4f474f5d41e3ef9d40d082cd3d6b20ed317b4a8cfa4cb5dcf1dfca2cf007eb0cdd53e1bcdb88d33cd88a925cd787ffeccd5d24dccb10d92ccab5ddbcc026b57cb8a6b6ccb77d926cb10e67ec952a32ec945605bc842fb41c7bf2e41c7a5d554c74f970ac6d8a02ec5bcbad1c40d475ec3936b41c3383f1cc2ed5498c20e9d17c07bc497c047c27ebf5a0d45be8e421abe642babbe59a53cbe107264bda6d551bd816734bc5c52a1bc320cb3baf17c84b92198a4b8b7c9c7b89a4bd5b864182bb85ac119b777c4cfb73af671b5ffd66bb5c738d6b594d415b55bb435b44c6f97b3669ddeb3540f91
  | 7, 5 => 0xfff47b90fddea10dfc0faa5dfbdf11d5fb70e3a1f9ff19d6f9deadd5f982b92ff8d8aad7f88a6de2f75b0221f723a05df55246cef48dc47df3b27306f35e7998f35013a3f2840f3ff264f621f19517eaf18fb3b6f1860749f0980234ef3c85c6ee5af4e4ee587d50ee4424d3edb1d2a7e96737fde89fd68fe86c532be825346ae7e61875e69c1567e689154ce5e7e021e53bde67e4872acbe3cd5a8ae38016cee35265bbe317406de2f8cb32e2465c03e208b0c0e135bd76e10370dce0f0d7fce049e7b2dedfcd84de672ca2dcd3cf97dbc9c71cdba1a2afdb6679bedb368354db2d59dedb20a56cdae8fa02da208f12d9ec8cf9d972d370
  | 8, 0 => 0x2629e4ba23c8f7f1234f5f7920d44a15209f67771dedaf2f1d4ba48b1cca14431bfa5e071b7a5e6c1b5837d81b3c53961afe2ed51aea0a4d1a8a871e1a23b767194af0fa191da05119056fde17beeb92179e92531795e89717200d3a166637bb165c071915ecdf7b15dc6f6413ed5e2f12afea60127e08431203cd3d12034bf411aa665d11984aaf1133706110fb98ac100673930fd78a7a0fc3b1df0f06994d0e0815b50d82bce40d3268a60c773f860c5d09e50c0d30c80bfe0a830a6e173a0a39349c09de22d1089092cb078c2302072f7f9a068a022604d9263803b7b6530335e21d029f3d030262d47702364b0c0207384501203cb5011ae94c00e490f2
  | 8, 1 => 0x4c197ce34beff0934999d4f848dc8e644858a7fc47aa8650479eb2bf4719203d46710d20460f7327455186bb4518904744fa1db344a1f9124464ac9d431145a443007ac44210a9cf416b83fa40fbaa5140f5ba4240c7e707402ec0493ff68f7c3eaffdf93e8e344a3e70b6583d421e443cecc7523c82caf53c1a0eb13b7a38d33ac240543a93fdb63a18cd3238e1339038b59803378e462f36b8da2f3674907336703f89351f28e7344f0f293415ef4933eafd3e33c66001326090e2316d48f4316461b03011811f2e5ad0f42e4d59812d0125432c54b4db2c07c3d52b6edaf12adb030f2a63131729d9da5e29cf964b29cf5f9a294fefd22946da2728e43b1e
  | 8, 2 => 0x698745fb696c7d4d687be4eb68745794686b79bd6822534b67fd978d670c27f9668492776633c4bb661c891c65b7cff0658d4dec657e3cb1653f837664fe0ced63e0daa36256236e623d59bb61fde9e961c4ca0961aab76f61586c7561437d3a611f4c9560de9ed75f42f66a5e48a0085e46c38d5e10b92b5d5d45e55d220a4f5c09abb45b642e405b104e755ab1743c5a85d80d58d9d41758afec95587cebf4586cdc5d5843cc145783654a573356b75709eed656f6dacc56bc14ea5648323b555817c954faa4b654e8561752f4ce4052d9dbb352c743405288adbf51e8ca4851b693ab50a5f51e4fd860234fd5168d4f47666b4ef8d9b44d654bd94d1f0d0a
  | 8, 3 => 0x878bfb77873abcfc86ca8c498679d8ee863e8dca85d2e5c485618e7785096e758379858d82912c538245fc6c81a96b4a815d8ac980f8674380bf2f2980761e008059a2527fd0a08c7f3218677eb028c67e66cd0b7e29734e7df89e587dbe67387c5139427be224367b8712767b6dd1c67b6994847b4f81ea7b34b1e67b0410d47a73dcc57a4a86af79bacece79413ee27761408c775fe21d76f5200b769239d87656ba3b75ae762f75a3384475835276757c98e9757993917506df3b73f5bfea73d3da2d739aba4d723112c2716e180b6fe334a96fdeeb236efb5b9c6e9f6f316ddf9bf86d7021b16ce1db266c78d0ac6c6fb5386c3fb0cc6c2af9786aad1ab5
  | 8, 4 => 0xaaab0016aa8f5ebaaa15d0baa9dcb0daa8f03e1ea8249728a7ed7759a7b45779a787170ba7325707a707e295a6c36e48a69ea38aa5b90342a443ceb6a4219285a4050625a3bc95ada22ad984a1f93924a02f27bea01ea3699fa8003b9f7083209f665d639ea809f79e7fde839e6b37349d4346a79c702a6a9c2c93259a1ae87b99e605dd99a889eb99563c29991d9b8b988a940b980b9786971576b396bfd52d95f6170295cf9faa95beaa3695a5e4029575775e93ef512a93bd736392e93b1e92b76c1d924c0e4492271bc392251e768fa7fb968f8056418d9ed34a8d8d8c8c8cf9d90f8cf5db518c32cbff8bf9ac1f8bd5dd3d8af104c387d44ae6878f7c00
  | 8, 5 => 0xd0a04b2ccf1ff9efcf1dfca2cee4c0d7ce88a557cdfdc547cd75390ecd12eb77cb9ed109cb4cccc0caea6e3dcad798a1caa8a944c95ae30ec93813c2c88e04d1c8056c20c78e6c5ac749d4ecc665ab70c5abd254c4c3a943c43ae79cc3c94e1ec35c2706c31a71ffc28895cfc267a10bc24a4dcbc1c961a3c1a17268c1162fb5c0eaf36bbffa6377bf043721be33af47bd29a123bceb6dddbcb2b5c1bc493651bbec2fc5bbe65413bb73ec4eba5dd02cb91526ddb8d96746b8a6039ab873dd03b84fe4f7b7f3667ab7304f88b6e81122b5f3d32ab3a83e66b2eae545b0ba412eb07cfb78af8570ebaedf1bd4ad3efc7bac905a35ac0707d9aba72f48ab8343f3
  | 8, 6 => 0xf412b20ef2d2750bf1d02b41f18e3f7cf1551f9cf11ca230f0e506c5f0cb414af0c94cbff023cf4befced22eee43f5cfed4cb68ceba772bfeb9a0147e98d012ee93f53c7e90c618ae7b46f4be7919837e7484ecae6b6c017e682d354e54a75efe548998ee5439b84e4f1973be474394ae3db6be9e2a2b535e2699555e1daa23be1b418c1e1777f9de145aa89e052c65fdff6d8e6dfdc66f4df995cf2df3041e7def13f23de410a85dd836026dd2676c2dd1466bbdcae7700db9cc1d4db22e5a3da3bba91d9ce1a0cd980a4dad8a178c2d83ae811d76b586dd7575791d744e4e4d7202886d5785759d56e1b5dd5615f69d4029aa7d3360f72d2cc32a8d12c9509
  | 8, 7 => 0xff42f187ff1600c5ff12e046fea82cddfe9a5094fe803dfafe27bbcafe1aa226fdae81a5fc481500fbd7cab9fb7f6cb6fb443382fad91c3ef8df323ff886cad6f7e6f7f4f6ba45b7f65a6128f5d284e5f4ea3e47
  | 9, 0 => 0xfbb07c3ff98822dedec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bc56e85b2be137c31b398956eb2f317faaa83b7faaa179779904481bd85e9baae6992b6f763e0daa3506e1bf94328eb013f2081f1343d60ba31caa44b2efa422719d9378513753dcd0ebf39420a79ceff
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x600dc2049540080095610814003808160095400600dc20495400460dc204954000011c304c0301
  | 6, 0 => 0x10c1020010856109301001006110130000184300c1300001c420480300000000010c102001d052548301000000000000100000530c1201000c4460c53000011802895300000000010c102001c036495300000dc2049530000000460c120100000304c020100118300c1300000024609530000000530c1201001183209530000000058c0201001c4364953000011c2049530000000560c12010000041101200000000010c102000000010c102000956108130000000620c120100180204953000000030412201000000010c102
  | 6, 1 => 0x3000a201000dc20495300000000010c10200150621513010010856109301000000010c102000000010c1020011c364953000010c6110d300001d0525483010009546081300000000010c102000dc20495300000dc615483010018c401013010008160095300001cc415043000011c304c0301001804310d301000c0460c13010001e460953000010063101300001180389530000118018953000009546081300001184649530000000008c120100180204953000018c40101301000000010c10200118204953000015062151301
  | 7, 0 => 0x460c92010000020495200000000389520000000059412010000000000000000000181220000000008812010000003802201000000014c10100000620c12010000056101201000000010c10200000654c420000000654022000000001895200000000000000300000009012000000003806200000000000000100000000000020000030495200000003040e2000000021085200000000000000300000048c1201000000000000000000000000030000000000001000000000000200000018c120000000000000000000000000003
  | 7, 1 => 0x480a201000000388120100000565002010000000000001000000290120000000320c92010000020081201000006110d2000000000000003000000000000200000560c120100000545502010000000000002000000010c10200000000000030000063101201000003608120000000610c12000000000000001000000000000200000560c120100000560c1201000004609520000000460c520000000000000030000000000003000006414120100000620c12010000063101200000000289520000000560c92010000003812200
  | 7, 2 => 0x460c12010000065480200000000000000300000621512010000006895200000000189520000000304c4200000000080a201000000000000100000000c41000000000000002000006154820100000621012010000001812200000000000000100000404122010000020480200000000489520000000561092010000003812200000000014c10100000464952000000002901201000000480e201000003608520000000000c010100000018122000000000000002000003041220000000401012000000030416201000000380a201
  | 7, 3 => 0x20000040416201000000280e201000000000000200000620c120000000304c0201000000000000100000038162010000004816201000000000e101000000600e20100000000000030000002802200000006310120000000460c1201000000281620100000501412010000040101200000004609520000000621412010000061508201000006210120000000631052000000000000003000000389520000000654c4200000000000e10100000000000030000000000003000000480220100000460c1201000000010c101
  | 7, 4 => 0x88120000000300c1200000000000000100000068952000000000000003000006310120100000000000030000000000002000000000000200000000000000000000000002000000000000200000600c9201000000380220100000000000020000040101201000004310d2010000020495200000000489520000000000c1101000000081620100000525482010000000000002000006314120100000621012000000064149201000006154820100000000000010000000000003000000480e20100000000000010000062141201
  | 7, 5 => 0x65402200000004209520000000009412010000004881201000000480e2010000000000001000000000000100000404952000000003901200000004608120000000000000020000000000003000005354c2010000002881201000000280e2010000000000002000000000000300000000021010000042508201000000190120000000000c01010000000000001000000381620100000000000010000061081200000000000000300000460952000000000000002000000014c1010000000000002000006010d2010000065484200
  | 7, 6 => 0x58812010000003816201000000000000300000545502010000004901200000000180220000000460c120000000008c1200000006414120100000560c920100000008c120100000460c9201000000394120100000560c1201000005610120100000000000020000040101201000000000000300000000021010000032095200000006210120000000620c120100000000000010000064141201000000000000100000464c02000000000000002000000000000000000000000030000010041200000004350c2000000002881200
  | 7, 7 => 0x6110120000000028022010000056109201000000000000300000364952000000036495200000000180a2000000061548201000003040a200000000000000000000038c120100000420952000000000000003000002048020000000000000030000000104100000000480a201000000000000200000320c92010000000000002000000010c10200000028022000000000000000000000000000200000008952000000000000003000000380220000000565002010000036081200000002008120100000000000030000020081201
  | 7, 8 => 0x28162010000060095200000005014120100000460952000000000000002000006109520000000300c120000000320c92000000056101201000000090120100000610c1200000000000000300000000000030000000812200000004150420000000615082010000062151201000006540220000000000021010000003802201000000480220100000460c1201000003209520000000028022000000000000002000000000000300000000000000000002895200000000380a200000006210120100000064162010000050141201
  | 7, 9 => 0x314c420000000000000020000000816201000005254820100000000000020000001881200000004040e20100000000000030000002812200000000000000200000304c02010000000000002000000000e101000000480e201000000000000300000000000020000000000002000006540220000000621412010000000895200000006110120000000304c02010000063141201000000481620100000000000000000000000002000000280e20100000420952000000000000002000000000000200000000000020000000000001
  | 7, 10 => 0x63101201000000000000200000610812000000000000003000000000000100000000000030000062101201000000000000300000000000020000000000001000000641220100000028952000000020495200000000000000300000654c8200000000080e20100000000000020000000000003000000000000200000000000020000065508200000000000000100000631412010000061495200000002049520000000000000010000003881200000006414920100000425082000000040101201000004310d2010000000000000
  | 7, 11 => 0x28c1201000006049520000000460952000000000000003000000000000200000000000020000020412200000000000000100000631012000000046085200000003608520000000000000030000000000003000005354c20100000000000010000000000002000004608120000000620c1200000004250820100000460c12000000060095200000000000000300000000000030000000000003000000494120100000000000030000000000002000000381620100000411012000000002941201
  | 8, 0 => 0xa10000000000000020000000000000000000000000300000000121000000000101100000000000210100000001081010000000000002000000000000200000000c0100000000010010100000000851000000000000000000000001210000000000021010000000002100000000008410000000000000000000000080100000000000a100000000000a100000000000000000000000000020000000000001000000000210000000000c010100000000000000000000012100000000001610100000000121000000000000002
  | 8, 1 => 0xe101000000000e101000000014d101000000000e101000000000a100000000000000200000000161010000000002101000000000210100000000c1100000000000000200000000c8101000000000210000000000000030000000000001000000014110100000000000030000000012101000000000a100000000001210100000000000010000000000000000000010d10100000000000020000000000002000000000a10100000001041000000000040100000000010c1000000000002101000000000a10100000000c9100
  | 8, 2 => 0x81100000000000000200000001091010000000002100000000000a101000000000000000000000021000000000000001000000001610100000001011010000000095100000000000e10000000001481010000000081100000000000e1010000000000003000000000a1000000000000003000000000610000000000021000000000000000000000015010100000000c81000000000000001000000010110100000001411010000000040100000000010c100000000000e10100000000000020000000000002000000000e101
  | 8, 3 => 0x41100000000000210100000000021000000000081101000000009510000000000021010000000012100000000000610000000000000000000000081101000000000000200000000000000000000002101000000000e1000000000000001000000015010100000000000010000000109100000000010510000000000061000000000000003000000000210100000000000010000000000002000000000000300000000000010000000012101000000000a1000000000000000000000000000300000000000030000000000002
  | 8, 4 => 0x610000000000061000000000149101000000000000300000000000000000000000003000000001210100000000951000000000002100000000000e100000000000000100000000c110100000000021010000000000002000000000000100000000c1101000000010c1010000000108100000000000e101000000000a101000000000a10000000000121000000000006100000000000e100000000014c101000000000210100000001491010000000108100000000000a100000000014d1010000000000003000000000a100
  | 8, 5 => 0xa101000000000000300000000000010000000151101000000000000200000001401010000000000002000000000e101000000000610000000000161010000000000003000000000000200000000801000000000000003000000000000300000000000020000000000000000000000e10100000000c81000000000095100000000000e100000000008510000000000951000000000016101000000000e100000000010d100000000010410000000000c11010000000012101000000000e101000000010c1000000000016101
  | 8, 6 => 0x200000000c9100000000000000200000000841000000000016101000000000e101000000001210000000000000000000000000001000000000a10100000000c1101000000000000100000000000020000000006100000000000000300000000000000000000095100000000000e10000000000c41000000000002100000000000000200000000000020000000002101000000014c1010000000006100000000000e1010000000000003000000009510000000000c4100000000000e100000000000210000000000c5100
  | 8, 7 => 0xa10100000000021000000000109100000000000610000000000c4100000000000e10100000000000020000000012101000000000a100000000000000300000000000030000000000001000000000e100000000001210100000000121000000000002100000000001210000000000c01010000000080101000000008410000000001081010000000002101000000000a1010000000002100000000010c10100000000000010000000095100000000001210100000000c9101000000000e100000000000a101
  | 8, 8 => 0x1210000000000000020000000000001000000000a101000000000610000000000c81010000000104100000000000a10000000000000030000000000000000000000000300000000000000000000000003000000010d10100000000851000000000000000000000000a10000000000121000000000000001000000000e1010000000100101000000009510000000000021010000000101100000000000a10000000000121010000000095100000000000e10000000001081010000000012100000000000a1000000000141101
  | 8, 9 => 0x1210000000000000010000000095100000000000e100000000009510000000000021000000000095100000000000e100000000000a101000000014110100000001011000000000002101000000000e101000000014010100000000c41000000000006100000000000e101000000000e100000000001610100000000061000000000000003000000014d10100000001081000000000016101000000000000200000000000000000000000001000000000000200000000c5100000000001210100000000000030000000016101
  | 8, 10 => 0x3000000000000200000000000020000000040100000000000e1010000000012101000000000000200000000000010000000000003000000000a10100000000000030000000081100000000000000300000000000000000000012101000000000000200000001011010000000109101000000000a101000000010910100000000000020000000000003000000000a101000000014810100000000000020000000150101000000010010000000000c01010000000006100000000004110000000000161010000000000003
  | 8, 11 => 0x20000000000001000000000e10100000000121000000000000003000000001610100000000021010000000000000000000010d10000000001001000000000000002000000000000000000000c91010000000148101000000000000100000000121000000000012101000000008110100000000121010000000012100000000008110100000001511010000000000003000000000000200000000c11000000000002100000000000000000000000c1100000000000a101000000000210100000000121010000000000001
  | 8, 12 => 0x300000000121010000000080101000000001610100000000121010000000000001000000000000100000001081000000000000003000000014910100000000c8101000000000e100000000000000300000000061000000000016101000000000a100000000000a1010000000000001000000000a10000000000000030000000101100000000000610000000000161010000000105100000000000000200000000000020000000012100000000000000200000000c1101000000000000200000000000000000000000000
  | 8, 13 => 0x14c10100000000c0100000000014c1010000000095100000000000e1000000000000000000000014c10100000000000010000000002100000000000210000000000000020000000000001000000000e100000000000000300000000061000000000000003000000010110100000000000030000000002101000000000610000000000021000000000016101000000000000000000000000020000000000001000000015110100000001401010000000016101000000000e1010000000095100000000000e1000000000040100
  | 8, 14 => 0xa100000000000a101000000010c1010000000016101000000001210100000000c9101000000010c101000000000e101000000000a10000000000061000000000012100000000008010100000000021000000000000000000000000a1010000000100101000000001210000000000000030000000000003000000010d101000000000e100
  | 9, 0 => 0x10000000000000000000000000100000000000010000000000001000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000010000000000000000000000000100000000000000000000000001000000000000000000000000000000000000000000000000000100000000000000000000000001000000000000100000000000010000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_125 roots_125 9 s ws hint
  | 1 => checkCutEntry dom_63 roots_63 9 s ws hint
  | 2 => checkCutEntry dom_123 roots_123 7 s ws hint
  | 3 => checkCutEntry dom_119 roots_119 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 12 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 0 = true)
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
private theorem z6 : ∀ i, 0 ≤ i → i < 96 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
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
private theorem z7_464 : ∀ i, 464 ≤ i → i < 465 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 464 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 465 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split (range_split z7_112 z7_128) (range_split z7_144 z7_160)) (range_split (range_split z7_176 z7_192) (range_split z7_208 z7_224)))) (range_split (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336))) (range_split (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400)) (range_split (range_split z7_416 z7_432) (range_split z7_448 z7_464)))))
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
private theorem z8_352 : ∀ i, 352 ≤ i → i < 364 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 12 352 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 364 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160)))) (range_split (range_split (range_split z8_176 (range_split z8_192 z8_208)) (range_split z8_224 (range_split z8_240 z8_256))) (range_split (range_split z8_272 (range_split z8_288 z8_304)) (range_split z8_320 (range_split z8_336 z8_352)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 31 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 15 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 31 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (4441185303563870616498338046236653567 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 6]⟩, ⟨.and, [5, 4]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [8, 3]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [4, 11]⟩, ⟨.or, [10, 0]⟩, ⟨.and, [12, 2]⟩, ⟨.or, [9, 14]⟩, ⟨.and, [15, 13]⟩, ⟨.not, [16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_96688__k11_aux

theorem PEqualNP.Outside.V_meta_96688__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4441185303563870616498338046236653567 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4441185303563870616498338046236653567 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_96688__k11_aux.upper, PEqualNP.Outside.V_meta_96688__k11_aux.lower⟩
