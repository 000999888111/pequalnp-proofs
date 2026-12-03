"""tools/reemit/verify-artifact.py: the drain's check of one downloaded re-emit artifact, run on the Mac. NO host call,
no log, no blob: it reads ONLY the artifact's records, its manifest and its typed row ledger (and, when given, the
frozen roster the run was dispatched with, which is ours).

  python3 -I -B -S tools/reemit/verify-artifact.py --dir <artifact folder> --roster-sha256 <64 hex>
      --producer <40 hex> [--roster <roster.jsonl>]

REFUSES (exit 2, one line, our own words only) unless:
  1. the folder holds exactly one CREDIT-MANIFEST.<12 hex>.jsonl, one REEMIT-ROWS.<...>.jsonl and a records/ folder
     of CREDIT-REC.*.json files, and nothing else (no other file, folder or link);
  2. the manifest is the hub's form (credit_record.js manifestRecords): named by its own sha256, header exactly
     {count, form, format, packet_sha256} with packet_sha256 the roster digest, every line canonical
     {bytes_b64, name, sha256} whose bytes hash to its digest, no name or digest twice;
  3. every record is canonical JSON of exactly the producer's field set, passes the v6 form against its row (the
     roster's when --roster is given, else the row its own facts state, whose kind and path must still agree; k is
     derived from the path), the attempt and job ids its ledger line states, and
     names the pinned producer; records/ holds exactly the manifest's records, byte for byte;
  4. the ledger is canonical, its header names this roster, chunk, producer and manifest, it has one line per row of
     the chunk in order, each 'ok' line naming the manifest's next record and the attempt and job ids the run
     derived, each 'error' line one typed code.
Prints 'VERIFIED <ok> records, <errors> typed errors; manifest <name> <sha256>' (exit 0).
"""
import base64, hashlib, importlib.util, json, os, re, stat, sys

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location('v6form', os.path.join(HERE, 'v6form.py'))
form = importlib.util.module_from_spec(spec)
spec.loader.exec_module(form)

MANIFEST_RE = re.compile(r'CREDIT-MANIFEST\.([0-9a-f]{12})\.jsonl')
ROWS_RE = re.compile(r'REEMIT-ROWS\.([0-9a-f]{12})\.([1-9][0-9]{0,5})\.(0|[1-9][0-9]{0,5})\.jsonl')
CODE_RE = re.compile(r'[A-Z][A-Z0-9_]*(:[a-z0-9_.]+)?')
MANIFEST_FORMAT = 'pnp.checker.credit-record-manifest/1'
ROW_HEAD_KEYS = {'format', 'form', 'roster_sha256', 'roster_rows', 'chunk_size', 'chunk_index', 'first', 'count', 'ok',
                 'errors', 'producer', 'manifest', 'tools', 'reemit_run', 'host_calls'}


class Refuse(Exception):
    pass


def need(ok, why):
    if not ok:
        raise Refuse(why)


def read(path):
    st = os.lstat(path)
    need(stat.S_ISREG(st.st_mode), 'not a plain file in the artifact')
    with open(path, 'rb') as fh:
        return fh.read()


def jsonl(data, what):
    """Canonical JSON lines: each line is canon() of its own object, the file ends with one newline."""
    try:
        text = data.decode('utf-8')
    except UnicodeDecodeError:
        raise Refuse(what + ' is not UTF-8')
    need(text.endswith('\n'), what + ' does not end with one newline')
    out = []
    for ln in text[:-1].split('\n'):
        try:
            obj = json.loads(ln)
        except ValueError:
            raise Refuse(what + ' has a line that is not JSON')
        need(isinstance(obj, dict) and form.canon(obj) == ln, what + ' has a line that is not canonical JSON')
        out.append(obj)
    return out


def self_row(r):
    """The row a record's own facts state (no roster given): kind, k and path must still agree by the row form."""
    row = {'pr': r.get('pr'), 'run': r.get('run_id'), 'unit': r.get('gap'), 'kind': r.get('kind'), 'path': r.get('path'),
           'head': r.get('head')}
    need(form.row_problem(row) is None, 'a record states a kind, k and path that are not one row form')
    return row


def verify(folder, roster_sha, producer, roster=None):
    need(form.is_str(roster_sha, form.H64) and form.is_str(producer, form.H40), 'the expected digests are not hex')
    names = sorted(os.listdir(folder))
    mans = [n for n in names if MANIFEST_RE.fullmatch(n)]
    rows_files = [n for n in names if ROWS_RE.fullmatch(n)]
    need(len(mans) == 1 and len(rows_files) == 1, 'not exactly one manifest and one row ledger')
    need(set(names) <= {mans[0], rows_files[0], 'records'}, 'the artifact holds a file that is not its form')
    recdir = os.path.join(folder, 'records')
    rec_names = []
    if 'records' in names:
        need(stat.S_ISDIR(os.lstat(recdir).st_mode), 'records is not a folder')
        rec_names = sorted(os.listdir(recdir))
        need(all(form.NAME_RE.fullmatch(n) for n in rec_names), 'records/ holds a file that is not a record')

    # 2. THE MANIFEST, as the hub reads it.
    mname = mans[0]
    mdata = read(os.path.join(folder, mname))
    msha = hashlib.sha256(mdata).hexdigest()
    need(MANIFEST_RE.fullmatch(mname).group(1) == msha[:12], 'the manifest is not named by its own digest')
    mlines = jsonl(mdata, 'the manifest')
    head = mlines[0]
    need(set(head) == {'count', 'form', 'format', 'packet_sha256'} and head['format'] == MANIFEST_FORMAT
         and head['form'] == 'CREDIT-RECORD-FORM-v6' and head['count'] == len(mlines) - 1,
         'the manifest header is not the form, or its count disagrees')
    need(head['packet_sha256'] == roster_sha, 'the manifest names another roster')
    entries, seen = [], set()
    for e in mlines[1:]:
        need(set(e) == {'bytes_b64', 'name', 'sha256'} and form.NAME_RE.fullmatch(str(e['name']))
             and form.is_str(e['sha256'], form.H64) and isinstance(e['bytes_b64'], str), 'a manifest line is not the form')
        b = base64.b64decode(e['bytes_b64'], validate=True)
        need(base64.b64encode(b).decode('ascii') == e['bytes_b64'], 'a manifest line is not canonical base64')
        need(hashlib.sha256(b).hexdigest() == e['sha256'], 'a manifest record does not hash to its digest')
        need(e['name'] not in seen and e['sha256'] not in seen, 'a manifest repeats a name or a digest')
        seen |= {e['name'], e['sha256']}
        entries.append((e['name'], e['sha256'], b))
    need(sorted(n for n, _, _ in entries) == rec_names, 'records/ does not hold exactly the manifest records')

    # 4. THE LEDGER (read before the records, so each record is checked against its own row).
    rdata = read(os.path.join(folder, rows_files[0]))
    rl = jsonl(rdata, 'the row ledger')
    h, lines = rl[0], rl[1:]
    m = ROWS_RE.fullmatch(rows_files[0])
    need(set(h) == ROW_HEAD_KEYS and h['format'] == 'pnp.reemit-rows/1' and h['form'] == 'CREDIT-RECORD-FORM-v6',
         'the ledger header is not the form')
    need(h['roster_sha256'] == roster_sha and m.group(1) == roster_sha[:12], 'the ledger names another roster')
    need(h['chunk_size'] == int(m.group(2)) and h['chunk_index'] == int(m.group(3))
         and h['first'] == h['chunk_size'] * h['chunk_index'], 'the ledger chunk disagrees with its name')
    need(h['producer'] == producer, 'the ledger names another producer')
    need(h['manifest'] == {'name': mname, 'sha256': msha}, 'the ledger names another manifest')
    need(h['count'] == len(lines) and h['ok'] + h['errors'] == len(lines) and h['ok'] == len(entries),
         'the ledger counts disagree')
    need(form.is_int(h['roster_rows'], 1) and h['first'] + h['count'] <= h['roster_rows'] and h['count'] <= h['chunk_size'],
         'the ledger chunk is outside its roster')
    rows = None
    if roster is not None:
        raw = read(roster)
        need(hashlib.sha256(raw).hexdigest() == roster_sha, 'the roster file is not the roster digest')
        rows = jsonl(raw, 'the roster')
        need(len(rows) == h['roster_rows'] and all(form.row_problem(r) is None for r in rows), 'the roster is not its form')
        rows = rows[h['first']:h['first'] + h['count']]
        need(len(rows) == h['count'], 'the ledger chunk is outside the roster')
    by_name = {n: (s, b) for n, s, b in entries}
    order = []
    for j, ln in enumerate(lines):
        ident_ok = (form.is_int(ln.get('i')) and ln['i'] == h['first'] + j and all(form.is_int(ln.get(f), 1)
                                                                                    for f in ('pr', 'run')))
        need(ident_ok, 'a ledger line is out of order or not the form')
        if rows is not None:
            need((ln['pr'], ln['run']) == (rows[j]['pr'], rows[j]['run']),
                 'a ledger line is not its roster row')
        if ln.get('status') == 'ok':
            need(set(ln) == {'i', 'pr', 'run', 'status', 'attempt', 'check_job', 'read_job', 'name', 'sha256'}
                 and all(form.is_int(ln[f], 1) for f in ('attempt', 'check_job', 'read_job'))
                 and ln['name'] in by_name and by_name[ln['name']][0] == ln['sha256'],
                 'an ok ledger line does not name its manifest record')
            order.append(ln['name'])
            # 3. THE RECORD, against its row.
            b = by_name[ln['name']][1]
            need(read(os.path.join(recdir, ln['name'])) == b, 'a record file is not its manifest bytes')
            try:
                r = json.loads(b.decode('utf-8'))
            except (UnicodeDecodeError, ValueError):
                raise Refuse('a record is not JSON')
            need(isinstance(r, dict) and (form.canon(r) + '\n').encode('utf-8') == b, 'a record is not canonical JSON')
            need(set(r) == form.RECORD_KEYS, 'a record does not carry exactly the form fields')
            row = rows[j] if rows is not None else self_row(r)
            need((r['pr'], r['run_id']) == (ln['pr'], ln['run']), 'a record is not its ledger row')
            derived = {f: ln[f] for f in ('attempt', 'check_job', 'read_job')}
            bad = form.record_problems(r, row, derived, ln['name'], producer)
            need(not bad, 'a record fails the v6 form on ' + (bad[0] if bad and re.fullmatch(r'[a-z0-9_.]+', bad[0]) else 'a field'))
        else:
            need(ln.get('status') == 'error' and set(ln) == {'i', 'pr', 'run', 'status', 'code'}
                 and isinstance(ln['code'], str) and CODE_RE.fullmatch(ln['code']), 'an error ledger line has no typed code')
    need(order == [n for n, _, _ in entries], 'the ledger and the manifest disagree on the records or their order')
    return 'VERIFIED %d records, %d typed errors; manifest %s %s' % (len(entries), h['errors'], mname, msha)


def main(argv, out=print):
    a = dict(zip(argv[1::2], argv[2::2]))
    if len(argv) % 2 != 1 or not {'--dir', '--roster-sha256', '--producer'} <= set(a) <= {'--dir', '--roster-sha256',
                                                                                          '--producer', '--roster'}:
        out('REFUSED: usage: verify-artifact.py --dir <folder> --roster-sha256 <hex> --producer <hex> [--roster <file>]')
        return 2
    try:
        out(verify(a['--dir'], a['--roster-sha256'], a['--producer'], a.get('--roster')))
    except Refuse as e:
        out('REFUSED: ' + str(e))
        return 2
    except Exception:
        out('REFUSED: the artifact could not be read as its form')
        return 2
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
