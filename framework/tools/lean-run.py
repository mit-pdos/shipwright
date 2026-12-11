#!/usr/bin/python3

import argparse
import datetime
import os
import select
import subprocess
import sys
import time

READ_SIZE = 65536

def format_elapsed(seconds):
    minutes, secs = divmod(int(seconds), 60)
    hours, minutes = divmod(minutes, 60)
    if hours:
        return "%dh%02dm%02ds" % (hours, minutes, secs)
    if minutes:
        return "%dm%02ds" % (minutes, secs)
    return "%ds" % secs

def stamp(started):
    return "[%s %8s]" % (datetime.datetime.now().strftime("%H:%M:%S"),
                         format_elapsed(time.time() - started))

def emit(text):
    sys.stdout.write(text + "\n")
    sys.stdout.flush()

def main():
    parser = argparse.ArgumentParser(
        description="Run a command with timestamped output.")
    parser.add_argument("--label", default="", help="name of the step, for the banners")
    parser.add_argument("--tick", type=float, default=60.0,
                        help="seconds of silence after which to print a tick line")
    parser.add_argument("--tee", help="also write the raw output to this file")
    parser.add_argument("command", nargs=argparse.REMAINDER,
                        help="the command to run, after --")
    args = parser.parse_args()

    command = args.command[1:] if args.command[:1] == ["--"] else args.command
    if not command:
        sys.exit("lean-run: no command given")

    label = args.label or os.path.basename(command[0])
    started = time.time()
    emit("%s %s started: %s" % (stamp(started), label, " ".join(command)))

    tee = open(args.tee, "w") if args.tee else None
    process = subprocess.Popen(command, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT)
    pending = b""
    quiet_since = time.time()
    while True:
        ready = select.select([process.stdout], [], [], args.tick)[0]
        if ready:
            chunk = os.read(process.stdout.fileno(), READ_SIZE)
            if not chunk:
                break
            if tee:
                tee.write(chunk.decode("utf-8", "replace"))
                tee.flush()
            pending += chunk
            lines = pending.split(b"\n")
            pending = lines.pop()
            for line in lines:
                emit("%s %s" % (stamp(started), line.decode("utf-8", "replace")))
            quiet_since = time.time()
        elif time.time() - quiet_since >= args.tick:
            emit("%s %s still running" % (stamp(started), label))
            quiet_since = time.time()

    if pending:
        emit("%s %s" % (stamp(started), pending.decode("utf-8", "replace")))
    if tee:
        tee.close()

    status = process.wait()
    emit("%s %s finished in %s (exit %d)"
         % (stamp(started), label, format_elapsed(time.time() - started), status))
    return status

if __name__ == "__main__":
    sys.exit(main())
